import W6

namespace OMA.RendezvousGrid
open MeasureTheory Set Tr
open scoped ENNReal

/-! ### Adding up all pairs of groups -/

lemma sum_getD {α β : Type*} [AddCommMonoid β] (d : α) (f : α → β) (l : List α) : (l.map f).sum = ∑ i ∈ Finset.range l.length, f (l.getD i d) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]; rfl

variable {ν : Measure W} [IsFiniteMeasure ν]

lemma I2_leaves_left {T : W → W → ℝ≥0∞} (t : Tr) (v : List Bool) : ∀ u : List Bool, I2 T ν u v = ((lvs t).map fun s => I2 T ν (u ++ s) v).sum := by
  induction t with
  | L => intro u; simp [lvs]
  | N a l r hl hr =>
    intro u; rw [I2_left, hl, hr, add_comm]; simp [lvs, List.map_map, Function.comp_def]

lemma I2_leaves_right {T : W → W → ℝ≥0∞} (t : Tr) (u : List Bool) : ∀ v : List Bool, I2 T ν u v = ((lvs t).map fun s => I2 T ν u (v ++ s)).sum := by
  induction t with
  | L => intro v; simp [lvs]
  | N a l r hl hr =>
    intro v; rw [I2_right, hl, hr, add_comm]; simp [lvs, List.map_map, Function.comp_def]

lemma ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

/-- The words w K i with K < N and i < n K, in this order, are the words of a tree. -/
def Cover (t : Tr) (N : ℕ) (n : ℕ → ℕ) (w : ℕ → ℕ → List Bool) : Prop :=
  lvs t = (List.range N).flatMap fun K => (List.range (n K)).map (w K)

def Ix (N : ℕ) (n : ℕ → ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.range N).sigma fun K => Finset.range (n K)

lemma mem_Ix {N : ℕ} {n : ℕ → ℕ} {p : Σ _ : ℕ, ℕ} : p ∈ Ix N n ↔ p.1 < N ∧ p.2 < n p.1 := by simp [Ix]

lemma cover_sum {β : Type*} [AddCommMonoid β] {t : Tr} {N : ℕ} {n : ℕ → ℕ} {w : ℕ → ℕ → List Bool} (h : Cover t N n w) (f : List Bool → β) :
    ((lvs t).map f).sum = ∑ p ∈ Ix N n, f (w p.1 p.2) := by
  have r : ∀ (k : ℕ) (g : ℕ → β), ((List.range k).map g).sum = ∑ i ∈ Finset.range k, g i := fun k g => by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  have q : ∀ (l : List ℕ) (F : ℕ → List β), (l.flatMap F).sum = (l.map fun K => (F K).sum).sum := fun l F => by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
  rw [h, Ix, Finset.sum_sigma, ← r, List.map_flatMap, q]
  congr 1
  apply List.map_congr_left
  intro K _
  rw [List.map_map, r]; rfl

theorem all_pairs {T : W → W → ℝ≥0∞} {t : Tr} {N : ℕ} {n : ℕ → ℕ} {w : ℕ → ℕ → List Bool} (hc : Cover t N n w)
    (r : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → ℝ) (h : ∀ p ∈ Ix N n, ∀ q ∈ Ix N n, ENNReal.ofReal (r p q) ≤ I2 T ν (w p.1 p.2) (w q.1 q.2)) :
    ENNReal.ofReal (∑ p ∈ Ix N n, ∑ q ∈ Ix N n, r p q) ≤ I2 T ν [] [] := by
  rw [I2_leaves_left t [] [], cover_sum hc]
  refine (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [I2_leaves_right t _ [], cover_sum hc]
  refine (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  simp only [List.nil_append]
  exact h p hp q hq

lemma ms_total {t : Tr} {N : ℕ} {n : ℕ → ℕ} {w : ℕ → ℕ → List Bool} (hc : Cover t N n w) :
    ∑ p ∈ Ix N n, ms ν (w p.1 p.2) = ms ν [] := by
  have : ∀ u : List Bool, ((lvs t).map fun s => ms ν (u ++ s)).sum = ms ν u := by
    clear hc
    induction t with
    | L => intro u; simp [lvs]
    | N a l r hl hr =>
      intro u; rw [ms_split u, ← hl, ← hr, add_comm]; simp [lvs, List.map_map, Function.comp_def]
  rw [← this [], cover_sum hc]; rfl

/-- One kind of charge, summed over all pairs. -/
lemma charge_sum {ι : Type*} (R : Finset ι) (m b : ι → ℝ) (U : ι → ι → ℝ) :
    ∑ i ∈ R, ∑ j ∈ R, (((∑ k ∈ R, U k i * U k j) / 2 - U i j - U j i) * (m i * m j) + 16 / 3 * (U i j * (b i * m j) + U j i * (m i * b j))) =
      ∑ i ∈ R, ((∑ j ∈ R, U i j * m j) ^ 2 / 2 - 2 * (m i * ∑ j ∈ R, U i j * m j) + 32 / 3 * (b i * ∑ j ∈ R, U i j * m j)) := by
  set u : ι → ℝ := fun i => ∑ j ∈ R, U i j * m j with hu
  have e2 : ∑ i ∈ R, ∑ j ∈ R, U i j * (m i * m j) = ∑ i ∈ R, m i * u i :=
    Finset.sum_congr rfl fun i _ => by rw [hu, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ i ∈ R, ∑ j ∈ R, U j i * (m i * m j) = ∑ i ∈ R, m i * u i := by
    rw [Finset.sum_comm, ← e2]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e4 : ∑ i ∈ R, ∑ j ∈ R, U i j * (b i * m j) = ∑ i ∈ R, b i * u i :=
    Finset.sum_congr rfl fun i _ => by rw [hu, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e5 : ∑ i ∈ R, ∑ j ∈ R, U j i * (m i * b j) = ∑ i ∈ R, b i * u i := by
    rw [Finset.sum_comm, ← e4]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e6 : ∑ i ∈ R, ∑ j ∈ R, (∑ k ∈ R, U k i * U k j) / 2 * (m i * m j) = ∑ k ∈ R, u k ^ 2 / 2 := by
    have : ∀ k, u k ^ 2 / 2 = ∑ i ∈ R, ∑ j ∈ R, U k i * U k j / 2 * (m i * m j) := fun k => by
      rw [hu, pow_two, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    calc ∑ i ∈ R, ∑ j ∈ R, (∑ k ∈ R, U k i * U k j) / 2 * (m i * m j) = ∑ i ∈ R, ∑ j ∈ R, ∑ k ∈ R, U k i * U k j / 2 * (m i * m j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [Finset.sum_div, Finset.sum_mul]
      _ = ∑ i ∈ R, ∑ k ∈ R, ∑ j ∈ R, U k i * U k j / 2 * (m i * m j) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k ∈ R, ∑ i ∈ R, ∑ j ∈ R, U k i * U k j / 2 * (m i * m j) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => (this k).symm
  have r : ∑ i ∈ R, (u i ^ 2 / 2 - 2 * (m i * u i) + 32 / 3 * (b i * u i)) =
      ∑ k ∈ R, u k ^ 2 / 2 - ∑ i ∈ R, m i * u i - ∑ i ∈ R, m i * u i + 16 / 3 * ∑ i ∈ R, b i * u i + 16 / 3 * ∑ i ∈ R, b i * u i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have l : ∑ i ∈ R, ∑ j ∈ R, (((∑ k ∈ R, U k i * U k j) / 2 - U i j - U j i) * (m i * m j) + 16 / 3 * (U i j * (b i * m j) + U j i * (m i * b j))) =
      ∑ i ∈ R, ∑ j ∈ R, (∑ k ∈ R, U k i * U k j) / 2 * (m i * m j) - ∑ i ∈ R, ∑ j ∈ R, U i j * (m i * m j) - ∑ i ∈ R, ∑ j ∈ R, U j i * (m i * m j) +
        16 / 3 * ∑ i ∈ R, ∑ j ∈ R, U i j * (b i * m j) + 16 / 3 * ∑ i ∈ R, ∑ j ∈ R, U j i * (m i * b j) := by
    rw [Finset.mul_sum R _ (16 / 3), Finset.mul_sum R _ (16 / 3)]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [r, l, e2, e3, e4, e5, e6]

/-- The algebra behind the table. G is the part that is a sum of squares. U and V hold the charges for a wrong plus and a wrong minus. -/
theorem table_sum {ι : Type*} [DecidableEq ι] (R : Finset ι) {t γ : ℝ} (ht : t ≤ 17 / 2) (m a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hm : ∀ i, m i = a i + b i)
    (h1 : ∑ i ∈ R, m i = 1) (G U V : ι → ι → ℝ) (hU : ∀ i j, 0 ≤ U i j) (hV : ∀ i j, 0 ≤ V i j)
    (hG : 0 ≤ ∑ i ∈ R, ∑ j ∈ R, G i j * (m i * m j)) :
    γ ≤ ∑ i ∈ R, ∑ j ∈ R, ((γ + G i j) * (m i * m j) + (((∑ k ∈ R, U k i * U k j) / 2 - U i j - U j i) * (m i * m j) + 16 / 3 * (U i j * (b i * m j) + U j i * (m i * b j))) +
      (((∑ k ∈ R, V k i * V k j) / 2 - V i j - V j i) * (m i * m j) + 16 / 3 * (V i j * (a i * m j) + V j i * (m i * a j))) +
      if i = j then max 0 (2 * m i ^ 2 - (2 * t - 4) * (a i * b i)) else 0) := by
  have hm0 : ∀ i, 0 ≤ m i := fun i => by rw [hm]; exact add_nonneg (ha i) (hb i)
  have hu0 : ∀ i, 0 ≤ ∑ j ∈ R, U i j * m j := fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hU i j) (hm0 j)
  have hv0 : ∀ i, 0 ≤ ∑ j ∈ R, V i j * m j := fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hV i j) (hm0 j)
  have e1 : ∑ i ∈ R, ∑ j ∈ R, (γ + G i j) * (m i * m j) = γ + ∑ i ∈ R, ∑ j ∈ R, G i j * (m i * m j) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, h1]; ring
  have e7 : ∑ i ∈ R, ∑ j ∈ R, (if i = j then max 0 (2 * m i ^ 2 - (2 * t - 4) * (a i * b i)) else 0) = ∑ i ∈ R, max 0 (2 * m i ^ 2 - (2 * t - 4) * (a i * b i)) :=
    Finset.sum_congr rfl fun i hi => by rw [Finset.sum_ite_eq, if_pos hi]
  have key : ∀ i, 0 ≤ ((∑ j ∈ R, U i j * m j) ^ 2 / 2 - 2 * (m i * ∑ j ∈ R, U i j * m j) + 32 / 3 * (b i * ∑ j ∈ R, U i j * m j)) +
      ((∑ j ∈ R, V i j * m j) ^ 2 / 2 - 2 * (m i * ∑ j ∈ R, V i j * m j) + 32 / 3 * (a i * ∑ j ∈ R, V i j * m j)) + max 0 (2 * m i ^ 2 - (2 * t - 4) * (a i * b i)) := fun i => by
    have := action2 (ha i) (hb i) (hu0 i) (hv0 i) ht
    rw [← hm i] at this; linarith
  have tot := Finset.sum_nonneg fun i (_ : i ∈ R) => key i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at tot
  have split : ∀ (A B C D : ι → ι → ℝ), ∑ i ∈ R, ∑ j ∈ R, (A i j + B i j + C i j + D i j) = ∑ i ∈ R, ∑ j ∈ R, A i j + ∑ i ∈ R, ∑ j ∈ R, B i j + ∑ i ∈ R, ∑ j ∈ R, C i j + ∑ i ∈ R, ∑ j ∈ R, D i j := by
    intro A B C D; simp only [Finset.sum_add_distrib]
  rw [split, e1, charge_sum R m b U, charge_sum R m a V, e7]
  linarith

end OMA.RendezvousGrid
