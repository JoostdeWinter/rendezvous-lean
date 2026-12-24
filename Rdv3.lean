import Rdv2

namespace OMA.RendezvousGrid
open MeasureTheory Set Tr
open scoped ENNReal

/-! ### The finite check -/

def dot : List ℤ → List ℤ → ℤ
  | x :: a, y :: b => x * y + dot a b
  | _, _ => 0

lemma dot_step (a b : List ℤ) : dot a b = a.headD 0 * b.headD 0 + dot a.tail b.tail := by
  rcases a with _ | ⟨x, a⟩ <;> rcases b with _ | ⟨y, b⟩ <;> simp [dot]

lemma rsum_mul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) : (l.map fun x => c * f x).sum = c * (l.map f).sum :=
  List.sum_map_mul_left ..

lemma rsum_add {α : Type*} (l : List α) (f g : α → ℝ) : (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum :=
  List.sum_map_add ..

lemma dot_nonneg {α : Type*} (l : List α) (p : α → ℝ) : ∀ (n : ℕ) (F : α → List ℤ), (∀ x ∈ l, (F x).length ≤ n) →
    0 ≤ (l.map fun a => (l.map fun b => (dot (F a) (F b) : ℝ) * p a * p b).sum).sum := by
  intro n
  induction n with
  | zero =>
    intro F h
    have : ∀ a ∈ l, (l.map fun b => (dot (F a) (F b) : ℝ) * p a * p b).sum = 0 := by
      intro a ha
      have : F a = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (h a ha))
      simp [this, dot]
    rw [List.map_congr_left this]; simp
  | succ n ih =>
    intro F h
    have h1 := ih (fun x => (F x).tail) (fun x hx => by have := h x hx; simp only [List.length_tail]; omega)
    have e : (l.map fun a => (l.map fun b => (dot (F a) (F b) : ℝ) * p a * p b).sum).sum =
        (l.map fun a => ((F a).headD 0 : ℝ) * p a).sum * (l.map fun a => ((F a).headD 0 : ℝ) * p a).sum +
        (l.map fun a => (l.map fun b => (dot (F a).tail (F b).tail : ℝ) * p a * p b).sum).sum := by
      rw [← rsum_mul, ← rsum_add]
      congr 1
      apply List.map_congr_left
      intro a _
      rw [mul_comm, ← rsum_mul, ← rsum_add]
      congr 1
      apply List.map_congr_left
      intro b _
      rw [dot_step (F a) (F b)]; push_cast; ring
    rw [e]
    exact add_nonneg (mul_self_nonneg _) h1

lemma co_cast (B : List Bool → ℕ) (C : List Bool → List Bool → ℕ) (t : Tr) : ∀ (u : List Bool) (r : ℕ) (s s' : List Bool),
    co (fun u => (B u : ℝ≥0∞)) (fun u v => (C u v : ℝ≥0∞)) t u r s s' = ((co B C t u r s s' : ℕ) : ℝ≥0∞) := by
  induction t with
  | L => intros; simp [co]
  | N a l r' hl hr =>
    intro u r s s'
    rcases s with _ | ⟨_ | _, s⟩ <;> rcases s' with _ | ⟨_ | _, s'⟩ <;> simp [co, hl, hr]

/-- One row of the table: letters of the group and its row of the factor. -/
abbrev Row := List Bool × List ℤ

def chk (B : List Bool → ℕ) (C : List Bool → List Bool → ℕ) (t : Tr) (u : List Bool) (r : ℕ) (S G : ℤ) (l l' : List Row) : Bool :=
  l.all fun a => l'.all fun b => decide (G + dot a.2 b.2 ≤ S * ((co B C t u r a.1 b.1 : ℕ) : ℤ))

lemma ofReal_lsum {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (l.map f).sum = (l.map fun x => ENNReal.ofReal (f x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ENNReal.ofReal_add (h a) (List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact h x)), ih]

theorem table_bound {B : List Bool → ℕ} {C : List Bool → List Bool → ℕ} {t : Tr} {u : List Bool} {r : ℕ} {S G : ℤ} (hS : 0 < S)
    (rows : List Row) (hr : rows.map Prod.fst = leaves t) (h : chk B C t u r S G rows rows = true)
    (ν : Measure W) [IsFiniteMeasure ν] (h1 : ν (cyl u) = 1) :
    ENNReal.ofReal ((G : ℝ) / S) ≤ form (fun u => (B u : ℝ≥0∞)) (fun u v => (C u v : ℝ≥0∞)) ν t u r := by
  let p : List Bool → ℝ := fun s => (ν (cyl (u ++ s))).toReal
  have hp : ∀ s, 0 ≤ p s := fun s => ENNReal.toReal_nonneg
  have hν : ∀ s, ν (cyl (u ++ s)) = ENNReal.ofReal (p s) := fun s => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have e : form (fun u => (B u : ℝ≥0∞)) (fun u v => (C u v : ℝ≥0∞)) ν t u r =
      ENNReal.ofReal (rows.map fun a => (rows.map fun b => ((co B C t u r a.1 b.1 : ℕ) : ℝ) * p a.1 * p b.1).sum).sum := by
    rw [ofReal_lsum _ _ fun a => List.sum_nonneg (by
      simp only [List.mem_map]; rintro _ ⟨x, _, rfl⟩; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp _)) (hp _))]
    unfold form
    rw [← hr]
    simp only [List.map_map, Function.comp_def, co_cast]
    congr 1
    apply List.map_congr_left; intro a _
    rw [ofReal_lsum _ _ fun b => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp _)) (hp _)]
    congr 1
    apply List.map_congr_left; intro b _
    rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (hp _)), ENNReal.ofReal_mul (Nat.cast_nonneg _), hν, hν, ENNReal.ofReal_natCast]
  have hs : (rows.map fun a => p a.1).sum = 1 := by
    have h2 := mass_leaves (ν := ν) t u
    rw [h1, ← hr, List.map_map] at h2
    have h3 : ENNReal.ofReal (rows.map fun a => p a.1).sum = 1 := by
      rw [ofReal_lsum _ _ fun a => hp _, h2]; congr 1; apply List.map_congr_left; intro a _; exact (hν a.1).symm
    simpa using h3
  rw [e]
  apply ENNReal.ofReal_le_ofReal
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  rw [div_le_iff₀ hS']
  obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ rows, x.2.length ≤ n := by
    clear e hs h hr
    induction rows with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max n a.2.length, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_right _ _
      · exact (hn x hx).trans (le_max_left _ _)
  have h0 := dot_nonneg rows (fun a => p a.1) n (fun a => a.2) hn
  have main : (rows.map fun a => (rows.map fun b => ((G : ℝ) + dot a.2 b.2) * p a.1 * p b.1).sum).sum ≤
      (rows.map fun a => (rows.map fun b => (S : ℝ) * (((co B C t u r a.1 b.1 : ℕ) : ℝ) * p a.1 * p b.1)).sum).sum := by
    apply List.sum_le_sum; intro a ha
    apply List.sum_le_sum; intro b hb
    have h2 : G + dot a.2 b.2 ≤ S * ((co B C t u r a.1 b.1 : ℕ) : ℤ) := by
      have := List.all_eq_true.1 (List.all_eq_true.1 h a ha) b hb
      exact of_decide_eq_true this
    have h3 : (G : ℝ) + dot a.2 b.2 ≤ S * ((co B C t u r a.1 b.1 : ℕ) : ℝ) := by exact_mod_cast h2
    calc _ ≤ (S * ((co B C t u r a.1 b.1 : ℕ) : ℝ)) * p a.1 * p b.1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (hp _)) (hp _)
      _ = _ := by ring
  have e1 : (rows.map fun a => (rows.map fun b => ((G : ℝ) + dot a.2 b.2) * p a.1 * p b.1).sum).sum =
      G + (rows.map fun a => (rows.map fun b => (dot a.2 b.2 : ℝ) * p a.1 * p b.1).sum).sum := by
    have h4 : (rows.map fun a => (rows.map fun b => (G : ℝ) * p a.1 * p b.1).sum).sum = G := by
      have : ∀ a : Row, (rows.map fun b => (G : ℝ) * p a.1 * p b.1).sum = G * p a.1 := fun a => by
        rw [rsum_mul rows (G * p a.1) (fun b => p b.1), hs, mul_one]
      simp only [this]; rw [rsum_mul rows G (fun a => p a.1), hs, mul_one]
    conv_rhs => rw [← h4]
    rw [← rsum_add]; congr 1; apply List.map_congr_left; intro a _
    rw [← rsum_add]; congr 1; apply List.map_congr_left; intro b _; ring
  have e2 : (rows.map fun a => (rows.map fun b => (S : ℝ) * (((co B C t u r a.1 b.1 : ℕ) : ℝ) * p a.1 * p b.1)).sum).sum =
      S * (rows.map fun a => (rows.map fun b => ((co B C t u r a.1 b.1 : ℕ) : ℝ) * p a.1 * p b.1).sum).sum := by
    simp only [rsum_mul]
  rw [e1, e2] at main
  linarith

/-! ### The directed game -/

def Dir (t : ℝ≥0∞) : Prop := ∀ ρ : Measure W, IsProbabilityMeasure ρ → t ≤ ∫⁻ z, dir z.1 z.2 ∂(ρ.prod ρ)

lemma dir_finite {t : ℝ≥0∞} (hD : Dir t) (ρ : Measure W) [IsFiniteMeasure ρ] :
    t * (ρ univ * ρ univ) ≤ ∫⁻ z, dir z.1 z.2 ∂(ρ.prod ρ) := by
  rcases eq_or_ne (ρ univ) 0 with h0 | h0
  · simp [h0]
  have ht : ρ univ ≠ ⊤ := measure_ne_top _ _
  set c := (ρ univ)⁻¹ with hc
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 h0
  have : IsProbabilityMeasure (c • ρ) := ⟨by rw [Measure.smul_apply, smul_eq_mul, hc, ENNReal.inv_mul_cancel h0 ht]⟩
  have h1 := hD (c • ρ) this
  have : SFinite (c • ρ) := inferInstance
  rw [Measure.prod_smul_left, Measure.prod_smul_right, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul] at h1
  calc t * (ρ univ * ρ univ) ≤ (c * (c * ∫⁻ z, dir z.1 z.2 ∂(ρ.prod ρ))) * (ρ univ * ρ univ) := by gcongr
    _ = (c * ρ univ) * (c * ρ univ) * ∫⁻ z, dir z.1 z.2 ∂(ρ.prod ρ) := by ring
    _ = _ := by rw [hc, ENNReal.inv_mul_cancel h0 ht, one_mul, one_mul]

lemma ext_agree {u : List Bool} : ∀ {x y : W}, ext u x → ext u y → ∀ i < u.length, x i = y i := by
  induction u with
  | nil => intro x y _ _ i hi; simp at hi
  | cons b u ih =>
    intro x y hx hy i hi
    obtain _ | i := i
    · rw [hx.1, hy.1]
    · have := ih hx.2 hy.2 i (by simpa using hi)
      simpa [sh, Nat.add_comm] using this

lemma class_dir {t : ℝ≥0∞} (hD : Dir t) (ν : Measure W) [IsFiniteMeasure ν] (u : List Bool) :
    (2 * u.length + t) * (ν (cyl u) * ν (cyl u)) ≤ I2 dir ν u u := by
  have hm := measurable_sh u.length
  have hA := measurableSet_cyl u
  set ρ := (ν.restrict (cyl u)).map (sh u.length) with hρ
  have hu : ρ univ = ν (cyl u) := by rw [hρ, Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have h1 := dir_finite hD ρ
  rw [hu, hρ, Measure.map_prod_map _ _ hm hm, Measure.prod_restrict] at h1
  have h2 := h1.trans (lintegral_map_le' _ _ (hm.prodMap hm))
  have h3 : ∫⁻ z in cyl u ×ˢ cyl u, (2 * u.length : ℝ≥0∞) ∂(ν.prod ν) = 2 * u.length * (ν (cyl u) * ν (cyl u)) := by
    rw [setLIntegral_const, Measure.prod_prod]
  rw [add_mul, ← h3]
  refine (add_le_add le_rfl h2).trans ((le_lintegral_add _ _).trans ?_)
  exact setLIntegral_mono' (hA.prod hA) fun z hz => dir_shift (ext_agree hz.1 hz.2)

lemma rem_dir (x y : W) : Rem 0 0 true true false x y ≤ dir x y := by
  unfold Rem dir gh tau
  simp only [if_true, Bool.false_eq_true, if_false, add_zero]
  exact add_le_add (le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by linarith⟩ le_rfl) (le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by linarith⟩ le_rfl)

lemma rem_opp (x y : W) : Rem 0 0 false false true x y ≤ gh (-1) 1 x y := by
  unfold Rem gh tau
  simp only [if_true, Bool.false_eq_true, if_false, zero_add]
  exact le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by linarith⟩ le_rfl

lemma rem_all (x y : W) : Rem 0 0 true true true x y ≤ dir x y + gh (-1) 1 x y := by
  refine le_trans (le_of_eq ?_) (add_le_add (rem_dir x y) (rem_opp x y))
  simp [Rem]

def fuel : ℕ := 30
def C0 (u v : List Bool) : ℕ := 10 * low fuel u v 0 0 true true false
def B0 (u : List Bool) : ℕ := 20 * u.length + 83
def C1 (u v : List Bool) : ℕ := 10 * low fuel u v 0 0 true true true
def B1 (u : List Bool) : ℕ := 20 * u.length + 83 + 10 * low fuel u u 0 0 false false true

lemma co_add {B : List Bool → ℝ≥0∞} {C : List Bool → List Bool → ℝ≥0∞} (e : ℝ≥0∞) (t : Tr) : ∀ (u : List Bool) (r : ℕ) (s s' : List Bool),
    wOk t r = true → co (fun u => B u + e) C t u r s s' ≤ co B C t u r s s' + r * e := by
  induction t with
  | L => intro u r s s' _; simp only [co, mul_add]; exact le_rfl
  | N a l r' hl hr =>
    intro u r s s' h
    simp only [wOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨har, h1⟩, h2⟩ := h
    have er : (r : ℝ≥0∞) * e = a * e + ((r - a : ℕ) : ℝ≥0∞) * e := by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' har]
    have key : ∀ x y : ℝ≥0∞, x ≤ y + ((r - a : ℕ) : ℝ≥0∞) * e → (a : ℝ≥0∞) * (B u + e) + x ≤ a * B u + y + r * e := by
      intro x y hxy
      calc _ ≤ (a : ℝ≥0∞) * (B u + e) + (y + ((r - a : ℕ) : ℝ≥0∞) * e) := by gcongr
        _ = _ := by rw [er]; ring
    rcases s with _ | ⟨_ | _, s⟩ <;> rcases s' with _ | ⟨_ | _, s'⟩ <;> simp only [co] <;> apply key <;>
      first | exact hl _ _ _ _ h1 | exact hr _ _ _ _ h2 | exact le_self_add

end OMA.RendezvousGrid
