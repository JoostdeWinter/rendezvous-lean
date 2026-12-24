import Rdv1

namespace OMA.RendezvousGrid
open MeasureTheory Set
open scoped ENNReal

/-! ### The tree of groups and its quadratic form -/

inductive Tr | L | N (a : ℕ) (l r : Tr)
open Tr

def leaves : Tr → List (List Bool)
  | L => [[]]
  | N _ l r => (leaves l).map (false :: ·) ++ (leaves r).map (true :: ·)

/-- Coefficient of a pair of leaves. The number r is the weight which is left, B prices two walks with the same
first letters u and C prices two different groups. -/
def co {R : Type*} [Semiring R] (B : List Bool → R) (C : List Bool → List Bool → R) : Tr → List Bool → ℕ → List Bool → List Bool → R
  | L, u, r, _, _ => (r : R) * B u
  | N a l r', u, r, s, t => (a : R) * B u + match s, t with
    | false :: s, false :: t => co B C l (u ++ [false]) (r - a) s t
    | true :: s, true :: t => co B C r' (u ++ [true]) (r - a) s t
    | s, t => ((r - a : ℕ) : R) * C (u ++ s) (u ++ t)

def wOk : Tr → ℕ → Bool
  | L, _ => true
  | N a l r', r => decide (a ≤ r) && wOk l (r - a) && wOk r' (r - a)

abbrev W := ℕ → Bool
def cyl (u : List Bool) : Set W := {w | ext u w}

lemma ext_snoc (u : List Bool) (b : Bool) (w : W) : ext (u ++ [b]) w ↔ ext u w ∧ w u.length = b := by
  induction u generalizing w with
  | nil => simp [ext]
  | cons c u ih =>
    simp only [List.cons_append, ext, ih, and_assoc, List.length_cons, sh]
    rw [Nat.add_comm 1 u.length]

lemma measurableSet_bit (n : ℕ) (b : Bool) : MeasurableSet {w : W | w n = b} :=
  (measurable_pi_apply (X := fun _ : ℕ => Bool) n) (measurableSet_singleton b)

lemma measurableSet_cyl (u : List Bool) : MeasurableSet (cyl u) := by
  induction u using List.reverseRecOn with
  | nil => simp [cyl, ext]
  | append_singleton u b ih =>
    have : cyl (u ++ [b]) = cyl u ∩ {w | w u.length = b} := by ext w; exact ext_snoc u b w
    rw [this]; exact ih.inter (measurableSet_bit _ _)

lemma restrict_split (ν : Measure W) (u : List Bool) :
    ν.restrict (cyl u) = ν.restrict (cyl (u ++ [false])) + ν.restrict (cyl (u ++ [true])) := by
  have h1 : cyl (u ++ [true]) = cyl u ∩ {w | w u.length = true} := by ext w; exact ext_snoc u true w
  have h0 : cyl (u ++ [false]) = cyl u \ {w | w u.length = true} := by
    ext w; simp only [cyl, mem_ofPred_eq, ext_snoc, mem_sdiff, Bool.not_eq_true]
  rw [h1, h0, add_comm]
  exact (Measure.restrict_inter_add_sdiff (cyl u) (measurableSet_bit _ _)).symm

lemma mass_split (ν : Measure W) (u : List Bool) : ν (cyl u) = ν (cyl (u ++ [false])) + ν (cyl (u ++ [true])) := by
  have := congrArg (fun m : Measure W => m univ) (restrict_split ν u)
  simpa using this

noncomputable def I2 (T : W → W → ℝ≥0∞) (ν : Measure W) (u v : List Bool) : ℝ≥0∞ :=
  ∫⁻ z in cyl u ×ˢ cyl v, T z.1 z.2 ∂(ν.prod ν)

variable {T : W → W → ℝ≥0∞} {ν : Measure W} [IsFiniteMeasure ν]

lemma I2_left (u v : List Bool) : I2 T ν u v = I2 T ν (u ++ [false]) v + I2 T ν (u ++ [true]) v := by
  unfold I2
  rw [← Measure.prod_restrict, restrict_split ν u, Measure.add_prod, lintegral_add_measure, Measure.prod_restrict, Measure.prod_restrict]

lemma I2_right (u v : List Bool) : I2 T ν u v = I2 T ν u (v ++ [false]) + I2 T ν u (v ++ [true]) := by
  unfold I2
  rw [← Measure.prod_restrict, restrict_split ν v, Measure.prod_add, lintegral_add_measure, Measure.prod_restrict, Measure.prod_restrict]

lemma sum_map_add {α : Type*} (l : List α) (f g : α → ℝ≥0∞) : (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma sum_map_mul {α : Type*} (l : List α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) : (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma sum_sq {α : Type*} (l : List α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    (l.map fun s => (l.map fun s' => c * f s * f s').sum).sum = c * ((l.map f).sum * (l.map f).sum) := by
  have : ∀ s, (l.map fun s' => c * f s * f s').sum = (c * (l.map f).sum) * f s := fun s => by rw [sum_map_mul]; ring
  simp only [this]; rw [sum_map_mul]; ring

omit [IsFiniteMeasure ν] in
lemma mass_leaves (t : Tr) (u : List Bool) : ν (cyl u) = ((leaves t).map fun s => ν (cyl (u ++ s))).sum := by
  induction t generalizing u with
  | L => simp [leaves]
  | N a l r hl hr =>
    rw [mass_split ν u, hl (u ++ [false]), hr (u ++ [true])]
    simp [leaves, List.map_map, Function.comp_def]

/-- Two different groups. -/
lemma cross {C : List Bool → List Bool → ℝ≥0∞} {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (hC : ∀ u v x y, ext u x → ext v y → C u v ≤ q * T x y) (l r : Tr) (u v : List Bool) :
    ((leaves l).map fun s => ((leaves r).map fun t => C (u ++ s) (v ++ t) * ν (cyl (u ++ s)) * ν (cyl (v ++ t))).sum).sum ≤ q * I2 T ν u v := by
  induction l generalizing u with
  | N a l l' h1 h2 =>
    rw [I2_left, mul_add]
    refine le_trans (le_of_eq ?_) (add_le_add (h1 (u ++ [false])) (h2 (u ++ [true])))
    simp [leaves, List.map_map, Function.comp_def]
  | L =>
    induction r generalizing v with
    | N a r r' h1 h2 =>
      rw [I2_right, mul_add]
      refine le_trans (le_of_eq ?_) (add_le_add (h1 (v ++ [false])) (h2 (v ++ [true])))
      simp [leaves, List.map_map, Function.comp_def]
    | L =>
      simp only [leaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.append_nil]
      rw [mul_assoc, ← Measure.prod_prod, ← setLIntegral_const, I2, ← lintegral_const_mul' _ _ hq]
      exact setLIntegral_mono' ((measurableSet_cyl u).prod (measurableSet_cyl v)) fun z hz => hC u v z.1 z.2 hz.1 hz.2

noncomputable def form (B : List Bool → ℝ≥0∞) (C : List Bool → List Bool → ℝ≥0∞) (ν : Measure W) (t : Tr) (u : List Bool) (r : ℕ) : ℝ≥0∞ :=
  ((leaves t).map fun s => ((leaves t).map fun s' => co B C t u r s s' * ν (cyl (u ++ s)) * ν (cyl (u ++ s'))).sum).sum

theorem tree_bound {B : List Bool → ℝ≥0∞} {C : List Bool → List Bool → ℝ≥0∞} {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (hC : ∀ u v x y, ext u x → ext v y → C u v ≤ q * T x y)
    (hB : ∀ u, B u * (ν (cyl u) * ν (cyl u)) ≤ q * I2 T ν u u) (t : Tr) :
    ∀ (u : List Bool) (r : ℕ), wOk t r = true → form B C ν t u r ≤ r * (q * I2 T ν u u) := by
  induction t with
  | L =>
    intro u r _
    simp only [form, leaves, co, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.append_nil]
    rw [mul_assoc, mul_assoc]; exact mul_le_mul' le_rfl (hB u)
  | N a l r' hl hr =>
    intro u r h
    simp only [wOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨har, h1⟩, h2⟩ := h
    have e : form B C ν (N a l r') u r = a * (B u * (ν (cyl u) * ν (cyl u))) +
        ((form B C ν l (u ++ [false]) (r - a) + form B C ν r' (u ++ [true]) (r - a)) +
        ((r - a : ℕ) : ℝ≥0∞) * (((leaves l).map fun s => ((leaves r').map fun t =>
          C ((u ++ [false]) ++ s) ((u ++ [true]) ++ t) * ν (cyl ((u ++ [false]) ++ s)) * ν (cyl ((u ++ [true]) ++ t))).sum).sum +
          ((leaves r').map fun s => ((leaves l).map fun t =>
          C ((u ++ [true]) ++ s) ((u ++ [false]) ++ t) * ν (cyl ((u ++ [true]) ++ s)) * ν (cyl ((u ++ [false]) ++ t))).sum).sum)) := by
      have hm := mass_leaves (ν := ν) (N a l r') u
      have e1 : (a : ℝ≥0∞) * (B u * (ν (cyl u) * ν (cyl u))) =
          ((leaves (N a l r')).map fun s => ((leaves (N a l r')).map fun s' => a * B u * ν (cyl (u ++ s)) * ν (cyl (u ++ s'))).sum).sum := by
        rw [sum_sq, ← hm]; ring
      rw [e1]
      unfold form
      simp only [co, add_mul, sum_map_add]
      congr 1
      simp only [leaves, List.map_append, List.map_map, List.sum_append, Function.comp_def, sum_map_add, List.append_assoc,
        List.cons_append, List.nil_append, mul_assoc, sum_map_mul]
      ring
    have c1 := cross (ν := ν) hq hC l r' (u ++ [false]) (u ++ [true])
    have c2 := cross (ν := ν) hq hC r' l (u ++ [true]) (u ++ [false])
    have b1 := hl (u ++ [false]) (r - a) h1
    have b2 := hr (u ++ [true]) (r - a) h2
    have split : I2 T ν u u = (I2 T ν (u ++ [false]) (u ++ [false]) + I2 T ν (u ++ [true]) (u ++ [true])) +
        (I2 T ν (u ++ [false]) (u ++ [true]) + I2 T ν (u ++ [true]) (u ++ [false])) := by
      rw [I2_left, I2_right, I2_right (u ++ [true])]; ring
    calc form B C ν (N a l r') u r ≤ a * (q * I2 T ν u u) + (((r - a : ℕ) : ℝ≥0∞) * (q * I2 T ν (u ++ [false]) (u ++ [false])) +
          ((r - a : ℕ) : ℝ≥0∞) * (q * I2 T ν (u ++ [true]) (u ++ [true])) +
          ((r - a : ℕ) : ℝ≥0∞) * (q * I2 T ν (u ++ [false]) (u ++ [true]) + q * I2 T ν (u ++ [true]) (u ++ [false]))) := by
          rw [e]; exact add_le_add (mul_le_mul' le_rfl (hB u)) (add_le_add (add_le_add b1 b2) (mul_le_mul' le_rfl (add_le_add c1 c2)))
      _ = (a + (r - a : ℕ) : ℝ≥0∞) * (q * I2 T ν u u) := by rw [add_mul]; congr 1; rw [split]; ring
      _ = r * (q * I2 T ν u u) := by rw [← Nat.cast_add, Nat.add_sub_cancel' har]

end OMA.RendezvousGrid
