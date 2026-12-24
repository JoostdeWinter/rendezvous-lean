import OMAStatements.S_opg_rendezvous_on_a_line
import Mathlib

namespace OMA.RendezvousGrid

open MeasureTheory OMA.S_opg_rendezvous_on_a_line Set
open scoped ENNReal NNReal Topology

/-! ### Unit-step walks -/

/-- Position after k unit steps. -/
def walk (w : ℕ → Bool) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, if w i then (1 : ℤ) else -1

/-- First meeting step of two walks with orientations a and b. -/
noncomputable def gh (a b : ℤ) (w₁ w₂ : ℕ → Bool) : ℝ≥0∞ :=
  ⨅ k : {k : ℕ // a * walk w₁ k = 2 + b * walk w₂ k}, (k.val : ℝ≥0∞)

/-- The two parallel orders together. -/
noncomputable def dir (w₁ w₂ : ℕ → Bool) : ℝ≥0∞ := gh 1 1 w₁ w₂ + gh (-1) (-1) w₁ w₂

/-- The two opposite orders together. -/
noncomputable def opp (w₁ w₂ : ℕ → Bool) : ℝ≥0∞ := gh 1 (-1) w₁ w₂ + gh (-1) 1 w₁ w₂

def flip (w : ℕ → Bool) : ℕ → Bool := fun i => !w i

def sh (l : ℕ) (w : ℕ → Bool) : ℕ → Bool := fun i => w (l + i)

/-- Absorb the first step into the orientation. -/
def canon (w : ℕ → Bool) : ℕ → Bool := if w 0 = true then w else flip w

lemma walk_zero (w : ℕ → Bool) : walk w 0 = 0 := by simp [walk]

lemma walk_succ (w : ℕ → Bool) (k : ℕ) : walk w (k + 1) = walk w k + if w k then 1 else -1 := by
  simp [walk, Finset.sum_range_succ]

lemma walk_flip (w : ℕ → Bool) (k : ℕ) : walk (flip w) k = -walk w k := by
  induction k with
  | zero => simp [walk_zero]
  | succ k ih => rw [walk_succ, walk_succ, ih, flip]; cases w k <;> simp <;> ring

lemma walk_add (w : ℕ → Bool) (l k : ℕ) : walk w (l + k) = walk w l + walk (sh l w) k := by
  induction k with
  | zero => simp [walk_zero]
  | succ k ih => rw [← add_assoc, walk_succ, walk_succ, ih, sh]; ring

lemma walk_congr {w₁ w₂ : ℕ → Bool} {k : ℕ} (h : ∀ i < k, w₁ i = w₂ i) : walk w₁ k = walk w₂ k := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.1 hi)]

lemma walk_bound (w : ℕ → Bool) (k : ℕ) : -(k : ℤ) ≤ walk w k ∧ walk w k ≤ k := by
  induction k with
  | zero => simp [walk_zero]
  | succ k ih => rw [walk_succ]; cases w k <;> simp <;> omega

lemma gh_le {a b : ℤ} {w₁ w₂ : ℕ → Bool} {k : ℕ} (h : a * walk w₁ k = 2 + b * walk w₂ k) :
    gh a b w₁ w₂ ≤ k :=
  iInf_le (fun k : {k : ℕ // a * walk w₁ k = 2 + b * walk w₂ k} => (k.val : ℝ≥0∞)) ⟨k, h⟩

lemma gh_flip_left (a b : ℤ) (w₁ w₂ : ℕ → Bool) : gh a b (flip w₁) w₂ = gh (-a) b w₁ w₂ := by
  apply le_antisymm
  · exact le_iInf fun ⟨k, hk⟩ => gh_le (by simpa only [walk_flip, neg_mul, mul_neg] using hk)
  · exact le_iInf fun ⟨k, hk⟩ => gh_le (by simpa only [walk_flip, neg_mul, mul_neg] using hk)

lemma gh_flip_right (a b : ℤ) (w₁ w₂ : ℕ → Bool) : gh a b w₁ (flip w₂) = gh a (-b) w₁ w₂ := by
  apply le_antisymm
  · exact le_iInf fun ⟨k, hk⟩ => gh_le (by simpa only [walk_flip, neg_mul, mul_neg] using hk)
  · exact le_iInf fun ⟨k, hk⟩ => gh_le (by simpa only [walk_flip, neg_mul, mul_neg] using hk)

lemma canon_zero (w : ℕ → Bool) : canon w 0 = true := by
  unfold canon
  split_ifs with h
  · exact h
  · simp [flip, h]

lemma sum_canon (w₁ w₂ : ℕ → Bool) :
    dir (canon w₁) (canon w₂) + opp (canon w₁) (canon w₂) = dir w₁ w₂ + opp w₁ w₂ := by
  unfold canon dir opp
  split_ifs <;> simp only [gh_flip_left, gh_flip_right, neg_neg] <;> ac_rfl

/-! ### From continuous paths to unit steps -/

-- In the rotated coordinates both components increase and their sum is time.
-- The staircase here uses a countable supremum to fill any skipped diagonals.
-- Related construction: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-rendezvous-on-a-line.R1.H1.R1.lean

noncomputable def rotU (s : Route) (t : ℝ≥0) : ℝ := ((t : ℝ) + s.val t) / 2
noncomputable def rotV (s : Route) (t : ℝ≥0) : ℝ := ((t : ℝ) - s.val t) / 2

lemma rotUV_sum (s : Route) (t : ℝ≥0) : rotU s t + rotV s t = (t : ℝ) := by
  unfold rotU rotV
  ring

lemma rotUV_mono (s : Route) {t₁ t₂ : ℝ≥0} (hle : t₁ ≤ t₂) :
    rotU s t₁ ≤ rotU s t₂ ∧ rotV s t₁ ≤ rotV s t₂ := by
  have habs : |s.val t₂ - s.val t₁| ≤ |(t₂ : ℝ) - (t₁ : ℝ)| := by
    simpa [Real.dist_eq, NNReal.dist_eq] using s.prop.2.dist_le_mul t₂ t₁
  rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)), abs_le] at habs
  unfold rotU rotV
  constructor <;> linarith only [habs.1, habs.2]

lemma rotU_nonneg (s : Route) (t : ℝ≥0) : 0 ≤ rotU s t := by
  simpa [rotU, s.prop.1] using (rotUV_mono s (show (0 : ℝ≥0) ≤ t from bot_le)).1

lemma rotV_nonneg (s : Route) (t : ℝ≥0) : 0 ≤ rotV s t := by
  simpa [rotV, s.prop.1] using (rotUV_mono s (show (0 : ℝ≥0) ≤ t from bot_le)).2

/-- Each observed cell gives a candidate which increases by zero or one per step.
Taking the supremum preserves this and uses only countably many evaluations. -/
noncomputable def gridTerm (s : Route) (k : ℕ) (q : ℚ≥0) : ℕ :=
  min ⌊rotU s (q : ℝ≥0)⌋₊ (k - ⌊rotV s (q : ℝ≥0)⌋₊)

noncomputable def gridU (s : Route) (k : ℕ) : ℕ := ⨆ q : ℚ≥0, gridTerm s k q

lemma gridTerm_le (s : Route) (k : ℕ) (q : ℚ≥0) : gridTerm s k q ≤ gridU s k := by
  refine le_ciSup (f := gridTerm s k) ⟨k, ?_⟩ q
  rintro _ ⟨p, rfl⟩
  exact (min_le_right _ _).trans (Nat.sub_le _ _)

lemma hgridU_step (s : Route) (k : ℕ) :
    gridU s k ≤ gridU s (k + 1) ∧ gridU s (k + 1) ≤ gridU s k + 1 := by
  constructor
  · refine ciSup_le fun q => le_trans ?_ (gridTerm_le s (k + 1) q)
    exact min_le_min le_rfl (Nat.sub_le_sub_right (Nat.le_succ k) _)
  · refine ciSup_le fun q => le_trans ?_ (Nat.succ_le_succ (gridTerm_le s k q))
    unfold gridTerm
    omega

/-- On the diagonal of an observed cell the supremum recovers its first coordinate.
Earlier times bound the first coordinate, later times bound the second.
For the reverse inequality choose a rational time before the next increase of ⌊V⌋. -/
lemma hgridU_eq_of_hitsCell {s : Route} {a b : ℕ}
    (h : ∃ t : ℝ≥0, ⌊rotU s t⌋₊ = a ∧ ⌊rotV s t⌋₊ = b) : gridU s (a + b) = a := by
  obtain ⟨t, ha, hb⟩ := h
  apply le_antisymm
  · refine ciSup_le fun q => ?_
    rcases le_total (q : ℝ≥0) t with hqt | htq
    · exact (min_le_left _ _).trans ((Nat.floor_mono (rotUV_mono s hqt).1).trans_eq ha)
    · have hq : b ≤ ⌊rotV s (q : ℝ≥0)⌋₊ := hb ▸ Nat.floor_mono (rotUV_mono s htq).2
      unfold gridTerm
      omega
  · have hv : rotV s t < (b : ℝ) + 1 := by rw [← hb]; exact Nat.lt_floor_add_one _
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show (t : ℝ) < rotU s t + ((b : ℝ) + 1) by linarith only [rotUV_sum s t, hv])
    have hq0 : (0 : ℚ) ≤ q := by
      have : (0 : ℝ) ≤ (q : ℝ) := le_trans t.coe_nonneg hq1.le
      exact_mod_cast this
    let r : ℚ≥0 := ⟨q, hq0⟩
    have hr : ((r : ℝ≥0) : ℝ) = (q : ℝ) := rfl
    have htr : t ≤ (r : ℝ≥0) := by rw [← NNReal.coe_le_coe, hr]; exact hq1.le
    have hu := (rotUV_mono s htr).1
    have hv' : ⌊rotV s (r : ℝ≥0)⌋₊ ≤ b := by
      apply Nat.le_of_lt_succ
      refine (Nat.floor_lt (rotV_nonneg s _)).mpr ?_
      rw [Nat.cast_succ]
      linarith only [rotUV_sum s (r : ℝ≥0), hr, hq2, hu]
    refine le_trans ?_ (gridTerm_le s (a + b) r)
    exact le_min (ha ▸ Nat.floor_mono hu) (by omega)

noncomputable def gridStep (s : Route) (k : ℕ) : ℤ := 2 * (gridU s k : ℤ) - (k : ℤ)
noncomputable def gridBits (s : Route) (k : ℕ) : Bool := decide (gridU s (k + 1) = gridU s k + 1)

lemma hwalk_eq (s : Route) (k : ℕ) :
    (∑ i ∈ Finset.range k, if gridBits s i then (1 : ℤ) else -1) = gridStep s k := by
  induction k with
  | zero =>
    have hz : gridU s 0 = 0 := by
      refine Nat.eq_zero_of_le_zero (ciSup_le fun q => ?_)
      simp [gridTerm]
    simp [gridStep, hz]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have ⟨h1, h2⟩ := hgridU_step s k
    dsimp only [gridBits, gridStep]
    by_cases heq : gridU s (k + 1) = gridU s k + 1
    · simp [heq]; omega
    · have h0 : gridU s (k + 1) = gridU s k := by omega
      simp [h0]; omega

lemma measurable_gridBits :
    let _ : MeasurableSpace Route := borel Route
    Measurable gridBits := by
  intro _
  have _ : BorelSpace Route := ⟨rfl⟩
  have hm : ∀ k : ℕ, Measurable (fun s : Route => gridU s k) := by
    intro k
    refine Measurable.iSup (f := fun q : ℚ≥0 => fun s : Route => gridTerm s k q) fun q => ?_
    have hu : Continuous (fun s : Route => rotU s (q : ℝ≥0)) :=
      (continuous_const.add ((continuous_eval_const (q : ℝ≥0)).comp continuous_subtype_val)).div_const 2
    have hv : Continuous (fun s : Route => rotV s (q : ℝ≥0)) :=
      (continuous_const.sub ((continuous_eval_const (q : ℝ≥0)).comp continuous_subtype_val)).div_const 2
    exact (measurable_of_countable (fun p : ℕ × ℕ => min p.1 (k - p.2))).comp
      ((Nat.measurable_floor.comp hu.measurable).prodMk (Nat.measurable_floor.comp hv.measurable))
  exact measurable_pi_lambda _ fun k =>
    (measurable_of_countable (fun p : ℕ × ℕ => decide (p.1 = p.2 + 1))).comp
      ((hm (k + 1)).prodMk (hm k))


/-- Reversing the orientation interchanges the two rotated coordinates. -/
noncomputable def axis (a : ℤ) (s : Route) (t : ℝ≥0) : ℝ :=
  ((t : ℝ) + (a : ℝ) * s.val t) / 2

lemma walk_at_cell (s : Route) (t : ℝ≥0) :
    walk (gridBits s) (⌊rotU s t⌋₊ + ⌊rotV s t⌋₊) =
      (⌊rotU s t⌋₊ : ℤ) - (⌊rotV s t⌋₊ : ℤ) := by
  have h : gridU s (⌊rotU s t⌋₊ + ⌊rotV s t⌋₊) = ⌊rotU s t⌋₊ :=
    hgridU_eq_of_hitsCell ⟨t, rfl, rfl⟩
  rw [walk, hwalk_eq, gridStep, h]
  omega

lemma oriented_walk {a : ℤ} (ha : a = 1 ∨ a = -1) (s : Route) (t : ℝ≥0) :
    0 ≤ axis a s t ∧ 0 ≤ axis (-a) s t ∧
    a * walk (gridBits s) (⌊axis a s t⌋₊ + ⌊axis (-a) s t⌋₊) =
      (⌊axis a s t⌋₊ : ℤ) - (⌊axis (-a) s t⌋₊ : ℤ) := by
  have hu : axis 1 s t = rotU s t := by simp [axis, rotU]
  have hv : axis (-1) s t = rotV s t := by simp [axis, rotV, sub_eq_add_neg]
  rcases ha with rfl | rfl
  · rw [hu, hv, one_mul]
    exact ⟨rotU_nonneg s t, rotV_nonneg s t, walk_at_cell s t⟩
  · rw [neg_neg, hu, hv, neg_one_mul, Nat.add_comm, walk_at_cell, neg_sub]
    exact ⟨rotV_nonneg s t, rotU_nonneg s t, rfl⟩

/-- At a meeting the two forward coordinates differ by one, and the two
backward coordinates differ by one in the other direction. Taking floors
therefore puts both walks on the same diagonal, two units apart. -/
lemma grid_hit {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (f g : Route) :
    gh a b (gridBits f) (gridBits g) ≤ firstHit (a : ℝ) (b : ℝ) f g := by
  refine le_iInf fun ⟨t, ht⟩ => ?_
  obtain ⟨huf, hvf, wf⟩ := oriented_walk ha f t
  obtain ⟨hug, _, wg⟩ := oriented_walk hb g t
  have hu : ⌊axis a f t⌋₊ = ⌊axis b g t⌋₊ + 1 := by
    rw [show axis a f t = axis b g t + 1 by unfold axis; linarith only [ht],
      Nat.floor_add_one hug]
  have hv : ⌊axis (-b) g t⌋₊ = ⌊axis (-a) f t⌋₊ + 1 := by
    rw [show axis (-b) g t = axis (-a) f t + 1 by
          unfold axis; push_cast; linarith only [ht], Nat.floor_add_one hvf]
  let k := ⌊axis a f t⌋₊ + ⌊axis (-a) f t⌋₊
  have hdiag : ⌊axis b g t⌋₊ + ⌊axis (-b) g t⌋₊ = k := by omega
  rw [hdiag] at wg
  have hmeet : a * walk (gridBits f) k = 2 + b * walk (gridBits g) k := by
    rw [wf, wg]
    omega
  have htime : (k : ℝ) ≤ t := by
    have hsum : axis a f t + axis (-a) f t = (t : ℝ) := by
      unfold axis; push_cast; ring
    dsimp only [k]
    rw [Nat.cast_add]
    exact (add_le_add (Nat.floor_le huf) (Nat.floor_le hvf)).trans_eq hsum
  have hnn : (k : ℝ≥0) ≤ t := by exact_mod_cast htime
  exact (gh_le hmeet).trans (by exact_mod_cast hnn)

lemma grid_mean (f g : Route) :
    (dir (gridBits f) (gridBits g) + opp (gridBits f) (gridBits g)) / 4 ≤ orientationMean f g := by
  have pp := grid_hit (a := 1) (b := 1) (Or.inl rfl) (Or.inl rfl) f g
  have pn := grid_hit (a := 1) (b := -1) (Or.inl rfl) (Or.inr rfl) f g
  have np := grid_hit (a := -1) (b := 1) (Or.inr rfl) (Or.inl rfl) f g
  have nn := grid_hit (a := -1) (b := -1) (Or.inr rfl) (Or.inr rfl) f g
  push_cast at pp pn np nn
  unfold dir opp orientationMean
  refine ENNReal.div_le_div_right (le_trans (le_of_eq ?_)
    (add_le_add (add_le_add (add_le_add pp pn) np) nn)) 4
  ac_rfl

/-! ### Continuation after a common prefix -/

/-- After l common steps the parallel orders start afresh. -/
lemma gh_shift {a : ℤ} {l : ℕ} {w₁ w₂ : ℕ → Bool} (h : ∀ i < l, w₁ i = w₂ i) :
    (l : ℝ≥0∞) + gh a a (sh l w₁) (sh l w₂) ≤ gh a a w₁ w₂ := by
  refine le_iInf fun ⟨k, hk⟩ => ?_
  have hlk : l ≤ k := by
    by_contra hlt
    push Not at hlt
    rw [walk_congr (fun i hi => h i (hi.trans hlt))] at hk
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlk
  have hm : a * walk (sh l w₁) m = 2 + a * walk (sh l w₂) m := by
    rw [walk_add, walk_add, walk_congr h, mul_add, mul_add] at hk
    omega
  have h1 : gh a a (sh l w₁) (sh l w₂) ≤ (m : ℝ≥0∞) := gh_le hm
  push_cast
  gcongr

lemma dir_shift {l : ℕ} {w₁ w₂ : ℕ → Bool} (h : ∀ i < l, w₁ i = w₂ i) :
    (2 * l : ℝ≥0∞) + dir (sh l w₁) (sh l w₂) ≤ dir w₁ w₂ := by
  have h1 := add_le_add (gh_shift (a := 1) h) (gh_shift (a := -1) h)
  refine le_trans (le_of_eq ?_) h1
  rw [two_mul, dir, add_add_add_comm]

/-- For either order the first hit takes at least one step. The two
target differences are four units apart and the relative speed is at
most two, so the two hits are at least two steps apart. -/
lemma dir_lower (w₁ w₂ : ℕ → Bool) : (4 : ℝ≥0∞) ≤ dir w₁ w₂ := by
  unfold dir gh
  rw [ENNReal.iInf_add]
  refine le_iInf fun ⟨k, hk⟩ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun ⟨l, hl⟩ => ?_
  simp only [one_mul, neg_one_mul] at hk hl
  have hk0 := walk_bound w₁ k
  have hk1 := walk_bound w₂ k
  have hl0 := walk_bound w₁ l
  have hl1 := walk_bound w₂ l
  have step (w : ℕ → Bool) {i j : ℕ} (h : i ≤ j) :
      -(j - (i : ℤ)) ≤ walk w j - walk w i ∧ walk w j - walk w i ≤ j - (i : ℤ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [walk_add, add_sub_cancel_left, Nat.cast_add, add_sub_cancel_left]
    exact walk_bound (sh i w) m
  have h : 4 ≤ k + l := by
    rcases le_total k l with h | h <;> have h₁ := step w₁ h <;> have h₂ := step w₂ h <;> omega
  exact_mod_cast h

/-! ### Measurability -/

lemma measurable_sh (l : ℕ) : Measurable (sh l) := measurable_pi_lambda _ fun i => measurable_pi_apply (l + i)

lemma measurable_canon : Measurable canon := by
  have h0 : MeasurableSet {w : ℕ → Bool | w 0 = true} :=
    (measurable_pi_apply (X := fun _ : ℕ => Bool) 0) (measurableSet_singleton true)
  have hf : Measurable flip :=
    measurable_pi_lambda _ fun i => (measurable_of_countable (fun b : Bool => !b)).comp (measurable_pi_apply i)
  exact Measurable.ite h0 measurable_id hf
lemma lintegral_map_le' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (f : β → ℝ≥0∞)
    {g : α → β} (_ : Measurable g) : ∫⁻ y, f y ∂(μ.map g) ≤ ∫⁻ x, f (g x) ∂μ :=
  lintegral_map_le f g

end OMA.RendezvousGrid
