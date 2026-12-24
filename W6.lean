import W5

namespace OMA.RendezvousGrid
open MeasureTheory Set Tr
open scoped ENNReal

/-! ### Bounds for two groups of walks -/

/-- The opposite meeting alone. -/
noncomputable def OT (c : ℕ) (w₁ w₂ : W) : ℝ≥0∞ := if c = 0 then 0 else tau 0 1 1 (2 * c) w₁ w₂

lemma tau_swap (t z : ℤ) (w₁ w₂ : W) : tau t 1 1 z w₁ w₂ = tau t 1 1 z w₂ w₁ := by
  unfold tau
  apply le_antisymm <;> exact le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by linarith⟩ le_rfl

lemma T3_eq (c : ℕ) (w₁ w₂ : W) : T3 c w₁ w₂ = dir w₁ w₂ + OT c w₁ w₂ := by
  have h1 : tau 2 1 (-1) 0 w₁ w₂ = gh 1 1 w₁ w₂ := by
    unfold tau gh
    apply le_antisymm <;> exact le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by linarith⟩ le_rfl
  have h2 : tau 0 1 (-1) (2 * ((1 : ℕ) : ℤ)) w₁ w₂ = gh (-1) (-1) w₁ w₂ := by
    unfold tau gh
    apply le_antisymm <;> exact le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by push_cast at *; linarith⟩ le_rfl
  unfold T3 Rm dir OT
  rw [if_neg one_ne_zero, h1, h2, add_assoc]

lemma dir_swap (w₁ w₂ : W) : dir w₁ w₂ = dir w₂ w₁ := by
  have h : gh 1 1 w₁ w₂ = gh (-1) (-1) w₂ w₁ := by
    unfold gh
    apply le_antisymm <;> exact le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by linarith⟩ le_rfl
  have h' : gh (-1) (-1) w₁ w₂ = gh 1 1 w₂ w₁ := by
    unfold gh
    apply le_antisymm <;> exact le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by linarith⟩ le_rfl
  unfold dir; rw [h, h', add_comm]

lemma T3_swap (c : ℕ) (w₁ w₂ : W) : T3 c w₁ w₂ = T3 c w₂ w₁ := by
  rw [T3_eq, T3_eq, dir_swap]; congr 1; unfold OT; rw [tau_swap]

variable {ν : Measure W} [IsFiniteMeasure ν]

lemma I2_swap {T : W → W → ℝ≥0∞} (h : ∀ x y, T x y = T y x) (u v : List Bool) : I2 T ν u v = I2 T ν v u := by
  unfold I2
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, ← lintegral_prod_swap]
  exact lintegral_congr fun z => h _ _

/-- A constant lower bound on a pair of groups. -/
lemma I2_const {T : W → W → ℝ≥0∞} {u v : List Bool} {b : ℝ≥0∞} (h : ∀ x y, ext u x → ext v y → b ≤ T x y) :
    b * (ν (cyl u) * ν (cyl v)) ≤ I2 T ν u v := by
  rw [← Measure.prod_prod, ← setLIntegral_const, I2]
  exact setLIntegral_mono' ((measurableSet_cyl u).prod (measurableSet_cyl v)) fun z hz => h z.1 z.2 hz.1 hz.2

lemma ext_of_append {p u : List Bool} : ∀ {w : W}, ext (p ++ u) w → ext p w := by
  induction p with
  | nil => intro w _; trivial
  | cons b p ih => intro w h; exact ⟨h.1, ih h.2⟩

/-- The real mass of a group. -/
noncomputable def ms (ν : Measure W) (u : List Bool) : ℝ := (ν (cyl u)).toReal

omit [IsFiniteMeasure ν] in
lemma ms_nonneg (u : List Bool) : 0 ≤ ms ν u := ENNReal.toReal_nonneg

lemma ms_split (u : List Bool) : ms ν u = ms ν (u ++ [false]) + ms ν (u ++ [true]) := by
  unfold ms; rw [mass_split ν u, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

lemma cyl_eq (u : List Bool) : ν (cyl u) = ENNReal.ofReal (ms ν u) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

lemma mass_mul {c : ℝ} (hc : 0 ≤ c) (u v : List Bool) :
    ENNReal.ofReal c * (ν (cyl u) * ν (cyl v)) = ENNReal.ofReal (c * (ms ν u * ms ν v)) := by
  rw [cyl_eq, cyl_eq, ← ENNReal.ofReal_mul (ms_nonneg u), ← ENNReal.ofReal_mul hc]

/-- Two different groups, split by their next letters. The four numbers bound the four parts. -/
lemma pair_split {T : W → W → ℝ≥0∞} {u v : List Bool} (r : Bool → Bool → ℝ)
    (h : ∀ x y, ENNReal.ofReal (r x y) * (ν (cyl (u ++ [x])) * ν (cyl (v ++ [y]))) ≤ I2 T ν (u ++ [x]) (v ++ [y])) :
    ENNReal.ofReal (r false false * (ms ν (u ++ [false]) * ms ν (v ++ [false])) + r false true * (ms ν (u ++ [false]) * ms ν (v ++ [true])) +
      (r true false * (ms ν (u ++ [true]) * ms ν (v ++ [false])) + r true true * (ms ν (u ++ [true]) * ms ν (v ++ [true])))) ≤ I2 T ν u v := by
  have key : ∀ x y, ENNReal.ofReal (r x y * (ms ν (u ++ [x]) * ms ν (v ++ [y]))) ≤ I2 T ν (u ++ [x]) (v ++ [y]) := by
    intro x y
    rcases le_total 0 (r x y) with h0 | h0
    · rw [← mass_mul h0]; exact h x y
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0 (mul_nonneg (ms_nonneg _) (ms_nonneg _)))]; exact zero_le
  rw [I2_left, I2_right (u ++ [false]), I2_right (u ++ [true])]
  exact ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add (key _ _) (key _ _)))
    (ENNReal.ofReal_add_le.trans (add_le_add (key _ _) (key _ _))))

lemma walk_word (p : List Bool) (k : ℕ) (hk : k ≤ p.length) {x y : W} (hx : ext p x) (hy : ext p y) : walk x k = walk y k :=
  walk_congr fun i hi => ext_agree hx hy i (by omega)

/-- The two parallel meetings of two walks that part after the word p. -/
lemma dir_part (p : List Bool) {x y : W} (hx : ext (p ++ [true]) x) (hy : ext (p ++ [false]) y) : ((2 * p.length + 4 : ℕ) : ℝ≥0∞) ≤ dir x y := by
  obtain ⟨hx1, hx2⟩ := (ext_snoc p true x).1 hx
  obtain ⟨hy1, hy2⟩ := (ext_snoc p false y).1 hy
  have e : ((2 * p.length + 4 : ℕ) : ℝ≥0∞) = ((p.length + 1 : ℕ) : ℝ≥0∞) + ((p.length + 3 : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [e]; unfold dir gh
  have w1 : walk x (p.length + 1) = walk y (p.length + 1) + 2 := by
    rw [walk_succ, walk_succ, hx2, hy2, walk_word p _ le_rfl hx1 hy1]; simp; ring
  have st : ∀ (w : W) (n : ℕ), walk w (n + 1) ≤ walk w n + 1 ∧ walk w n - 1 ≤ walk w (n + 1) := by
    intro w n; rw [walk_succ]; split_ifs <;> constructor <;> linarith
  refine add_le_add (le_iInf fun ⟨k, hk⟩ => ?_) (le_iInf fun ⟨k, hk⟩ => ?_)
  · have : p.length + 1 ≤ k := by
      by_contra hlt
      have := walk_word p k (by omega) hx1 hy1
      rw [this] at hk; linarith
    exact_mod_cast this
  · have : p.length + 3 ≤ k := by
      by_contra hlt
      rcases Nat.lt_or_ge k (p.length + 1) with h | h
      · have := walk_word p k (by omega) hx1 hy1
        rw [this] at hk; linarith
      · obtain rfl | rfl : k = p.length + 1 ∨ k = p.length + 1 + 1 := by omega
        · linarith
        · have a := st x (p.length + 1); have b := st y (p.length + 1); linarith [a.2, b.1]
    exact_mod_cast this

/-- One group against itself. The parallel meetings cost at least t when both walks start again together. -/
lemma pair_same {t : ℝ} (ht : 0 ≤ t) (hD : Dir (ENNReal.ofReal t)) {c o : ℕ} {u : List Bool} (ho : ∀ x y, ext u x → ext u y → (o : ℝ≥0∞) ≤ OT c x y) :
    ENNReal.ofReal ((2 * u.length + t + o) * ms ν u ^ 2 +
      max 0 (2 * ms ν u ^ 2 - (2 * t - 4) * (ms ν (u ++ [true]) * ms ν (u ++ [false])))) ≤ I2 (T3 c) ν u u := by
  set a := ms ν (u ++ [true]) with ha
  set b := ms ν (u ++ [false]) with hb
  have ha0 : 0 ≤ a := ms_nonneg _
  have hb0 : 0 ≤ b := ms_nonneg _
  have hp : ms ν u = b + a := ms_split u
  have cd : ∀ w : List Bool, ENNReal.ofReal ((2 * w.length + t) * ms ν w ^ 2) ≤ I2 dir ν w w := by
    intro w
    have h := class_dir hD ν w
    have e : (2 * w.length + ENNReal.ofReal t : ℝ≥0∞) = ENNReal.ofReal (2 * w.length + t) := by
      rw [ENNReal.ofReal_add (by positivity) ht, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; simp
    rw [e, mass_mul (by positivity)] at h
    rwa [pow_two]
  have h1 := cd u
  have h2 : ENNReal.ofReal ((2 * u.length + t) * ms ν u ^ 2 + (2 * ms ν u ^ 2 - (2 * t - 4) * (a * b))) ≤ I2 dir ν u u := by
    have d1 : ENNReal.ofReal ((2 * u.length + 4) * (a * b)) ≤ I2 dir ν (u ++ [true]) (u ++ [false]) := by
      have := I2_const (ν := ν) (T := dir) (u := u ++ [true]) (v := u ++ [false]) fun x y hx hy => dir_part u hx hy
      have e : ((2 * u.length + 4 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * u.length + 4) := by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      rwa [e, mass_mul (by positivity)] at this
    have d2 : ENNReal.ofReal ((2 * u.length + 4) * (a * b)) ≤ I2 dir ν (u ++ [false]) (u ++ [true]) := by
      rw [I2_swap dir_swap]; exact d1
    have d3 := cd (u ++ [true]); have d4 := cd (u ++ [false])
    rw [I2_left, I2_right (u ++ [false]), I2_right (u ++ [true])]
    refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add d4 d2))
      (ENNReal.ofReal_add_le.trans (add_le_add d1 d3))))
    rw [hp, ← ha, ← hb]; simp only [List.length_append, List.length_singleton]; push_cast; ring
  have h3 : ENNReal.ofReal (o * ms ν u ^ 2) ≤ I2 (OT c) ν u u := by
    have := I2_const (ν := ν) (T := OT c) (u := u) (v := u) ho
    rwa [← ENNReal.ofReal_natCast, mass_mul (by positivity), ← pow_two] at this
  have h4 : I2 dir ν u u + I2 (OT c) ν u u ≤ I2 (T3 c) ν u u := by
    unfold I2
    refine (le_lintegral_add _ _).trans (le_of_eq ?_)
    exact lintegral_congr fun z => (T3_eq c z.1 z.2).symm
  refine le_trans ?_ ((add_le_add ?_ h3).trans h4) (b := ENNReal.ofReal ((2 * u.length + t) * ms ν u ^ 2 + max 0 (2 * ms ν u ^ 2 - (2 * t - 4) * (a * b))) + ENNReal.ofReal (o * ms ν u ^ 2))
  · refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) ENNReal.ofReal_add_le; ring
  · rcases max_cases 0 (2 * ms ν u ^ 2 - (2 * t - 4) * (a * b)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · rw [add_zero]; exact h1
    · exact h2

end OMA.RendezvousGrid
