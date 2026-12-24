import W13
import RdvBase

namespace OMA.RendezvousGrid
open MeasureTheory Set OMA.S_opg_rendezvous_on_a_line
open scoped ENNReal

/-! ### From the table bounds to the two prices -/

lemma dir_tau (x y : W) : dir x y = tau 2 1 (-1) 0 x y + tau 0 1 (-1) 2 x y := by
  have h1 : tau 2 1 (-1) 0 x y = gh 1 1 x y := by
    unfold tau gh
    apply le_antisymm <;> exact le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by linarith⟩ le_rfl
  have h2 : tau 0 1 (-1) 2 x y = gh (-1) (-1) x y := by
    unfold tau gh
    apply le_antisymm <;> exact le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by linarith⟩ le_rfl
  rw [h1, h2]; rfl

/-- After a common first move plus, four units are added to the three outstanding times. -/
lemma first_move {x y : W} (hx : x 0 = true) (hy : y 0 = true) : 4 + T3 2 (sh 1 x) (sh 1 y) ≤ dir x y + opp x y := by
  have a1 := tau_step (t := 2) (e₁ := 1) (e₂ := -1) (z := 0) (by norm_num) x y
  have a2 := tau_step (t := 0) (e₁ := 1) (e₂ := -1) (z := 2) (by norm_num) x y
  have a3 := tau_step (t := 0) (e₁ := 1) (e₂ := 1) (z := 2) (by norm_num) x y
  have a4 : 1 ≤ gh 1 (-1) x y := by
    refine le_iInf fun ⟨k, hk⟩ => ?_
    obtain _ | k := k
    · simp [walk_zero] at hk
    · push_cast; exact le_add_self
  have a5 : gh (-1) 1 x y = tau 0 1 1 2 x y := by
    unfold tau gh
    apply le_antisymm <;> exact le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by linarith⟩ le_rfl
  rw [hx, hy] at a1 a2 a3
  have e1 : (0 : ℤ) + 1 * sg true + -1 * sg true = 0 := by simp [sg]
  have e2 : (2 : ℤ) + 1 * sg true + -1 * sg true = 2 := by simp [sg]
  have e3 : (2 : ℤ) + 1 * sg true + 1 * sg true = 2 * (2 : ℕ) := by simp [sg]
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3
  rw [T3_eq, dir_tau x y, dir_tau (sh 1 x)]
  unfold opp OT
  rw [a5, if_neg (by norm_num)]
  calc _ = (1 + tau 2 1 (-1) 0 (sh 1 x) (sh 1 y)) + (1 + tau 0 1 (-1) 2 (sh 1 x) (sh 1 y)) + (1 + (1 + tau 0 1 1 (2 * (2 : ℕ)) (sh 1 x) (sh 1 y))) := by ring
    _ ≤ _ := by gcongr

/-- The bound for all routes. -/
theorem route_of_walks {b : ℝ} (hb : 0 ≤ b) (h : ∀ ν : Measure W, IsProbabilityMeasure ν → ENNReal.ofReal b ≤ ∫⁻ z, T3 2 z.1 z.2 ∂(ν.prod ν)) :
    ENNReal.ofReal ((4 + b) / 4) ≤ rendezvousValue := by
  refine le_iInf fun ⟨μ, hμ⟩ => ?_
  letI : MeasurableSpace Route := borel Route
  have hμ' : IsProbabilityMeasure μ := hμ
  have hm : Measurable fun s => sh 1 (canon (gridBits s)) := (measurable_sh 1).comp (measurable_canon.comp measurable_gridBits)
  have : IsProbabilityMeasure (μ.map fun s => sh 1 (canon (gridBits s))) := Measure.isProbabilityMeasure_map hm.aemeasurable
  have h1 := h _ this
  rw [Measure.map_prod_map μ μ hm hm] at h1
  have h2 := h1.trans (lintegral_map_le' _ _ (hm.prodMap hm))
  have h3 : ENNReal.ofReal (4 + b) ≤ ∫⁻ z : Route × Route, 4 * ((dir (canon (gridBits z.1)) (canon (gridBits z.2)) + opp (canon (gridBits z.1)) (canon (gridBits z.2))) / 4) ∂(μ.prod μ) := by
    have e : ENNReal.ofReal (4 + b) = (∫⁻ _ : Route × Route, 4 ∂(μ.prod μ)) + ENNReal.ofReal b := by
      rw [ENNReal.ofReal_add (by norm_num) hb]; simp
    rw [e]
    refine (add_le_add le_rfl h2).trans ((le_lintegral_add _ _).trans (lintegral_mono fun z => ?_))
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    exact first_move (canon_zero _) (canon_zero _)
  rw [lintegral_const_mul' _ _ (by norm_num)] at h3
  have h4 : ∫⁻ z : Route × Route, (dir (canon (gridBits z.1)) (canon (gridBits z.2)) + opp (canon (gridBits z.1)) (canon (gridBits z.2))) / 4 ∂(μ.prod μ) ≤ expectedTime μ :=
    lintegral_mono fun z => by rw [sum_canon]; exact grid_mean z.1 z.2
  have h5 := h3.trans (mul_le_mul' le_rfl h4)
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  refine ENNReal.div_le_of_le_mul' ?_
  simpa using h5

/-- The price of the one-direction game from a table that improves every smaller price. -/
theorem dir_of_step {t η : ℝ} (hη : 0 < η) (ht : 0 ≤ t) (h : ∀ d : ℝ, 0 ≤ d → d ≤ t → Dir (ENNReal.ofReal d) → Dir (ENNReal.ofReal (d + η))) :
    Dir (ENNReal.ofReal t) := by
  have mono : ∀ {a b : ℝ≥0∞}, a ≤ b → Dir b → Dir a := fun h1 h2 ρ hρ => h1.trans (h2 ρ hρ)
  have key : ∀ n : ℕ, Dir (ENNReal.ofReal (min t (n * η))) := by
    intro n
    induction n with
    | zero => intro ρ _; simp [ht]
    | succ n ih =>
      refine mono (ENNReal.ofReal_le_ofReal ?_) (h _ (le_min ht (by positivity)) (min_le_left _ _) ih)
      push_cast
      rcases le_total t (n * η) with h1 | h1
      · rw [min_eq_left h1]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h1]; exact (min_le_right _ _).trans (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (t / η)
  have := key n
  rwa [min_eq_left (by rwa [div_le_iff₀ hη] at hn)] at this

lemma T3_zero (x y : W) : T3 0 x y = dir x y := by rw [T3_eq]; simp [OT]

/-- A value above 17/4 refutes the proposed value. -/
theorem not_exact {b : ℝ} (hb : 13 < b) (h : ENNReal.ofReal ((4 + b) / 4) ≤ rendezvousValue) : ¬ rendezvousValue = 17 / 4 := by
  intro e
  rw [e, show (17 / 4 : ℝ≥0∞) = ENNReal.ofReal (17 / 4) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp] at h
  have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h
  linarith

end OMA.RendezvousGrid
