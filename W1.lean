import Rdv2

namespace OMA.RendezvousGrid
open MeasureTheory Set
open scoped ENNReal

/-! ### A greedy lower bound for two walks with given first letters -/

/-- Outstanding meeting times. A and B are half the distances still to go, and 0 means done. -/
noncomputable def Rm (A B : ℕ) (w₁ w₂ : W) : ℝ≥0∞ :=
  (if A = 0 then 0 else tau 0 1 (-1) (2 * A) w₁ w₂) + (if B = 0 then 0 else tau 0 1 1 (2 * B) w₁ w₂)

def pos (n : ℕ) : ℕ := if n = 0 then 0 else 1
def stA (A : ℕ) (x y : Bool) : ℕ := if A = 0 then 0 else A + x.toNat - y.toNat
def stB (B : ℕ) (x y : Bool) : ℕ := if B = 0 then 0 else B + x.toNat + y.toNat - 1

lemma tau_piece {e : ℤ} (A A' : ℕ) (w₁ w₂ : W) (h : A ≠ 0 → (2 * A' : ℤ) = 2 * A + 1 * sg (w₁ 0) + e * sg (w₂ 0)) (h0 : A = 0 → A' = 0) :
    ((pos A : ℕ) : ℝ≥0∞) + (if A' = 0 then 0 else tau 0 1 e (2 * A') (sh 1 w₁) (sh 1 w₂)) ≤ if A = 0 then 0 else tau 0 1 e (2 * A) w₁ w₂ := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp [pos, h0 rfl]
  · have h1 := h hA
    have h2 := tau_step (t := 0) (e₁ := 1) (e₂ := e) (z := 2 * A) (by omega) w₁ w₂
    rw [← h1] at h2
    simp only [pos, hA, if_false, Nat.cast_one]
    refine le_trans ?_ h2
    gcongr
    split_ifs <;> simp

lemma Rm_step (A B : ℕ) (w₁ w₂ : W) :
    ((pos A + pos B : ℕ) : ℝ≥0∞) + Rm (stA A (w₁ 0) (w₂ 0)) (stB B (w₁ 0) (w₂ 0)) (sh 1 w₁) (sh 1 w₂) ≤ Rm A B w₁ w₂ := by
  have h1 := tau_piece (e := -1) A (stA A (w₁ 0) (w₂ 0)) w₁ w₂
    (by intro h; unfold stA sg; rw [if_neg h]; cases w₁ 0 <;> cases w₂ 0 <;> simp <;> omega) (by rintro rfl; simp [stA])
  have h2 := tau_piece (e := 1) B (stB B (w₁ 0) (w₂ 0)) w₁ w₂
    (by intro h; unfold stB sg; rw [if_neg h]; cases w₁ 0 <;> cases w₂ 0 <;> simp <;> omega) (by rintro rfl; simp [stB])
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  unfold Rm; push_cast; ring

/-- The best second walk when only the first is known. m is the smaller distance and s the sum. -/
def G : ℕ → ℕ → List Bool → ℕ
  | m, s, [] => m + s
  | m, s, false :: xs => pos m + pos s + G (m - 1) (s - 1) xs
  | m, s, true :: xs => pos m + pos s + G m (s + pos m) xs

lemma pos_mono {a b : ℕ} (h : a ≤ b) : pos a ≤ pos b := by unfold pos; split_ifs <;> omega

lemma G_mono (xs : List Bool) : ∀ {m s m' s' : ℕ}, m ≤ m' → s ≤ s' → G m s xs ≤ G m' s' xs := by
  induction xs with
  | nil => intro m s m' s' h h'; simp only [G]; omega
  | cons x xs ih =>
    intro m s m' s' h h'
    have a := pos_mono h; have b := pos_mono h'
    cases x
    · have := ih (m := m - 1) (s := s - 1) (m' := m' - 1) (s' := s' - 1) (by omega) (by omega)
      simp only [G]; omega
    · have := ih (m := m) (s := s + pos m) (m' := m') (s' := s' + pos m') h (by omega)
      simp only [G]; omega

lemma pos_min_sum (A B : ℕ) : pos (min A B) + pos (A + B) = pos A + pos B := by
  unfold pos; split_ifs <;> omega

lemma G_step (A B : ℕ) (x y : Bool) (xs : List Bool) :
    G (min A B) (A + B) (x :: xs) ≤ pos A + pos B + G (min (stA A x y) (stB B x y)) (stA A x y + stB B x y) xs := by
  rw [← pos_min_sum]
  cases x
  · simp only [G]; gcongr
    refine G_mono xs ?_ ?_ <;> unfold stA stB <;> cases y <;> split_ifs <;> simp <;> omega
  · simp only [G]; gcongr
    refine G_mono xs ?_ ?_
    · unfold stA stB; cases y <;> split_ifs <;> simp <;> omega
    · unfold stA stB pos; cases y <;> split_ifs <;> simp <;> omega

lemma Rm_base (A B : ℕ) (w₁ w₂ : W) : ((min A B + (A + B) : ℕ) : ℝ≥0∞) ≤ Rm A B w₁ w₂ := by
  unfold Rm
  rcases eq_or_ne A 0 with rfl | hA <;> rcases eq_or_ne B 0 with rfl | hB
  · simp
  · simp only [if_true, if_neg hB, Nat.zero_min, zero_add]
    exact one_low (Or.inl rfl) (by rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]; omega) w₁ w₂
  · simp only [if_true, if_neg hA, Nat.min_zero, zero_add, add_zero]
    exact one_low (Or.inr rfl) (by rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]; omega) w₁ w₂
  · simp only [if_neg hA, if_neg hB]
    have h := two_low (t := 0) (g := 2 * A) (s := 2 * B - 2) (d := A) (by rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]; omega) w₁ w₂
    have e : tau (-2) 1 1 (2 * B - 2) w₁ w₂ = tau 0 1 1 (2 * B) w₁ w₂ := by
      unfold tau
      apply le_antisymm
      · exact le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by linarith⟩ le_rfl
      · exact le_iInf fun ⟨k, hk⟩ => iInf_le_of_le ⟨k, by linarith⟩ le_rfl
    rw [e] at h
    refine le_trans ?_ h
    have : ((2 * (B : ℤ) - 2 + 2) / 2).toNat = B := by omega
    rw [this]
    exact_mod_cast (by omega : min A B + (A + B) ≤ B + A + min B A)

lemma G_le (xs : List Bool) : ∀ (A B : ℕ) (w₁ w₂ : W), ext xs w₁ → ((G (min A B) (A + B) xs : ℕ) : ℝ≥0∞) ≤ Rm A B w₁ w₂ := by
  induction xs with
  | nil => intro A B w₁ w₂ _; exact Rm_base A B w₁ w₂
  | cons x xs ih =>
    intro A B w₁ w₂ h
    obtain ⟨rfl, h2⟩ := h
    refine le_trans ?_ (Rm_step A B w₁ w₂)
    refine le_trans ?_ (add_le_add le_rfl (ih _ _ _ (sh 1 w₂) h2))
    exact_mod_cast G_step A B (w₁ 0) (w₂ 0) xs

/-- Both first letters are used as long as the second word lasts. A finished first word goes on with minus. -/
def R : List Bool → List Bool → ℕ → ℕ → ℕ
  | xs, [], A, B => G (min A B) (A + B) xs
  | xs, y :: ys, A, B => pos A + pos B + R xs.tail ys (stA A (xs.headD false) y) (stB B (xs.headD false) y)

lemma stA_mono {A A' : ℕ} (h : A ≤ A') (x x' y : Bool) (hx : x = false ∨ x = x') : stA A x y ≤ stA A' x' y := by
  unfold stA; rcases hx with rfl | rfl <;> cases y <;> (try cases x) <;> (try cases x') <;> split_ifs <;> simp <;> omega
lemma stB_mono {A A' : ℕ} (h : A ≤ A') (x x' y : Bool) (hx : x = false ∨ x = x') : stB A x y ≤ stB A' x' y := by
  unfold stB; rcases hx with rfl | rfl <;> cases y <;> (try cases x) <;> (try cases x') <;> split_ifs <;> simp <;> omega

lemma R_mono (ys : List Bool) : ∀ (xs : List Bool) {A B A' B' : ℕ}, A ≤ A' → B ≤ B' → R xs ys A B ≤ R xs ys A' B' := by
  induction ys with
  | nil => intro xs A B A' B' h h'; simp only [R]; exact G_mono xs (by omega) (by omega)
  | cons y ys ih =>
    intro xs A B A' B' h h'
    have a := pos_mono h; have b := pos_mono h'
    have := ih xs.tail (stA_mono h (xs.headD false) _ y (Or.inr rfl)) (stB_mono h' (xs.headD false) _ y (Or.inr rfl))
    simp only [R]; omega

theorem R_le (ys : List Bool) : ∀ (xs : List Bool) (A B : ℕ) (w₁ w₂ : W), ext xs w₁ → ext ys w₂ →
    ((R xs ys A B : ℕ) : ℝ≥0∞) ≤ Rm A B w₁ w₂ := by
  induction ys with
  | nil => intro xs A B w₁ w₂ h _; exact G_le xs A B w₁ w₂ h
  | cons y ys ih =>
    intro xs A B w₁ w₂ h1 h2
    obtain ⟨rfl, h3⟩ := h2
    refine le_trans ?_ (Rm_step A B w₁ w₂)
    have hx : xs.headD false = false ∨ xs.headD false = w₁ 0 := by
      rcases xs with _ | ⟨x, xs⟩
      · exact Or.inl rfl
      · exact Or.inr h1.1.symm
    have ht : ext xs.tail (sh 1 w₁) := by
      rcases xs with _ | ⟨x, xs⟩
      · trivial
      · exact h1.2
    refine le_trans ?_ (add_le_add le_rfl (ih xs.tail _ _ (sh 1 w₁) (sh 1 w₂) ht h3))
    have := R_mono ys xs.tail (stA_mono (le_refl A) _ _ (w₂ 0) hx) (stB_mono (le_refl B) _ _ (w₂ 0) hx)
    simp only [R]
    exact_mod_cast Nat.add_le_add_left this _

end OMA.RendezvousGrid
