import W4
import Rdv3

namespace OMA.RendezvousGrid
open MeasureTheory Set Tr
open scoped ENNReal

/-! ### The cost of a move in the wrong direction -/

/-- A group of mass a + b makes its next move plus with mass a and minus with mass b. The opponents in u want plus. -/
lemma action {a b u t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (ht : t ≤ 17 / 2) :
    2 * (a + b) * u - u ^ 2 / 2 ≤ max 0 (2 * (a + b) ^ 2 - (2 * t - 4) * (a * b)) + 32 / 3 * (b * u) := by
  rcases le_total (3 / 16 * (a + b)) b with h | h
  · have := le_max_left 0 (2 * (a + b) ^ 2 - (2 * t - 4) * (a * b))
    nlinarith [mul_le_mul_of_nonneg_right h hu, sq_nonneg u]
  · refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
    have h1 : (2 * t - 4) * (a * b) ≤ 13 * (a * b) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg ha hb)
    have h2 : 2 * (a + b) * u - u ^ 2 / 2 - 32 / 3 * (b * u) ≤ (2 * (a + b) - 32 / 3 * b) ^ 2 / 2 := by
      nlinarith [sq_nonneg (u - (2 * (a + b) - 32 / 3 * b))]
    have h3 : 0 ≤ b * (3 * a - 13 * b) := mul_nonneg hb (by linarith)
    nlinarith [mul_nonneg ha hb, sq_nonneg b]

/-- The same with two kinds of opponents: those in u want plus and those in v want minus. Here b is the mass that is wrong for u and a the mass that is wrong for v. -/
lemma action2 {a b u v t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : t ≤ 17 / 2) :
    2 * (a + b) * (u + v) - (u ^ 2 + v ^ 2) / 2 ≤ max 0 (2 * (a + b) ^ 2 - (2 * t - 4) * (a * b)) + 32 / 3 * (b * u + a * v) := by
  rcases le_total (3 / 16 * (a + b)) b with h | h
  · have h1 := action hb ha hv ht
    have h2 : 2 * (a + b) * u ≤ 32 / 3 * (b * u) := by nlinarith [mul_le_mul_of_nonneg_right h hu]
    rw [add_comm b a, mul_comm b a] at h1
    nlinarith [sq_nonneg u]
  · have h1 := action ha hb hu ht
    have h3 : 3 / 16 * (a + b) ≤ a := by linarith
    have h2 : 2 * (a + b) * v ≤ 32 / 3 * (a * v) := by nlinarith [mul_le_mul_of_nonneg_right h3 hv]
    nlinarith [sq_nonneg v]

end OMA.RendezvousGrid
