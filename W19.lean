import W18

namespace OMA.RendezvousGrid
open MeasureTheory Set
open scoped ENNReal

/-- The one-direction price in the form used below, from the table that is already proved. -/
lemma dir_weak {t : ℝ} (ht : t ≤ 83 / 10) (h : Dir (83 / 10)) : Dir (ENNReal.ofReal t) := by
  intro ρ hρ
  refine le_trans ?_ (h ρ hρ)
  have : (83 / 10 : ℝ≥0∞) = ENNReal.ofReal (83 / 10) := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [this]; exact ENNReal.ofReal_le_ofReal ht

/-- A statement for all numbers below a + b from the two parts. -/
lemma glue {P : ℕ → Prop} {a b c : ℕ} (h1 : ∀ i, a ≤ i → i < b → P i) (h2 : ∀ i, b ≤ i → i < c → P i) : ∀ i, a ≤ i → i < c → P i := by
  intro i h3 h4; rcases Nat.lt_or_ge i b with h | h
  · exact h1 i h3 h
  · exact h2 i h h4

/-- Many rows with charges. The lists of the charges are read along with the words. -/
noncomputable def rowsC (c g ts n oK mK : ℕ) (cs : List ℕ) (tP tY tU tV : CT) (cU cV : ℕ) (yF yT : List (ℕ × ℕ)) : List (List Bool × List ℕ × List ℕ) → ℕ → Bool :=
  fun l => List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih i => rowC c g ts n oK mK cs tP tY tU tV cU cV yF yT a.1 i (blk cs i) a.2.1 a.2.2 && ih (Nat.add i 1)) l

lemma rowsC_ok {c g ts n oK mK : ℕ} {cs : List ℕ} {tP tY tU tV : CT} {cU cV : ℕ} {yF yT : List (ℕ × ℕ)} : ∀ (l : List (List Bool × List ℕ × List ℕ)) (i : ℕ),
    rowsC c g ts n oK mK cs tP tY tU tV cU cV yF yT l i = true → ∀ j < l.length,
      rowC c g ts n oK mK cs tP tY tU tV cU cV yF yT (l.getD j ([], [], [])).1 (i + j) (blk cs (i + j)) (l.getD j ([], [], [])).2.1 (l.getD j ([], [], [])).2.2 = true := by
  intro l
  induction l with
  | nil => intro i _ j h; simp at h
  | cons a l ih =>
    intro i h j hj
    have h' : (rowC c g ts n oK mK cs tP tY tU tV cU cV yF yT a.1 i (blk cs i) a.2.1 a.2.2 && rowsC c g ts n oK mK cs tP tY tU tV cU cV yF yT l (Nat.add i 1)) = true := h
    rw [Bool.and_eq_true] at h'
    obtain _ | j := j
    · exact h'.1
    · have := ih _ h'.2 j (by simpa using hj)
      rw [show i + (j + 1) = Nat.add i 1 + j by show _ = i + 1 + j; ring]; exact this

/-- The rows i0, …, i0 + k - 1 of a class. Z holds for each group its word and its two lists. -/
theorem rowsC_part {c g ts n oK mK i0 k : ℕ} {cs : List ℕ} {tP tY tU tV : CT} {cU cV : ℕ} {yF yT : List (ℕ × ℕ)} {Z : List (List Bool × List ℕ × List ℕ)}
    (h : rowsC c g ts n oK mK cs tP tY tU tV cU cV yF yT ((Z.drop i0).take k) i0 = true) :
    ∀ i, i0 ≤ i → i < i0 + k → i < Z.length → rowC c g ts n oK mK cs tP tY tU tV cU cV yF yT (Z.getD i ([], [], [])).1 i (blk cs i) (Z.getD i ([], [], [])).2.1 (Z.getD i ([], [], [])).2.2 = true := by
  intro i h1 h2 h3
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have := rowsC_ok _ _ h j (by simp; omega)
  have e : ((Z.drop i0).take k).getD j ([], [], []) = Z.getD (i0 + j) ([], [], []) := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  rwa [e] at this

end OMA.RendezvousGrid
