import W3

namespace OMA.RendezvousGrid
open MeasureTheory Set Tr
open scoped ENNReal

/-! ### The row calculation is a lower bound for the outstanding times -/

lemma G_nil (m s : ℕ) : G m s [] = G m s [false] := by simp only [G, pos]; split_ifs <;> omega

lemma G_greedy (a b : ℕ) (x : Bool) (xs : List Bool) :
    G (min a b) (a + b) (x :: xs) = pos a + pos b + G (min (stA a x (gl a b)) (stB b x (gl a b))) (stA a x (gl a b) + stB b x (gl a b)) xs := by
  rw [← pos_min_sum]
  have key : (min (stA a x (gl a b)) (stB b x (gl a b)) = if x then min a b else min a b - 1) ∧
      (stA a x (gl a b) + stB b x (gl a b) = if x then a + b + pos (min a b) else a + b - 1) := by
    unfold stA stB gl pos
    rcases eq_or_ne a 0 with rfl | ha
    · rcases eq_or_ne b 0 with rfl | hb
      · cases x <;> simp
      · cases x <;> simp [hb]
    · rcases eq_or_ne b 0 with rfl | hb
      · cases x <;> simp [ha]
      · by_cases h : a ≤ b <;> cases x <;> simp [ha, hb, h] <;> omega
  rw [key.1, key.2]
  cases x <;> simp [G]

lemma runW_zero (T : ℕ) : ∀ (v u : List Bool) (a b c : ℕ), v.length ≤ T → u.length ≤ T → runW T v u a b 0 c = c + R v u a b := by
  induction T with
  | zero =>
    intro v u a b c hv hu
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hv)
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hu)
    simp only [runW, R, G]; omega
  | succ T ih =>
    intro v u a b c hv hu
    have hv' : v.tail.length ≤ T := by rw [List.length_tail]; omega
    have hu' : u.tail.length ≤ T := by rw [List.length_tail]; omega
    rcases u with _ | ⟨y, u⟩
    · simp only [runW, ite_self]
      rw [ih _ _ _ _ _ hv' hu']
      simp only [List.head?_nil, Option.getD_none, List.tail_nil, R]
      have : G (min a b) (a + b) v = G (min a b) (a + b) (v.headD false :: v.tail) := by
        rcases v with _ | ⟨x, v⟩
        · exact G_nil _ _
        · rfl
      rw [this, G_greedy]; omega
    · simp only [runW, ite_self]
      rw [ih _ _ _ _ _ hv' hu']
      simp only [List.head?_cons, Option.getD_some, List.tail_cons, R]; omega

lemma runW_one (p v u : List Bool) : ∀ (T a b c : ℕ), (p ++ true :: v).length ≤ T → (p ++ false :: u).length ≤ T →
    runW T (p ++ true :: v) (p ++ false :: u) a b 1 c = c + (p.length + 1) + R (p ++ true :: v) (p ++ false :: u) a b := by
  induction p with
  | nil =>
    intro T a b c hv hu
    obtain _ | T := T
    · simp at hv
    simp only [List.nil_append, List.length_cons] at hv hu
    simp only [List.nil_append, runW, List.headD_cons, List.head?_cons, Option.getD_some, List.tail_cons, Bool.true_eq_false, if_false, R, List.length_nil]
    rw [runW_zero T v u _ _ _ (by omega) (by omega)]; omega
  | cons x p ih =>
    intro T a b c hv hu
    obtain _ | T := T
    · simp at hv
    simp only [List.cons_append, List.length_cons] at hv hu
    simp only [List.cons_append, runW, List.headD_cons, List.head?_cons, Option.getD_some, List.tail_cons, if_true, R, List.length_cons]
    rw [ih T _ _ _ (by omega) (by omega)]; omega

lemma ext_append (p u : List Bool) : ∀ w : W, ext (p ++ u) w → ∀ i < p.length, w i = p.getD i false := by
  induction p with
  | nil => intro w _ i hi; simp at hi
  | cons b p ih =>
    intro w h i hi
    obtain _ | i := i
    · exact h.1
    · have := ih (sh 1 w) h.2 i (by simpa using hi)
      simpa [sh, Nat.add_comm] using this

/-- All three outstanding times of two walks that start with plus, seen after the first move or later.
The opposite meeting is c half-units away. -/
noncomputable def T3 (c : ℕ) (w₁ w₂ : W) : ℝ≥0∞ := tau 2 1 (-1) 0 w₁ w₂ + Rm 1 c w₁ w₂

/-- The words u and v agree up to a letter which is minus in u and plus in v. -/
def Lex (u v : List Bool) : Prop := ∃ p u' v', u = p ++ false :: u' ∧ v = p ++ true :: v'

theorem runW_le {T c : ℕ} {u v : List Bool} (h : Lex u v) (hu : u.length ≤ T) (hv : v.length ≤ T) (w₁ w₂ : W) (h1 : ext v w₁) (h2 : ext u w₂) :
    ((runW T v u 1 c 1 0 : ℕ) : ℝ≥0∞) ≤ T3 c w₁ w₂ := by
  obtain ⟨p, u', v', rfl, rfl⟩ := h
  rw [runW_one p v' u' T 1 c 0 hv hu, zero_add, Nat.cast_add]
  refine add_le_add (le_iInf fun ⟨k, hk⟩ => ?_) (R_le _ _ _ _ _ _ h1 h2)
  have : p.length + 1 ≤ k := by
    by_contra hlt
    have : walk w₁ k = walk w₂ k := walk_congr fun i hi => by
      rw [ext_append p _ w₁ h1 i (by omega), ext_append p _ w₂ h2 i (by omega)]
    rw [this] at hk; omega
  exact_mod_cast this

/-- The words of a tree, the largest first. -/
def lvs : Tr → List (List Bool)
  | L => [[]]
  | N _ l r => (lvs r).map (true :: ·) ++ (lvs l).map (false :: ·)

lemma lvs_lex (t : Tr) : (lvs t).Pairwise fun v u => Lex u v := by
  induction t with
  | L => simp [lvs]
  | N a l r hl hr =>
    have m : ∀ (b : Bool) (s : List (List Bool)), s.Pairwise (fun v u => Lex u v) → (s.map (b :: ·)).Pairwise fun v u => Lex u v := by
      intro b s h
      refine List.pairwise_map.2 (h.imp ?_)
      rintro u v ⟨p, u', v', rfl, rfl⟩
      exact ⟨b :: p, u', v', rfl, rfl⟩
    refine List.pairwise_append.2 ⟨m _ _ hr, m _ _ hl, ?_⟩
    intro u hu v hv
    obtain ⟨u', _, rfl⟩ := List.mem_map.1 hu
    obtain ⟨v', _, rfl⟩ := List.mem_map.1 hv
    exact ⟨[], v', u', rfl, rfl⟩

lemma Lex.snoc {u v : List Bool} (h : Lex u v) (x y : List Bool) : Lex (u ++ x) (v ++ y) := by
  obtain ⟨p, u', v', rfl, rfl⟩ := h
  exact ⟨p, u' ++ x, v' ++ y, by simp, by simp⟩

end OMA.RendezvousGrid
