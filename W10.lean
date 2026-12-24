import W9

namespace OMA.RendezvousGrid

/-! ### Letters of many words, bounds, and the check of one row -/

/-- Letters and end marks of a list of words, letter by letter. -/
def letList : ℕ → List (List Bool) → List (ℕ × ℕ)
  | 0, _ => []
  | T + 1, ws => (pack 10 64 (ws.map fun w => match w with | true :: _ => 1 | _ => 0), pack 10 64 (ws.map fun w => match w with | [] => 1 | _ => 0)) ::
      letList T (ws.map List.tail)

lemma letList_length (T : ℕ) : ∀ ws, (letList T ws).length = T := by
  induction T with
  | zero => intro ws; rfl
  | succ T ih => intro ws; simp [letList, ih]

lemma pack_vc (f : List Bool → ℕ) (ws : List (List Bool)) :
    pack 10 64 (ws.map f) = vc ws.length fun i => (ws.map f).getD i 0 := by
  rw [pack_val, vc_list, List.length_map]

lemma getD_map' (f : List Bool → ℕ) (ws : List (List Bool)) {i : ℕ} (hi : i < ws.length) : (ws.map f).getD i 0 = f (ws.getD i []) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

lemma letList_lets : ∀ (T : ℕ) (ws : List (List Bool)), Lets ws.length (letList T ws) fun i => ws.getD i [] := by
  intro T
  induction T with
  | zero => intro ws t ht; simp [letList] at ht
  | succ T ih =>
    intro ws t ht
    obtain _ | t := t
    · simp only [letList, List.getD_cons_zero, List.drop_zero]
      constructor
      · rw [pack_vc]
        refine vc_congr fun i hi => ?_
        rw [getD_map' _ _ hi]
        rcases ws.getD i [] with _ | ⟨_ | _, _⟩ <;> rfl
      · rw [pack_vc]
        refine vc_congr fun i hi => ?_
        rw [getD_map' _ _ hi]
        rcases ws.getD i [] with _ | ⟨_, _⟩ <;> simp
    · have h := ih (ws.map List.tail) t (by simpa [letList] using ht)
      rw [List.length_map] at h
      have e : ∀ i < ws.length, (ws.map List.tail).getD i [] = (ws.getD i []).tail := fun i hi => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
      simp only [letList, List.getD_cons_succ]
      refine ⟨h.1.trans (vc_congr fun i hi => ?_), h.2.trans (vc_congr fun i hi => ?_)⟩
      · simp only [e i hi, List.drop_tail]
      · simp only [e i hi, List.drop_tail]

/-- The lanes from o on. -/
def shl (o : ℕ) (ys : List (ℕ × ℕ)) : List (ℕ × ℕ) := ys.map fun y => (Nat.div y.1 (Nat.pow 2 (Nat.mul 64 o)), Nat.div y.2 (Nat.pow 2 (Nat.mul 64 o)))

lemma vc_shift (o L : ℕ) (f : ℕ → ℕ) (hf : ∀ i < o, f i < 2 ^ 64) : vc (o + L) f / 2 ^ (64 * o) = vc L fun i => f (o + i) := by
  induction o generalizing f with
  | zero => simp
  | succ o ih =>
    have e : o + 1 + L = (o + L) + 1 := by ring
    rw [e]; simp only [vc]
    rw [show 64 * (o + 1) = 64 + 64 * o by ring, pow_add, ← Nat.div_div_eq_div_mul]
    have h0 := hf 0 (by omega)
    rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h0, zero_add, ih (fun i => f (i + 1)) fun i hi => hf (i + 1) (by omega)]
    exact vc_congr fun i _ => by rw [show o + i + 1 = o + 1 + i by ring]

lemma shl_lets {o L : ℕ} {ys : List (ℕ × ℕ)} {U : ℕ → List Bool} (h : Lets (o + L) ys U) : Lets L (shl o ys) fun i => U (o + i) := by
  intro t ht
  have ht' : t < ys.length := by simpa [shl] using ht
  have e : (shl o ys).getD t (0, 0) = ((ys.getD t (0, 0)).1 / 2 ^ (64 * o), (ys.getD t (0, 0)).2 / 2 ^ (64 * o)) := by
    simp only [shl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht', Option.map_some, Option.getD_some]; rfl
  obtain ⟨h1, h2⟩ := h t ht'
  rw [e, h1, h2]
  constructor
  · exact vc_shift _ _ _ fun i _ => lt_of_le_of_lt (toNat_le _) (by norm_num)
  · exact vc_shift _ _ _ fun i _ => by split_ifs <;> norm_num

lemma stA_le (a : ℕ) (x y : Bool) : stA a x y ≤ a + 1 := by have := toNat_le x; unfold stA; split_ifs <;> omega
lemma stB_le (a : ℕ) (x y : Bool) : stB a x y ≤ a + 1 := by have := toNat_le x; have := toNat_le y; unfold stB; split_ifs <;> omega

/-- A crude upper bound for the cost of a row. -/
lemma runW_bd : ∀ (T : ℕ) (v u : List Bool) (a b e c : ℕ), e ≤ 1 → runW T v u a b e c ≤ c + 3 * T + 3 * (a + b + 2 * T) := by
  intro T
  induction T with
  | zero => intro v u a b e c _; simp only [runW]; have := min_le_left a b; omega
  | succ T ih =>
    intro v u a b e c he
    simp only [runW]
    refine le_trans (ih _ _ _ _ _ _ (by split_ifs <;> omega)) ?_
    have h1 := stA_le a (v.headD false) (u.head?.getD (gl a b))
    have h2 := stB_le b (v.headD false) (u.head?.getD (gl a b))
    have h3 := pos_le a; have h4 := pos_le b
    omega

lemma fd_sum_le (t : CT) (n j : ℕ) : ∑ k ∈ Finset.range n, fd (t.col k) j ≤ n * 16777216 := by
  calc _ ≤ ∑ k ∈ Finset.range n, 16777216 := Finset.sum_le_sum fun k _ => (fd_lt _ _).le
    _ = _ := by simp

lemma fd_dot_le (t : CT) (n i j : ℕ) : ∑ k ∈ Finset.range n, fd (t.col k) i * fd (t.col k) j ≤ n * 281474976710656 := by
  calc _ ≤ ∑ k ∈ Finset.range n, 281474976710656 := Finset.sum_le_sum fun k _ =>
        le_trans (Nat.mul_le_mul (fd_lt _ _).le (fd_lt _ _).le) (by norm_num)
    _ = _ := by simp

end OMA.RendezvousGrid
