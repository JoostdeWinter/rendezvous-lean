import W16

namespace OMA.RendezvousGrid

/-- What the row check with charges proves. -/
theorem rowC_ok {c g ts n oK mK r : ℕ} {cs : List ℕ} {tP tY tU tV : CT} {cU cV : ℕ} {yF yT : List (ℕ × ℕ)} {v : List Bool} {i : ℕ} {lU lV : List ℕ} {U : ℕ → List Bool} {T : ℕ}
    (hn : cs.sum = n) (hm : cs.length = mK) (hi : i < n) (hn2 : n ≤ 4096) (hor : oK + mK ≤ r) (hr : r ≤ 4096)
    (hP : tP.ok = true) (hY : tY.ok = true) (hcU : Cols n tU cU) (hcV : Cols n tV cV)
    (hF : Lets n yF fun j => U j ++ [false]) (hT : Lets n yT fun j => U j ++ [true]) (hlF : yF.length = T) (hlT : yT.length = T) (hT2 : T ≤ 40) (hc : c ≤ 2) (hg : g ≤ 2 ^ 47)
    (h : rowC c g ts n oK mK cs tP tY tU tV cU cV yF yT v i (blk cs i) lU lV = true) :
    (∀ j, i < j → j < n → ∀ p q : Bool, (g : ℤ) + ∑ k ∈ Finset.range r, ent tP (oK + blk cs i) k * ent tP (oK + blk cs j) k + ∑ k ∈ Finset.range n, ent tY i k * ent tY j k +
        32768 * (∑ k ∈ Finset.range n, chU tU k i * chU tU k j + ∑ k ∈ Finset.range n, chV tV i k * chV tV j k : ℕ) +
        (if p then 1431655766 * (chU tU i j : ℤ) else 0) + (if q then 0 else 1431655766 * (chV tV i j : ℤ)) ≤
      1099511627776 * runW T (v ++ [p]) (U j ++ [q]) 1 c 1 0 + 268435456 * (chU tU i j + chV tV i j : ℕ)) ∧
    (g : ℤ) + ∑ k ∈ Finset.range r, ent tP (oK + blk cs i) k * ent tP (oK + blk cs i) k + ∑ k ∈ Finset.range n, ent tY i k * ent tY i k +
        32768 * (∑ k ∈ Finset.range n, chU tU k i * chU tU k i + ∑ k ∈ Finset.range n, chV tV i k * chV tV i k : ℕ) ≤
      1099511627776 * (2 * v.length + R v v 0 c : ℕ) + ts := by
  set al := blk cs i with hal
  have hal2 : al < mK := by rw [← hm]; exact blk_lt cs i (by omega)
  have hge : ∀ j, i ≤ j → j < n → al ≤ blk cs j := fun j h1 h2 => blk_mono cs h1 (by omega)
  have b0 : ∀ b, rowPd oK al tP b < 2 ^ 62 := fun b => by
    have a3 := fd_dot_le tP (oK + al + 1) (oK + al) (oK + b)
    unfold rowPd; omega
  unfold rowC at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨hU, hV, h⟩ := h
  rw [chP_eq hn2 hcU hi hU, chP_eq hn2 hcV hi hV, chW_eq hn2 hcV hi hV, cue_eq] at h
  set A : ℕ → ℕ := fun j => ∑ k ∈ Finset.range (i + 1), fd (tY.col k) i * fd (tY.col k) j with hA
  set S : ℕ → ℕ := fun j => ∑ k ∈ Finset.range (i + 1), fd (tY.col k) j with hS
  set Cu : ℕ → ℕ := fun j => ∑ k ∈ Finset.range n, fe (look tU k) i * fe (look tU k) j with hCu
  set Cv : ℕ → ℕ := fun j => ∑ k ∈ Finset.range n, fe (look tV k) i * fe (look tV k) j with hCv
  set O1 : ℕ → ℕ := fe (look tU i) with hO1
  set O2 : ℕ → ℕ := fun j => fe (look tV j) i with hO2
  have a1 : ∀ j, S j ≤ (i + 1) * 16777216 := fun j => fd_sum_le tY _ _
  have a3 : ∀ j, A j ≤ (i + 1) * 281474976710656 := fun j => fd_dot_le tY _ _ _
  have c1 : ∀ j, Cu j ≤ n * 16777216 := fun j => chP_le n tU i j
  have c2 : ∀ j, Cv j ≤ n * 16777216 := fun j => chP_le n tV i j
  have d1 : ∀ j, O1 j < 4096 := fun j => fe_lt _ _
  have d2 : ∀ j, O2 j < 4096 := fun j => fe_lt _ _
  set Yf : ℕ → ℕ := fun j => g + rowPd oK al tP (blk cs j) + ((i + 1) * 70368744177664 + A j) + 32768 * (Cu j + Cv j) with hYf
  set Xf : ℕ → ℕ := fun j => 2305843009213693952 + 8388608 * (S j + S i) with hXf
  have eY : (Nat.add (Nat.add (Nat.add (Nat.mul g (ones n)) (ex (rowP oK mK al tP) cs)) (Nat.add (Nat.mul (Nat.mul (Nat.add i 1) 70368744177664) (ones n)) (tY.dotT 0 n i 0 n (Nat.add i 1))))
      (Nat.mul 32768 (Nat.add (vc n Cu) (vc n Cv)))) = vc n Yf := by
    rw [rowP_eq hP hal2 (by omega), CT.dotT_eq hi tY _ hY]
    have e : ex (vc mK (rowPd oK al tP)) cs = vc n fun j => rowPd oK al tP (blk cs j) := by
      rw [← hm, ← hn]; exact ex_eq cs _ fun b _ => lt_trans (b0 b) (by norm_num)
    rw [e]
    show g * ones n + vc n _ + ((i + 1) * 70368744177664 * ones n + vc n _) + 32768 * (vc n _ + vc n _) = _
    rw [ones_eq, vc_mul, vc_mul, vc_add, vc_add, vc_add, vc_add, vc_mul, vc_add]
    exact vc_congr fun j _ => by rw [hYf, hA]; simp
  have eX : (Nat.add (Nat.mul 2305843009213693952 (ones n)) (Nat.mul 8388608 (Nat.add (tY.sumT 0 n (Nat.add i 1)) (Nat.mul (tY.sumT i 1 (Nat.add i 1)) (ones n))))) = vc n Xf := by
    rw [sum_one tY hY, CT.sumT_eq tY _ hY]
    show 2305843009213693952 * ones n + 8388608 * (vc n _ + _ * ones n) = _
    rw [ones_eq, vc_mul, vc_mul, vc_add, vc_mul, vc_add]
    exact vc_congr fun j _ => by rw [hXf, hS]; simp
  rw [eY, eX] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨tff, tft⟩, ttf, ttt⟩, h2⟩ := h
  have yb : ∀ j, Yf j < 2 ^ 63 - 2 ^ 46 := fun j => by have := b0 (blk cs j); have := a3 j; have := c1 j; have := c2 j; simp only [hYf]; omega
  have xb : ∀ j, Xf j < 2 ^ 63 := fun j => by have := a1 j; have := a1 i; simp only [hXf]; omega
  have s1 : ((S i : ℕ) : ℤ) = (∑ k ∈ Finset.range (i + 1), fd (tY.col k) i : ℕ) := rfl
  -- the true sums of the charges are at most the computed ones
  have uu : ∀ j, ∑ k ∈ Finset.range n, chU tU k i * chU tU k j ≤ Cu j := fun j => Finset.sum_le_sum fun k _ =>
    Nat.mul_le_mul (by unfold chU; split_ifs <;> simp) (by unfold chU; split_ifs <;> simp)
  have vv : ∀ j, ∑ k ∈ Finset.range n, chV tV i k * chV tV j k ≤ Cv j := fun j => Finset.sum_le_sum fun k _ =>
    Nat.mul_le_mul (by unfold chV; split_ifs <;> simp) (by unfold chV; split_ifs <;> simp)
  -- one of the four comparisons
  have one : ∀ (p q : Bool) (ys : List (ℕ × ℕ)), Lets n ys (fun j => U j ++ [q]) → ys.length = T →
      tst (ones n) (Nat.add (Nat.add (Nat.add (Nat.mul 1099511627776 (runN (ones n) (v ++ [p]) ys (ones n) (Nat.mul c (ones n)) (ones n) 0)) (vc n Xf)) (Nat.mul 268435456 (Nat.add (vc n O1) (vc n O2))))
        (Nat.mul 4611686018427387904 (ones (Nat.add i 1)))) (Nat.add (Nat.add (vc n Yf) (cond p (Nat.mul 1431655766 (vc n O1)) 0)) (cond q 0 (Nat.mul 1431655766 (vc n O2)))) = true →
      ∀ j, i < j → j < n → Yf j + (if p then 1431655766 * O1 j else 0) + (if q then 0 else 1431655766 * O2 j) ≤
        1099511627776 * runW T (v ++ [p]) (U j ++ [q]) 1 c 1 0 + Xf j + 268435456 * (O1 j + O2 j) := by
    intro p q ys hys hlen ht j hij hj
    rw [run_eq (v ++ [p]) c hys (by omega) hc, ones_pad (show Nat.add i 1 ≤ n from hi), hlen] at ht
    have e3 : Nat.add (Nat.add (Nat.add (Nat.mul 1099511627776 (vc n fun j => runW T (v ++ [p]) (U j ++ [q]) 1 c 1 0)) (vc n Xf)) (Nat.mul 268435456 (Nat.add (vc n O1) (vc n O2))))
        (Nat.mul 4611686018427387904 (vc n fun j => if j < Nat.add i 1 then 1 else 0)) =
        vc n fun j => 1099511627776 * runW T (v ++ [p]) (U j ++ [q]) 1 c 1 0 + Xf j + 268435456 * (O1 j + O2 j) + 4611686018427387904 * if j < i + 1 then 1 else 0 := by
      show 1099511627776 * vc n _ + vc n _ + 268435456 * (vc n _ + vc n _) + 4611686018427387904 * vc n _ = _
      rw [vc_mul, vc_mul, vc_add, vc_add, vc_mul, vc_add, vc_add]
    have e4 : Nat.add (Nat.add (vc n Yf) (cond p (Nat.mul 1431655766 (vc n O1)) 0)) (cond q 0 (Nat.mul 1431655766 (vc n O2))) =
        vc n fun j => Yf j + (if p then 1431655766 * O1 j else 0) + (if q then 0 else 1431655766 * O2 j) := by
      have k1 : cond p (Nat.mul 1431655766 (vc n O1)) 0 = vc n fun j => if p then 1431655766 * O1 j else 0 := by
        cases p
        · simp [vc_zero]
        · show 1431655766 * vc n O1 = _; rw [vc_mul]; simp
      have k2 : cond q 0 (Nat.mul 1431655766 (vc n O2)) = vc n fun j => if q then 0 else 1431655766 * O2 j := by
        cases q
        · show 1431655766 * vc n O2 = _; rw [vc_mul]; simp
        · simp [vc_zero]
      rw [k1, k2]; show vc n _ + vc n _ + vc n _ = _; rw [vc_add, vc_add]
    rw [e3, e4] at ht
    have h3 := tst_le (fun j _ => ?_) (fun j _ => ?_) ht j hj
    · have hz : (if j < i + 1 then (1 : ℕ) else 0) = 0 := if_neg (by omega)
      beta_reduce at h3; rw [hz, Nat.mul_zero, Nat.add_zero] at h3; exact h3
    · have q1 := runW_bd T (v ++ [p]) (U j ++ [q]) 1 c 1 0 le_rfl
      have := a1 j; have := a1 i; have := d1 j; have := d2 j; simp only [hXf]; split_ifs <;> omega
    · have := yb j; have := d1 j; have := d2 j; split_ifs <;> omega
  constructor
  · intro j hij hj p q
    have h4 : Yf j + (if p then 1431655766 * O1 j else 0) + (if q then 0 else 1431655766 * O2 j) ≤
        1099511627776 * runW T (v ++ [p]) (U j ++ [q]) 1 c 1 0 + Xf j + 268435456 * (O1 j + O2 j) := by
      cases p <;> cases q
      · exact one false false yF hF hlF tff j hij hj
      · exact one false true yT hT hlT tft j hij hj
      · exact one true false yF hF hlF ttf j hij hj
      · exact one true true yT hT hlT ttt j hij hj
    obtain ⟨p1, _⟩ := rowPd_val (t := tP) (hge j hij.le hj) (show oK + al < r by omega) hr
    have g1 : chU tU i j = O1 j := by unfold chU; rw [if_pos hij]
    have g2 : chV tV i j = O2 j := by unfold chV; rw [if_pos hij]
    rw [ent_mul tY hij.le hi, g1, g2]
    have m1 := uu j; have m2 := vv j
    have h5 : g + rowPd oK al tP (blk cs j) + ((i + 1) * 70368744177664 + A j) + 32768 * (∑ k ∈ Finset.range n, chU tU k i * chU tU k j + ∑ k ∈ Finset.range n, chV tV i k * chV tV j k) +
        (if p then 1431655766 * O1 j else 0) + (if q then 0 else 1431655766 * O2 j) ≤ 1099511627776 * runW T (v ++ [p]) (U j ++ [q]) 1 c 1 0 + (2305843009213693952 + 8388608 * (S j + S i)) + 268435456 * (O1 j + O2 j) := by
      simp only [hYf, hXf] at h4; omega
    have h6 : ((g + rowPd oK al tP (blk cs j) + ((i + 1) * 70368744177664 + A j) + 32768 * (∑ k ∈ Finset.range n, chU tU k i * chU tU k j + ∑ k ∈ Finset.range n, chV tV i k * chV tV j k) +
        (if p then 1431655766 * O1 j else 0) + (if q then 0 else 1431655766 * O2 j) : ℕ) : ℤ) ≤ (1099511627776 * runW T (v ++ [p]) (U j ++ [q]) 1 c 1 0 + (2305843009213693952 + 8388608 * (S j + S i)) + 268435456 * (O1 j + O2 j) : ℕ) := by
      exact_mod_cast h5
    have e4 : ((A j : ℕ) : ℤ) = (∑ k ∈ Finset.range (i + 1), fd (tY.col k) i * fd (tY.col k) j : ℕ) := rfl
    have e5 : ((S j : ℕ) : ℤ) = (∑ k ∈ Finset.range (i + 1), fd (tY.col k) j : ℕ) := rfl
    rw [← e4, ← e5, ← s1]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, p1] at h6 ⊢
    linarith
  · have h3 := Nat.le_of_ble_eq_true h2
    rw [dig_vc (fun j _ => lt_trans (yb j) (by norm_num)) hi, dig_vc (fun j _ => lt_trans (xb j) (by norm_num)) hi] at h3
    obtain ⟨p1, _⟩ := rowPd_val (t := tP) (hge i le_rfl hi) (show oK + al < r by omega) hr
    rw [ent_mul tY le_rfl hi]
    have m1 := uu i; have m2 := vv i
    have h5 : g + rowPd oK al tP (blk cs i) + ((i + 1) * 70368744177664 + A i) + 32768 * (∑ k ∈ Finset.range n, chU tU k i * chU tU k i + ∑ k ∈ Finset.range n, chV tV i k * chV tV i k) ≤
        2305843009213693952 + 8388608 * (S i + S i) + (1099511627776 * (2 * v.length + R v v 0 c) + ts) := by
      have h3' : Yf i ≤ Xf i + (1099511627776 * (2 * v.length + R v v 0 c) + ts) := h3
      simp only [hYf, hXf] at h3'; omega
    have h6 : ((g + rowPd oK al tP (blk cs i) + ((i + 1) * 70368744177664 + A i) + 32768 * (∑ k ∈ Finset.range n, chU tU k i * chU tU k i + ∑ k ∈ Finset.range n, chV tV i k * chV tV i k) : ℕ) : ℤ) ≤
        (2305843009213693952 + 8388608 * (S i + S i) + (1099511627776 * (2 * v.length + R v v 0 c) + ts) : ℕ) := by exact_mod_cast h5
    have e4 : ((A i : ℕ) : ℤ) = (∑ k ∈ Finset.range (i + 1), fd (tY.col k) i * fd (tY.col k) i : ℕ) := rfl
    rw [← hal] at h6
    rw [← e4, ← s1]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, p1] at h6 ⊢
    linarith

end OMA.RendezvousGrid
