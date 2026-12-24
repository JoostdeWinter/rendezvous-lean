import W22

namespace OMA.RendezvousGrid

/-! ### Running sums of the columns, which save two of the three passes over a factor -/

lemma vc_small {n : ℕ} : ∀ {f : ℕ → ℕ}, (∀ i < n, f i < 2 ^ 64) → vc n f < 2 ^ (64 * n) := by
  induction n with
  | zero => intro f _; simp [vc]
  | succ n ih =>
    intro f h
    have h0 := h 0 (by omega)
    have h1 := ih (f := fun i => f (i + 1)) fun i hi => h (i + 1) (by omega)
    simp only [vc]
    have e : (2 : ℕ) ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by rw [← pow_add]; congr 1; ring
    rw [e]
    calc f 0 + 2 ^ 64 * vc n (fun i => f (i + 1)) < 2 ^ 64 + 2 ^ 64 * vc n (fun i => f (i + 1)) := by omega
      _ = 2 ^ 64 * (vc n (fun i => f (i + 1)) + 1) := by ring
      _ ≤ 2 ^ 64 * 2 ^ (64 * n) := Nat.mul_le_mul_left _ h1

/-- Column a of S holds the sums of the first a + 1 columns of t. -/
def Run (t S : CT) (r : ℕ) : Prop := ∀ a < r, look S a = vc r fun b => ∑ k ∈ Finset.range (a + 1), fd (t.col k) b

/-- The check of the running sums, from column a on. s is the sum so far. -/
noncomputable def runB (t S : CT) (r : ℕ) : ℕ → ℕ → ℕ → Bool :=
  fun n => Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih a s => (fun x => Nat.beq x (Nat.add s (cut 0 r (look t a))) && ih (Nat.add a 1) x) (look S a)) n

lemma runB_ok {t S : CT} {r : ℕ} (ht : ∀ k, look t k = t.col k) : ∀ (n a s : ℕ), runB t S r n a s = true → s = (vc r fun b => ∑ k ∈ Finset.range a, fd (t.col k) b) →
    ∀ i, a ≤ i → i < a + n → look S i = vc r fun b => ∑ k ∈ Finset.range (i + 1), fd (t.col k) b := by
  intro n
  induction n with
  | zero => intro a s _ _ i h1 h2; omega
  | succ n ih =>
    intro a s h hs i h1 h2
    have h' : (Nat.beq (look S a) (Nat.add s (cut 0 r (look t a))) && runB t S r n (Nat.add a 1) (look S a)) = true := h
    rw [Bool.and_eq_true] at h'
    have e1 : look S a = vc r fun b => ∑ k ∈ Finset.range (a + 1), fd (t.col k) b := by
      rw [Nat.eq_of_beq_eq_true h'.1, hs, ht, cut_eq]
      show vc r _ + vc r _ = _
      rw [vc_add]; exact vc_congr fun b _ => by rw [Finset.sum_range_succ, zero_add]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h3
    · exact e1
    · exact ih _ _ h'.2 e1 i h3 (by show i < a + 1 + n; omega)

/-- L digits from place o on of the sum of the first a + 1 columns. -/
noncomputable def sS (S : CT) (a o L : ℕ) : ℕ := Nat.mod (Nat.div (look S a) (Nat.pow 2 (Nat.mul 64 o))) (Nat.pow 2 (Nat.mul 64 L))

lemma sS_eq {t S : CT} {r a o L : ℕ} (hR : Run t S r) (ht : t.ok = true) (ha : a < r) (hr : r ≤ 4096) (ho : o + L ≤ r) : sS S a o L = t.sumT o L (Nat.add a 1) := by
  rw [CT.sumT_eq t _ ht]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ho
  have hb : ∀ b, ∑ k ∈ Finset.range (a + 1), fd (t.col k) b < 2 ^ 64 := fun b => lt_of_le_of_lt (fd_sum_le t (a + 1) b) (by omega)
  show look S a / 2 ^ (64 * o) % 2 ^ (64 * L) = _
  rw [hR a ha, add_assoc, vc_append, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (vc_small fun i _ => hb i), zero_add, vc_append,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (vc_small fun i _ => hb _)]

noncomputable def rowX' (c g o L o' len : ℕ) (t S : CT) (ys : List (ℕ × ℕ)) (v : List Bool) (i0 : ℕ) : Bool :=
  tst (ones L)
    (Nat.add (Nat.mul 1099511627776 (runN (ones L) v ys (ones L) (Nat.mul c (ones L)) (ones L) 0))
      (Nat.mul 8388608 (Nat.add (sS S (Nat.add o' i0) o L) (Nat.mul (sS S (Nat.add o' i0) (Nat.add o' i0) 1) (ones L)))))
    (Nat.add (Nat.mul (Nat.add g (Nat.mul (Nat.add (Nat.add o' i0) 1) 70368744177664)) (ones L)) (t.dotT o' len i0 o L (Nat.add (Nat.add o' i0) 1)))

lemma rowX'_eq {c g o L o' len i0 r : ℕ} {t S : CT} {ys : List (ℕ × ℕ)} {v : List Bool} (hR : Run t S r) (ht : t.ok = true) (ha : o' + i0 < r) (hr : r ≤ 4096) (ho : o + L ≤ r) :
    rowX' c g o L o' len t S ys v i0 = rowX c g o L o' len t ys v i0 := by
  unfold rowX' rowX
  rw [sS_eq (a := Nat.add o' i0) hR ht ha hr ho, sS_eq (a := Nat.add o' i0) (o := Nat.add o' i0) (L := 1) hR ht ha hr (by simpa using ha)]

noncomputable def rowP' (oK mK al : ℕ) (t S : CT) : ℕ :=
  Nat.sub (Nat.add (Nat.mul (Nat.add 2305843009213693952 (Nat.mul (Nat.add (Nat.add oK al) 1) 70368744177664)) (ones mK)) (t.dotT oK mK al oK mK (Nat.add (Nat.add oK al) 1)))
    (Nat.mul 8388608 (Nat.add (sS S (Nat.add oK al) oK mK) (Nat.mul (sS S (Nat.add oK al) (Nat.add oK al) 1) (ones mK))))

lemma rowP'_eq {oK mK al r : ℕ} {t S : CT} (hR : Run t S r) (ht : t.ok = true) (hal : al < mK) (hr : r ≤ 4096) (ho : oK + mK ≤ r) : rowP' oK mK al t S = rowP oK mK al t := by
  have ha : oK + al < r := by omega
  unfold rowP' rowP
  rw [sS_eq (a := Nat.add oK al) hR ht ha hr ho, sS_eq (a := Nat.add oK al) (o := Nat.add oK al) (L := 1) hR ht ha hr (by simpa using ha)]

noncomputable def rowC' (c g ts n oK mK : ℕ) (cs : List ℕ) (tP sP tY sY tU tV : CT) (cU cV : ℕ) (yF yT : List (ℕ × ℕ)) (v : List Bool) (i al : ℕ) (lU lV : List ℕ) : Bool :=
  okL n tU cU i lU && (okL n tV cV i lV &&
  (fun Y X0 M A B =>
    (fun r => (r false false yF && r false true yT) && (r true false yF && r true true yT) && Nat.ble (dig Y i) (Nat.add (dig X0 i) (Nat.add (Nat.mul 1099511627776 (Nat.add (Nat.mul 2 v.length) (R v v 0 c))) ts)))
      (fun (p q : Bool) (ys : List (ℕ × ℕ)) => tst (ones n)
        (Nat.add (Nat.add (Nat.add (Nat.mul 1099511627776 (runN (ones n) (v ++ [p]) ys (ones n) (Nat.mul c (ones n)) (ones n) 0)) X0) (Nat.mul 268435456 (Nat.add A B))) M)
        (Nat.add (Nat.add Y (cond p (Nat.mul 1431655766 A) 0)) (cond q 0 (Nat.mul 1431655766 B)))))
  (Nat.add (Nat.add (Nat.add (Nat.mul g (ones n)) (ex (rowP' oK mK al tP sP) cs)) (Nat.add (Nat.mul (Nat.mul (Nat.add i 1) 70368744177664) (ones n)) (tY.dotT 0 n i 0 n (Nat.add i 1))))
    (Nat.mul 32768 (Nat.add (chP n tU i lU) (chP n tV i lV))))
  (Nat.add (Nat.mul 2305843009213693952 (ones n)) (Nat.mul 8388608 (Nat.add (sS sY i 0 n) (Nat.mul (sS sY i i 1) (ones n)))))
  (Nat.mul 4611686018427387904 (ones (Nat.add i 1)))
  (cue n (look tU i)) (chW tV i lV))

lemma rowC'_eq {c g ts n oK mK r : ℕ} {cs : List ℕ} {tP sP tY sY tU tV : CT} {cU cV : ℕ} {yF yT : List (ℕ × ℕ)} {v : List Bool} {i al : ℕ} {lU lV : List ℕ}
    (hP : Run tP sP r) (hP' : tP.ok = true) (hY : Run tY sY n) (hY' : tY.ok = true) (hal : al < mK) (hr : r ≤ 4096) (ho : oK + mK ≤ r) (hi : i < n) (hn : n ≤ 4096) :
    rowC' c g ts n oK mK cs tP sP tY sY tU tV cU cV yF yT v i al lU lV = rowC c g ts n oK mK cs tP tY tU tV cU cV yF yT v i al lU lV := by
  unfold rowC' rowC
  rw [rowP'_eq hP hP' hal hr ho, sS_eq hY hY' hi hn (by omega), sS_eq (o := i) (L := 1) hY hY' hi hn (by omega)]

noncomputable def rowsX' (c g o L o' len : ℕ) (t S : CT) (ys : List (ℕ × ℕ)) : List (List Bool) → ℕ → Bool :=
  fun l => List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun v _ ih i => rowX' c g o L o' len t S ys v i && ih (Nat.add i 1)) l

lemma rowsX'_ok {c g o L o' len : ℕ} {t S : CT} {ys : List (ℕ × ℕ)} : ∀ (vs : List (List Bool)) (i : ℕ),
    rowsX' c g o L o' len t S ys vs i = true → ∀ j < vs.length, rowX' c g o L o' len t S ys (vs.getD j []) (i + j) = true := by
  intro vs
  induction vs with
  | nil => intro i _ j h; simp at h
  | cons v vs ih =>
    intro i h j hj
    have h' : (rowX' c g o L o' len t S ys v i && rowsX' c g o L o' len t S ys vs (Nat.add i 1)) = true := h
    rw [Bool.and_eq_true] at h'
    obtain _ | j := j
    · exact h'.1
    · have := ih _ h'.2 j (by simpa using hj)
      rw [show i + (j + 1) = Nat.add i 1 + j by show _ = i + 1 + j; ring]; exact this

/-- As partX, for the faster check. -/
lemma partX' {c g e s o' len i0 k b r : ℕ} {t S : CT} {ys : List (ℕ × ℕ)} {pw : List (List Bool)} (hR : Run t S r) (ht : t.ok = true)
    (h : rowsX' c g e s o' len t S ys ((pw.drop (o' + i0)).take k) i0 = true) (hb : i0 + k = b) (hl : pw.length = r) (hr : o' + b ≤ r) (hr4 : r ≤ 4096) (he : e + s ≤ r) :
    ∀ i, i0 ≤ i → i < b → rowX c g e s o' len t ys (pw.getD (o' + i) []) i = true := by
  intro i h1 h2
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have := rowsX'_ok _ _ h j (by simp; omega)
  have e : ((pw.drop (o' + i0)).take k).getD j [] = pw.getD (o' + (i0 + j)) [] := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_assoc]
  rwa [e, rowX'_eq hR ht (by omega) hr4 he] at this

noncomputable def rowsC' (c g ts n oK mK : ℕ) (cs : List ℕ) (tP sP tY sY tU tV : CT) (cU cV : ℕ) (yF yT : List (ℕ × ℕ)) : List (List Bool × List ℕ × List ℕ) → ℕ → Bool :=
  fun l => List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih i => rowC' c g ts n oK mK cs tP sP tY sY tU tV cU cV yF yT a.1 i (blk cs i) a.2.1 a.2.2 && ih (Nat.add i 1)) l

lemma rowsC'_ok {c g ts n oK mK : ℕ} {cs : List ℕ} {tP sP tY sY tU tV : CT} {cU cV : ℕ} {yF yT : List (ℕ × ℕ)} : ∀ (l : List (List Bool × List ℕ × List ℕ)) (i : ℕ),
    rowsC' c g ts n oK mK cs tP sP tY sY tU tV cU cV yF yT l i = true → ∀ j < l.length,
      rowC' c g ts n oK mK cs tP sP tY sY tU tV cU cV yF yT (l.getD j ([], [], [])).1 (i + j) (blk cs (i + j)) (l.getD j ([], [], [])).2.1 (l.getD j ([], [], [])).2.2 = true := by
  intro l
  induction l with
  | nil => intro i _ j h; simp at h
  | cons a l ih =>
    intro i h j hj
    have h' : (rowC' c g ts n oK mK cs tP sP tY sY tU tV cU cV yF yT a.1 i (blk cs i) a.2.1 a.2.2 && rowsC' c g ts n oK mK cs tP sP tY sY tU tV cU cV yF yT l (Nat.add i 1)) = true := h
    rw [Bool.and_eq_true] at h'
    obtain _ | j := j
    · exact h'.1
    · have := ih _ h'.2 j (by simpa using hj)
      rw [show i + (j + 1) = Nat.add i 1 + j by show _ = i + 1 + j; ring]; exact this

/-- As partC, for the faster check. -/
lemma partC' {c g ts n oK mK i0 k b r : ℕ} {cs : List ℕ} {tP sP tY sY tU tV : CT} {cU cV : ℕ} {yF yT : List (ℕ × ℕ)} {Z : List (List Bool × List ℕ × List ℕ)}
    (hP : Run tP sP r) (hP' : tP.ok = true) (hY : Run tY sY n) (hY' : tY.ok = true) (hs : cs.sum = n) (hc : cs.length = mK) (hr4 : r ≤ 4096) (ho : oK + mK ≤ r) (hn : n ≤ 4096)
    (h : rowsC' c g ts n oK mK cs tP sP tY sY tU tV cU cV yF yT ((Z.drop i0).take k) i0 = true) (hb : i0 + k = b) (hl : (Z.map Prod.fst).length = n) (hr : b ≤ n) :
    ∀ i, i0 ≤ i → i < b → rowC c g ts n oK mK cs tP tY tU tV cU cV yF yT (Z.getD i ([], [], [])).1 i (blk cs i) (Z.getD i ([], [], [])).2.1 (Z.getD i ([], [], [])).2.2 = true := by
  intro i h1 h2
  rw [List.length_map] at hl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have := rowsC'_ok _ _ h j (by simp; omega)
  have e : ((Z.drop i0).take k).getD j ([], [], []) = Z.getD (i0 + j) ([], [], []) := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  rwa [e, rowC'_eq hP hP' hY hY' (by rw [← hc]; exact blk_lt cs _ (by omega)) hr4 ho (by omega) hn] at this

/-- The running sums of the columns, read once when a file is built. -/
def mkR (t : CT) (r : ℕ) : CT :=
  let a := (List.range r).foldl (fun (p : Array ℕ × ℕ) k => let s := p.2 + cut 0 r (t.col k); (p.1.push s, s)) (#[], 0)
  mkA a.1 20 0 r

lemma look_col : ∀ (t : CT) (k : ℕ), k < t.sz → t.ok = true → look t k = t.col k := by
  intro t
  induction t with
  | lf c => intro k h _; simp only [CT.sz] at h; obtain rfl : k = 0 := by omega
            rfl
  | nd s l r hl hr =>
    intro k h hok
    simp only [CT.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨h1, h2⟩, h3⟩ := hok
    have h1 := Nat.eq_of_beq_eq_true h1
    show cond (Nat.ble (Nat.add k 1) s) (look l k) (look r (Nat.sub k s)) = if k < s then l.col k else r.col (k - s)
    by_cases hk : k < s
    · rw [Nat.ble_eq_true_of_le (show Nat.add k 1 ≤ s from hk), if_pos hk]; exact hl k (by omega) h2
    · rw [if_neg hk]
      have : Nat.ble (Nat.add k 1) s = false := by
        cases hb : Nat.ble (Nat.add k 1) s with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true hb) (by simpa using hk)
      rw [this]; exact hr (k - s) (by simp only [CT.sz, Nat.add_eq] at h; omega) h3

lemma runB_ok' {t S : CT} {r : ℕ} (h : runB t S r r 0 0 = true) (hs : t.sz = r) (ht : t.ok = true) : Run t S r := by
  have z : (0 : ℕ) = vc r fun b => ∑ k ∈ Finset.range 0, fd (t.col k) b := by simp [vc_zero]
  have key : ∀ (n a s : ℕ), a + n ≤ r → runB t S r n a s = true → s = (vc r fun b => ∑ k ∈ Finset.range a, fd (t.col k) b) →
      ∀ i, a ≤ i → i < a + n → look S i = vc r fun b => ∑ k ∈ Finset.range (i + 1), fd (t.col k) b := by
    intro n
    induction n with
    | zero => intro a s _ _ _ i h1 h2; omega
    | succ n ih =>
      intro a s hn h hs' i h1 h2
      have h' : (Nat.beq (look S a) (Nat.add s (cut 0 r (look t a))) && runB t S r n (Nat.add a 1) (look S a)) = true := h
      rw [Bool.and_eq_true] at h'
      have e1 : look S a = vc r fun b => ∑ k ∈ Finset.range (a + 1), fd (t.col k) b := by
        rw [Nat.eq_of_beq_eq_true h'.1, hs', look_col t a (by omega) ht, cut_eq]
        show vc r _ + vc r _ = _
        rw [vc_add]; exact vc_congr fun b _ => by rw [Finset.sum_range_succ, zero_add]
      rcases Nat.eq_or_lt_of_le h1 with rfl | h3
      · exact e1
      · exact ih _ _ (by show a + 1 + n ≤ r; omega) h'.2 e1 i h3 (by show i < a + 1 + n; omega)
  intro a ha
  exact key r 0 0 (by omega) h z a (by omega) (by omega)

end OMA.RendezvousGrid
