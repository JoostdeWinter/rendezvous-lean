import W15

namespace OMA.RendezvousGrid

/-! ### The check of one row with charges for wrong moves -/

/-- Column k of a tree, written with the recursor. -/
noncomputable def look (t : CT) : ℕ → ℕ :=
  CT.rec (motive := fun _ => ℕ → ℕ) (fun c _ => c) (fun s _ _ il ir k => cond (Nat.ble (Nat.add k 1) s) (il k) (ir (Nat.sub k s))) t

/-- A digit of 12 bits. -/
def fe (c j : ℕ) : ℕ := dig c j % 4096
def cue (n c : ℕ) : ℕ := Nat.land c (Nat.mul 4095 (ones n))
def re (c p : ℕ) : ℕ := Nat.mod (Nat.div c p) 4096

lemma fe_lt (c j : ℕ) : fe c j < 4096 := Nat.mod_lt _ (by norm_num)

lemma cue_eq (n c : ℕ) : cue n c = vc n (fe c) := by
  show c &&& (4095 * ones n) = _
  rw [ones_eq, vc_mul, land_vc n _ (fun _ _ => by norm_num)]
  exact vc_congr fun j _ => Nat.and_two_pow_sub_one_eq_mod _ 12

lemma re_eq (c i : ℕ) : re c (Nat.pow 2 (Nat.mul 64 i)) = fe c i := by
  show c / 2 ^ (64 * i) % 4096 = c / 2 ^ (64 * i) % 2 ^ 64 % 4096
  rw [Nat.mod_mod_of_dvd _ (by norm_num)]

/-- A sum over a list. -/
noncomputable def ls (F : ℕ → ℕ) (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun k _ s => Nat.add (F k) s) l

lemma ls_eq (F : ℕ → ℕ) (l : List ℕ) : ls F l = (l.map F).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

/-- A sum over all k below n. -/
noncomputable def tot (F : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k s => Nat.add s (F k)) n

lemma tot_eq (F : ℕ → ℕ) (n : ℕ) : tot F n = ∑ k ∈ Finset.range n, F k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- The list increases, starts at b or later and ends before n. -/
def inc (n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, k :: l => Nat.ble b k && (Nat.ble (Nat.add k 1) n && inc n (Nat.add k 1) l)

lemma inc_ok (n : ℕ) : ∀ (l : List ℕ) (b : ℕ), inc n b l = true → l.Nodup ∧ ∀ k ∈ l, b ≤ k ∧ k < n := by
  intro l
  induction l with
  | nil => intro b _; simp
  | cons a l ih =>
    intro b h
    simp only [inc, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h1 := Nat.le_of_ble_eq_true h1
    have h2 : a + 1 ≤ n := Nat.le_of_ble_eq_true h2
    obtain ⟨h4, h5⟩ := ih _ h3
    refine ⟨List.nodup_cons.2 ⟨fun h => ?_, h4⟩, fun k hk => ?_⟩
    · have := (h5 a h).1; simp only [Nat.add_eq] at this; omega
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact ⟨h1, h2⟩
      · have := h5 k hk; simp only [Nat.add_eq] at this; omega

/-- A list that carries the whole sum misses only zeros. -/
lemma full {n : ℕ} {l : List ℕ} (h : inc n 0 l = true) (f : ℕ → ℕ) (hs : (l.map f).sum = ∑ k ∈ Finset.range n, f k) (g : ℕ → ℕ) :
    (l.map fun k => f k * g k).sum = ∑ k ∈ Finset.range n, f k * g k := by
  obtain ⟨h1, h2⟩ := inc_ok n l 0 h
  have sub : l.toFinset ⊆ Finset.range n := fun k hk => Finset.mem_range.2 (h2 k (List.mem_toFinset.1 hk)).2
  have e : ∀ F : ℕ → ℕ, (l.map F).sum = ∑ k ∈ l.toFinset, F k := fun F => (List.sum_toFinset F h1).symm
  rw [e] at hs ⊢
  refine Finset.sum_subset sub fun k hk hk2 => ?_
  have h3 := Finset.sum_sdiff (f := f) sub
  have h4 : ∑ k ∈ Finset.range n \ l.toFinset, f k = 0 := by omega
  rw [Finset.sum_eq_zero_iff.1 h4 k (Finset.mem_sdiff.2 ⟨hk, hk2⟩), zero_mul]

lemma vc_sum (n : ℕ) : ∀ f : ℕ → ℕ, vc n f = ∑ k ∈ Finset.range n, f k * 2 ^ (64 * k) := by
  induction n with
  | zero => intro f; simp [vc]
  | succ n ih =>
    intro f; rw [Finset.sum_range_succ', vc, ih, Finset.mul_sum]
    rw [Nat.mul_zero, pow_zero, Nat.mul_one, Nat.add_comm (f 0)]
    have e : ∀ k ∈ Finset.range n, 2 ^ 64 * (f (k + 1) * 2 ^ (64 * k)) = f (k + 1) * 2 ^ (64 * (k + 1)) := fun k _ => by
      rw [show 64 * (k + 1) = 64 + 64 * k by ring, pow_add]; ring
    rw [Finset.sum_congr rfl e]

lemma sum_vc (n : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℕ) : ∑ k ∈ s, vc n (f k) = vc n fun j => ∑ k ∈ s, f k j := by
  simp only [vc_sum, Finset.sum_mul]; rw [Finset.sum_comm]

/-- Charges. For i < j the word of group i is the larger one. -/
noncomputable def chU (tU : CT) (i j : ℕ) : ℕ := if i < j then fe (look tU i) j else 0
noncomputable def chV (tV : CT) (i j : ℕ) : ℕ := if i < j then fe (look tV j) i else 0

/-- The sums of the columns are the digits of C. -/
def Cols (n : ℕ) (t : CT) (C : ℕ) : Prop := tot (fun k => cue n (look t k)) n = C

lemma cols_dig {n : ℕ} {t : CT} {C : ℕ} (hn : n ≤ 4096) (h : Cols n t C) {i : ℕ} (hi : i < n) : Nat.mod (Nat.div C (Nat.pow 2 (Nat.mul 64 i))) 18446744073709551616 = ∑ k ∈ Finset.range n, fe (look t k) i := by
  have b : ∀ i, ∑ k ∈ Finset.range n, fe (look t k) i ≤ n * 4096 := fun i => by
    calc _ ≤ ∑ k ∈ Finset.range n, 4096 := Finset.sum_le_sum fun k _ => (fe_lt _ _).le
      _ = _ := by simp
  have e : C = vc n fun i => ∑ k ∈ Finset.range n, fe (look t k) i := by
    rw [← h, tot_eq]; simp only [cue_eq]; exact sum_vc n _ _
  show dig C i = _
  rw [e]; exact dig_vc (fun j _ => by have := b j; omega) hi

/-- The list l holds all k with a charge in place i. -/
noncomputable def okL (n : ℕ) (t : CT) (C i : ℕ) (l : List ℕ) : Bool :=
  inc n 0 l && Nat.beq (ls (fun k => re (look t k) (Nat.pow 2 (Nat.mul 64 i))) l) (Nat.mod (Nat.div C (Nat.pow 2 (Nat.mul 64 i))) 18446744073709551616)

lemma okL_ok {n : ℕ} {t : CT} {C i : ℕ} {l : List ℕ} (hn : n ≤ 4096) (hC : Cols n t C) (hi : i < n) (h : okL n t C i l = true) (g : ℕ → ℕ) :
    ls (fun k => Nat.mul (re (look t k) (Nat.pow 2 (Nat.mul 64 i))) (g k)) l = ∑ k ∈ Finset.range n, fe (look t k) i * g k := by
  simp only [okL, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h2 := Nat.eq_of_beq_eq_true h2
  rw [cols_dig hn hC hi, ls_eq] at h2
  simp only [re_eq] at h2 ⊢
  rw [ls_eq]; exact full h1 (fun k => fe (look t k) i) h2 g

/-- The products of the charges of one kind. -/
noncomputable def chP (n : ℕ) (t : CT) (i : ℕ) (l : List ℕ) : ℕ := ls (fun k => Nat.mul (re (look t k) (Nat.pow 2 (Nat.mul 64 i))) (cue n (look t k))) l

lemma chP_eq {n : ℕ} {t : CT} {C i : ℕ} {l : List ℕ} (hn : n ≤ 4096) (hC : Cols n t C) (hi : i < n) (h : okL n t C i l = true) :
    chP n t i l = vc n fun j => ∑ k ∈ Finset.range n, fe (look t k) i * fe (look t k) j := by
  unfold chP; rw [okL_ok hn hC hi h]
  simp only [cue_eq, vc_mul]; exact sum_vc n _ _

lemma chP_le (n : ℕ) (t : CT) (i j : ℕ) : ∑ k ∈ Finset.range n, fe (look t k) i * fe (look t k) j ≤ n * 16777216 := by
  calc _ ≤ ∑ k ∈ Finset.range n, 16777216 := Finset.sum_le_sum fun k _ => le_trans (Nat.mul_le_mul (fe_lt _ _).le (fe_lt _ _).le) (by norm_num)
    _ = _ := by simp

/-- The charges of the second kind in place i, for all groups. -/
noncomputable def chW (t : CT) (i : ℕ) (l : List ℕ) : ℕ := ls (fun k => Nat.mul (re (look t k) (Nat.pow 2 (Nat.mul 64 i))) (Nat.pow 2 (Nat.mul 64 k))) l

lemma chW_eq {n : ℕ} {t : CT} {C i : ℕ} {l : List ℕ} (hn : n ≤ 4096) (hC : Cols n t C) (hi : i < n) (h : okL n t C i l = true) :
    chW t i l = vc n fun j => fe (look t j) i := by
  unfold chW; rw [okL_ok hn hC hi h, vc_sum]; rfl

/-- The row of group i of a class with charges. -/
noncomputable def rowC (c g ts n oK mK : ℕ) (cs : List ℕ) (tP tY tU tV : CT) (cU cV : ℕ) (yF yT : List (ℕ × ℕ)) (v : List Bool) (i al : ℕ) (lU lV : List ℕ) : Bool :=
  okL n tU cU i lU && (okL n tV cV i lV &&
  (fun Y X0 M A B =>
    (fun r => (r false false yF && r false true yT) && (r true false yF && r true true yT) && Nat.ble (dig Y i) (Nat.add (dig X0 i) (Nat.add (Nat.mul 1099511627776 (Nat.add (Nat.mul 2 v.length) (R v v 0 c))) ts)))
      (fun (p q : Bool) (ys : List (ℕ × ℕ)) => tst (ones n)
        (Nat.add (Nat.add (Nat.add (Nat.mul 1099511627776 (runN (ones n) (v ++ [p]) ys (ones n) (Nat.mul c (ones n)) (ones n) 0)) X0) (Nat.mul 268435456 (Nat.add A B))) M)
        (Nat.add (Nat.add Y (cond p (Nat.mul 1431655766 A) 0)) (cond q 0 (Nat.mul 1431655766 B)))))
  (Nat.add (Nat.add (Nat.add (Nat.mul g (ones n)) (ex (rowP oK mK al tP) cs)) (Nat.add (Nat.mul (Nat.mul (Nat.add i 1) 70368744177664) (ones n)) (tY.dotT 0 n i 0 n (Nat.add i 1))))
    (Nat.mul 32768 (Nat.add (chP n tU i lU) (chP n tV i lV))))
  (Nat.add (Nat.mul 2305843009213693952 (ones n)) (Nat.mul 8388608 (Nat.add (tY.sumT 0 n (Nat.add i 1)) (Nat.mul (tY.sumT i 1 (Nat.add i 1)) (ones n)))))
  (Nat.mul 4611686018427387904 (ones (Nat.add i 1)))
  (cue n (look tU i)) (chW tV i lV))

end OMA.RendezvousGrid
