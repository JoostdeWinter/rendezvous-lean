import W11

namespace OMA.RendezvousGrid

/-! ### The check of one row inside a class -/

lemma vc_append (c n : ℕ) : ∀ f : ℕ → ℕ, vc (c + n) f = vc c f + 2 ^ (64 * c) * vc n fun i => f (c + i) := by
  induction c with
  | zero => intro f; simp [vc]
  | succ c ih =>
    intro f
    rw [show c + 1 + n = (c + n) + 1 by ring]; simp only [vc]
    rw [ih, show 64 * (c + 1) = 64 + 64 * c by ring, pow_add]
    have : vc n (fun i => f (c + i + 1)) = vc n fun i => f (c + 1 + i) := vc_congr fun i _ => by rw [show c + i + 1 = c + 1 + i by ring]
    rw [this]; ring

lemma vc_zero (n : ℕ) : vc n (fun _ => 0) = 0 := by have := vc_mul n 0 (fun _ => 0); simpa using this.symm

lemma ones_pad {m n : ℕ} (h : m ≤ n) : ones m = vc n fun j => if j < m then 1 else 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [vc_append, ones_eq, vc_congr (n := d) (g := fun _ => 0) fun i _ => by simp, vc_zero, mul_zero, add_zero]
  exact vc_congr fun i hi => by simp [hi]

/-- The number of the block that holds place j, for blocks with the given lengths. -/
def blk : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, j => if j < c then 0 else blk cs (j - c) + 1

lemma blk_lt : ∀ (cs : List ℕ) (j : ℕ), j < cs.sum → blk cs j < cs.length := by
  intro cs
  induction cs with
  | nil => intro j h; simp at h
  | cons c cs ih =>
    intro j h
    simp only [List.sum_cons] at h
    simp only [blk, List.length_cons]
    split_ifs with h1
    · omega
    · have := ih (j - c) (by omega); omega

lemma blk_mono : ∀ (cs : List ℕ) {i j : ℕ}, i ≤ j → j < cs.sum → blk cs i ≤ blk cs j := by
  intro cs
  induction cs with
  | nil => intro i j _ h; simp at h
  | cons c cs ih =>
    intro i j h h1
    simp only [List.sum_cons] at h1
    simp only [blk]
    split_ifs with h2 h3
    · omega
    · omega
    · omega
    · have := ih (i := i - c) (j := j - c) (by omega) (by omega); omega

/-- Repeats digit b as often as block b is long. -/
def ex : ℕ → List ℕ → ℕ
  | _, [] => 0
  | R, c :: cs => Nat.add (Nat.mul (Nat.mod R 18446744073709551616) (ones c)) (Nat.mul (Nat.pow 2 (Nat.mul 64 c)) (ex (Nat.div R 18446744073709551616) cs))

lemma ex_eq : ∀ (cs : List ℕ) (ρ : ℕ → ℕ), (∀ b < cs.length, ρ b < 2 ^ 64) → ex (vc cs.length ρ) cs = vc cs.sum fun j => ρ (blk cs j) := by
  intro cs
  induction cs with
  | nil => intro ρ _; simp [ex, vc]
  | cons c cs ih =>
    intro ρ h
    have h0 := h 0 (by simp)
    have e1 : Nat.mod (vc (c :: cs).length ρ) 18446744073709551616 = ρ 0 := by
      show (ρ 0 + 2 ^ 64 * _) % 18446744073709551616 = _
      rw [show (18446744073709551616 : ℕ) = 2 ^ 64 by norm_num, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have e2 : Nat.div (vc (c :: cs).length ρ) 18446744073709551616 = vc cs.length fun b => ρ (b + 1) := by
      show (ρ 0 + 2 ^ 64 * _) / 18446744073709551616 = _
      rw [show (18446744073709551616 : ℕ) = 2 ^ 64 by norm_num, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h0, zero_add]
    simp only [ex]
    rw [e1, e2, ih _ fun b hb => h (b + 1) (by simpa using hb), List.sum_cons, vc_append, ones_eq]
    show ρ 0 * vc c _ + 2 ^ (64 * c) * _ = _
    rw [vc_mul]
    congr 1
    · exact vc_congr fun i hi => by simp [blk, hi]
    · congr 1; exact vc_congr fun i _ => by simp [blk]

/-- Row a = oK + al of the main table inside its own class, with 2^61 added. -/
noncomputable def rowP (oK mK al : ℕ) (t : CT) : ℕ :=
  Nat.sub (Nat.add (Nat.mul (Nat.add 2305843009213693952 (Nat.mul (Nat.add (Nat.add oK al) 1) 70368744177664)) (ones mK)) (t.dotT oK mK al oK mK (Nat.add (Nat.add oK al) 1)))
    (Nat.mul 8388608 (Nat.add (t.sumT oK mK (Nat.add (Nat.add oK al) 1)) (Nat.mul (t.sumT (Nat.add oK al) 1 (Nat.add (Nat.add oK al) 1)) (ones mK))))

/-- What rowP holds. -/
def rowPd (oK al : ℕ) (t : CT) (b : ℕ) : ℕ :=
  2305843009213693952 + (oK + al + 1) * 70368744177664 + ∑ k ∈ Finset.range (oK + al + 1), fd (t.col k) (oK + al) * fd (t.col k) (oK + b) -
    8388608 * (∑ k ∈ Finset.range (oK + al + 1), fd (t.col k) (oK + b) + ∑ k ∈ Finset.range (oK + al + 1), fd (t.col k) (oK + al))

lemma rowP_eq {oK mK al : ℕ} {t : CT} (ht : t.ok = true) (h : al < mK) (hr : oK + al < 4096) : rowP oK mK al t = vc mK (rowPd oK al t) := by
  unfold rowP
  rw [CT.dotT_eq h t _ ht, sum_one t ht, CT.sumT_eq t _ ht]
  show (2305843009213693952 + (oK + al + 1) * 70368744177664) * ones mK + vc mK _ - 8388608 * (vc mK _ + _ * ones mK) = _
  rw [ones_eq, vc_mul, vc_mul, vc_add, vc_add, vc_mul, vc_sub]
  · exact vc_congr fun b _ => by unfold rowPd; rw [mul_one, mul_one]; rfl
  · intro b _
    have a1 := fd_sum_le t (oK + al + 1) (oK + b); have a2 := fd_sum_le t (oK + al + 1) (oK + al)
    simp only [mul_one, Nat.add_eq]; omega

lemma rowPd_val {oK al r : ℕ} {t : CT} {b : ℕ} (hb : al ≤ b) (hr : oK + al < r) (hr2 : r ≤ 4096) :
    ((rowPd oK al t b : ℕ) : ℤ) = 2305843009213693952 + ∑ k ∈ Finset.range r, ent t (oK + al) k * ent t (oK + b) k ∧ rowPd oK al t b < 2 ^ 62 := by
  have a1 := fd_sum_le t (oK + al + 1) (oK + b); have a2 := fd_sum_le t (oK + al + 1) (oK + al); have a3 := fd_dot_le t (oK + al + 1) (oK + al) (oK + b)
  constructor
  · rw [ent_mul t (by omega) hr]; unfold rowPd
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  · unfold rowPd; omega

/-- The row of group i of a class, which lies in main group oK + al. The first part compares it with the later groups and the second with itself. -/
noncomputable def rowI (c g ts n oK mK : ℕ) (cs : List ℕ) (tP tY : CT) (ys : List (ℕ × ℕ)) (v : List Bool) (i al : ℕ) : Bool :=
  (fun Y X0 => tst (ones n)
      (Nat.add (Nat.add (Nat.mul 1099511627776 (runN (ones n) v ys (ones n) (Nat.mul c (ones n)) (ones n) 0)) X0) (Nat.mul 4611686018427387904 (ones (Nat.add i 1)))) Y &&
    Nat.ble (dig Y i) (Nat.add (dig X0 i) (Nat.add (Nat.mul 1099511627776 (Nat.add (Nat.mul 2 v.length) (R v v 0 c))) ts)))
  (Nat.add (Nat.add (Nat.mul g (ones n)) (ex (rowP oK mK al tP) cs)) (Nat.add (Nat.mul (Nat.mul (Nat.add i 1) 70368744177664) (ones n)) (tY.dotT 0 n i 0 n (Nat.add i 1))))
  (Nat.add (Nat.mul 2305843009213693952 (ones n)) (Nat.mul 8388608 (Nat.add (tY.sumT 0 n (Nat.add i 1)) (Nat.mul (tY.sumT i 1 (Nat.add i 1)) (ones n)))))

lemma dig_vc {n : ℕ} : ∀ {f : ℕ → ℕ} {i : ℕ}, (∀ i < n, f i < 2 ^ 64) → i < n → dig (vc n f) i = f i := by
  induction n with
  | zero => intro f i _ h; omega
  | succ n ih =>
    intro f i h hi
    have h0 := h 0 (by omega)
    obtain _ | i := i
    · simp only [vc, dig, mul_zero, pow_zero, Nat.div_one]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · have := dig_shift (vc (n + 1) f) 1 i
      rw [mul_one] at this
      rw [Nat.add_comm i 1, ← this]; simp only [vc]
      rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h0, zero_add]
      rw [show f (1 + i) = f (i + 1) by rw [Nat.add_comm]]
      exact ih (f := fun i => f (i + 1)) (fun j hj => h (j + 1) (by omega)) (by omega)

theorem rowI_ok {c g ts n oK mK r : ℕ} {cs : List ℕ} {tP tY : CT} {ys : List (ℕ × ℕ)} {v : List Bool} {i : ℕ} {U : ℕ → List Bool}
    (hn : cs.sum = n) (hm : cs.length = mK) (hi : i < n) (hn2 : n ≤ 4096) (hor : oK + mK ≤ r) (hr : r ≤ 4096)
    (hP : tP.ok = true) (hY : tY.ok = true) (hU : Lets n ys U) (hT : ys.length ≤ 40) (hc : c ≤ 2) (hg : g ≤ 2 ^ 47)
    (h : rowI c g ts n oK mK cs tP tY ys v i (blk cs i) = true) :
    (∀ j, i < j → j < n → (g : ℤ) + ∑ k ∈ Finset.range r, ent tP (oK + blk cs i) k * ent tP (oK + blk cs j) k + ∑ k ∈ Finset.range n, ent tY i k * ent tY j k ≤
      1099511627776 * runW ys.length v (U j) 1 c 1 0) ∧
    (g : ℤ) + ∑ k ∈ Finset.range r, ent tP (oK + blk cs i) k * ent tP (oK + blk cs i) k + ∑ k ∈ Finset.range n, ent tY i k * ent tY i k ≤
      1099511627776 * (2 * v.length + R v v 0 c : ℕ) + ts := by
  set al := blk cs i with hal
  have hal2 : al < mK := by rw [← hm]; exact blk_lt cs i (by omega)
  have hge : ∀ j, i ≤ j → j < n → al ≤ blk cs j := fun j h1 h2 => blk_mono cs h1 (by omega)
  have hlt : ∀ j < n, blk cs j < mK := fun j h2 => by rw [← hm]; exact blk_lt cs j (by omega)
  have b0 : ∀ b, rowPd oK al tP b < 2 ^ 62 := fun b => by
    have a3 := fd_dot_le tP (oK + al + 1) (oK + al) (oK + b)
    unfold rowPd; omega
  set A : ℕ → ℕ := fun j => ∑ k ∈ Finset.range (i + 1), fd (tY.col k) i * fd (tY.col k) j with hA
  set S : ℕ → ℕ := fun j => ∑ k ∈ Finset.range (i + 1), fd (tY.col k) j with hS
  have a1 : ∀ j, S j ≤ (i + 1) * 16777216 := fun j => fd_sum_le tY _ _
  have a3 : ∀ j, A j ≤ (i + 1) * 281474976710656 := fun j => fd_dot_le tY _ _ _
  set Yf : ℕ → ℕ := fun j => g + rowPd oK al tP (blk cs j) + ((i + 1) * 70368744177664 + A j) with hYf
  set Xf : ℕ → ℕ := fun j => 2305843009213693952 + 8388608 * (S j + S i) with hXf
  have eY : (Nat.add (Nat.add (Nat.mul g (ones n)) (ex (rowP oK mK al tP) cs)) (Nat.add (Nat.mul (Nat.mul (Nat.add i 1) 70368744177664) (ones n)) (tY.dotT 0 n i 0 n (Nat.add i 1)))) = vc n Yf := by
    rw [rowP_eq hP hal2 (by omega), CT.dotT_eq hi tY _ hY]
    have e : ex (vc mK (rowPd oK al tP)) cs = vc n fun j => rowPd oK al tP (blk cs j) := by
      rw [← hm, ← hn]; exact ex_eq cs _ fun b _ => lt_trans (b0 b) (by norm_num)
    rw [e]
    show g * ones n + vc n _ + ((i + 1) * 70368744177664 * ones n + vc n _) = _
    rw [ones_eq, vc_mul, vc_mul, vc_add, vc_add, vc_add]
    exact vc_congr fun j _ => by rw [hYf, hA]; simp
  have eX : (Nat.add (Nat.mul 2305843009213693952 (ones n)) (Nat.mul 8388608 (Nat.add (tY.sumT 0 n (Nat.add i 1)) (Nat.mul (tY.sumT i 1 (Nat.add i 1)) (ones n))))) = vc n Xf := by
    rw [sum_one tY hY, CT.sumT_eq tY _ hY]
    show 2305843009213693952 * ones n + 8388608 * (vc n _ + _ * ones n) = _
    rw [ones_eq, vc_mul, vc_mul, vc_add, vc_mul, vc_add]
    exact vc_congr fun j _ => by rw [hXf, hS]; simp
  unfold rowI at h
  rw [eY, eX] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have yb : ∀ j, Yf j < 2 ^ 63 := fun j => by have := b0 (blk cs j); have := a3 j; simp only [hYf]; omega
  have xb : ∀ j, Xf j < 2 ^ 63 := fun j => by have := a1 j; have := a1 i; simp only [hXf]; omega
  have s1 : ((S i : ℕ) : ℤ) = (∑ k ∈ Finset.range (i + 1), fd (tY.col k) i : ℕ) := rfl
  constructor
  · intro j hij hj
    rw [run_eq v c hU hT hc, ones_pad (show Nat.add i 1 ≤ n from hi)] at h1
    have e3 : Nat.add (Nat.add (Nat.mul 1099511627776 (vc n fun j => runW ys.length v (U j) 1 c 1 0)) (vc n Xf)) (Nat.mul 4611686018427387904 (vc n fun j => if j < Nat.add i 1 then 1 else 0)) =
        vc n fun j => 1099511627776 * runW ys.length v (U j) 1 c 1 0 + Xf j + 4611686018427387904 * if j < i + 1 then 1 else 0 := by
      show 1099511627776 * vc n _ + vc n _ + 4611686018427387904 * vc n _ = _
      rw [vc_mul, vc_mul, vc_add, vc_add]
    rw [e3] at h1
    have h3 := tst_le (fun j _ => ?_) (fun j _ => yb j) h1 j hj
    · rw [if_neg (by omega)] at h3
      obtain ⟨p1, _⟩ := rowPd_val (t := tP) (hge j hij.le hj) (show oK + al < r by omega) hr
      rw [ent_mul tY hij.le hi]
      have h4 : ((Yf j : ℕ) : ℤ) ≤ 1099511627776 * runW ys.length v (U j) 1 c 1 0 + Xf j := by exact_mod_cast h3
      simp only [hYf, hXf] at h4
      push_cast at h4
      rw [p1] at h4
      have e4 : ((A j : ℕ) : ℤ) = (∑ k ∈ Finset.range (i + 1), fd (tY.col k) i * fd (tY.col k) j : ℕ) := rfl
      have e5 : ((S j : ℕ) : ℤ) = (∑ k ∈ Finset.range (i + 1), fd (tY.col k) j : ℕ) := rfl
      rw [← e4, ← e5, ← s1]; linarith
    · have q1 := runW_bd ys.length v (U j) 1 c 1 0 le_rfl
      have := a1 j; have := a1 i; simp only [hXf]; split_ifs <;> omega
  · have h3 := Nat.le_of_ble_eq_true h2
    rw [dig_vc (fun j _ => lt_trans (yb j) (by norm_num)) hi, dig_vc (fun j _ => lt_trans (xb j) (by norm_num)) hi] at h3
    obtain ⟨p1, _⟩ := rowPd_val (t := tP) (hge i le_rfl hi) (show oK + al < r by omega) hr
    rw [ent_mul tY le_rfl hi]
    have h4 : ((Yf i : ℕ) : ℤ) ≤ Xf i + (1099511627776 * (2 * v.length + R v v 0 c : ℕ) + ts) := by exact_mod_cast h3
    simp only [hYf, hXf] at h4
    push_cast at h4
    rw [← hal, p1] at h4
    have e4 : ((A i : ℕ) : ℤ) = (∑ k ∈ Finset.range (i + 1), fd (tY.col k) i * fd (tY.col k) i : ℕ) := rfl
    rw [← e4, ← s1]; push_cast; linarith

end OMA.RendezvousGrid
