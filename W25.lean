import W24

namespace OMA.RendezvousGrid

/-! ### The rows of the table for one direction -/

/-- As rowI, for a table with a single factor and a single word in every group. -/
noncomputable def rowD (g ts n : ℕ) (tY sY : CT) (ys : List (ℕ × ℕ)) (v : List Bool) (i : ℕ) : Bool :=
  (fun Y X0 => tst (ones n)
      (Nat.add (Nat.add (Nat.mul 1099511627776 (runN (ones n) v ys (ones n) (Nat.mul 0 (ones n)) (ones n) 0)) X0) (Nat.mul 4611686018427387904 (ones (Nat.add i 1)))) Y &&
    Nat.ble (dig Y i) (Nat.add (dig X0 i) (Nat.add (Nat.mul 1099511627776 (Nat.add (Nat.mul 2 v.length) (R v v 0 0))) ts)))
  (Nat.add (Nat.add (Nat.mul g (ones n)) (Nat.mul 2305843009213693952 (ones n))) (Nat.add (Nat.mul (Nat.mul (Nat.add i 1) 70368744177664) (ones n)) (tY.dotT 0 n i 0 n (Nat.add i 1))))
  (Nat.add (Nat.mul 2305843009213693952 (ones n)) (Nat.mul 8388608 (Nat.add (sS sY i 0 n) (Nat.mul (sS sY i i 1) (ones n)))))

lemma blk_one : ∀ (n i : ℕ), i < n → blk (List.replicate n 1) i = i := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i h
    rw [List.replicate_succ]; simp only [blk]
    split_ifs with h1
    · omega
    · rw [ih (i - 1) (by omega)]; omega

lemma zeroT_ok (x : ℕ) : ∀ k, (zeroT x k).ok = true ∧ (zeroT x k).sz = 2 ^ k := by
  intro k
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    constructor
    · show (Nat.beq (Nat.pow 2 k) (zeroT x k).sz && (zeroT x k).ok && (zeroT x k).ok) = true
      rw [ih.1, ih.2]
      have : Nat.beq (Nat.pow 2 k) (2 ^ k) = true := Nat.beq_refl _
      rw [this]; rfl
    · show (zeroT x k).sz + (zeroT x k).sz = 2 ^ (k + 1)
      rw [ih.2]; ring

lemma zeroT_col (x : ℕ) : ∀ k j, j < 2 ^ k → (zeroT x k).col j = x := by
  intro k
  induction k with
  | zero => intro j h; obtain rfl : j = 0 := by simpa using h
            rfl
  | succ k ih =>
    intro j h
    show (if j < 2 ^ k then (zeroT x k).col j else (zeroT x k).col (j - 2 ^ k)) = x
    split_ifs with h1
    · exact ih j h1
    · exact ih _ (by rw [pow_succ] at h; omega)

lemma fd_H {n b : ℕ} (h : b < n) : fd (8388608 * ones n) b = 8388608 := by
  unfold fd
  rw [ones_eq, vc_mul, dig_vc (fun _ _ => by norm_num) h]

lemma ex_zero {n lev i : ℕ} (hn : n ≤ 4096) (hl : n ≤ 2 ^ lev) (hi : i < n) :
    ex (rowP 0 n i (zeroT (8388608 * ones n) lev)) (List.replicate n 1) = Nat.mul 2305843009213693952 (ones n) := by
  rw [rowP_eq (zeroT_ok _ _).1 hi (by omega)]
  have e : ∀ b < n, rowPd 0 i (zeroT (8388608 * ones n) lev) b = 2305843009213693952 := by
    intro b hb
    have h1 : ∀ c < n, ∑ k ∈ Finset.range (0 + i + 1), fd ((zeroT (8388608 * ones n) lev).col k) (0 + c) = (i + 1) * 8388608 := by
      intro c hc
      rw [Finset.sum_congr rfl fun k hk => by rw [zeroT_col _ _ _ (by have := Finset.mem_range.1 hk; omega), zero_add, fd_H hc]]
      simp
    have h2 : ∑ k ∈ Finset.range (0 + i + 1), fd ((zeroT (8388608 * ones n) lev).col k) (0 + i) * fd ((zeroT (8388608 * ones n) lev).col k) (0 + b) = (i + 1) * 70368744177664 := by
      rw [Finset.sum_congr rfl fun k hk => by rw [zeroT_col _ _ _ (by have := Finset.mem_range.1 hk; omega), zero_add, zero_add, fd_H hi, fd_H hb]]
      simp
    unfold rowPd
    rw [h1 b hb, h1 i hi, h2]; omega
  rw [vc_congr e]
  have := ex_eq (List.replicate n 1) (fun _ => 2305843009213693952) (fun _ _ => by norm_num)
  rw [List.length_replicate] at this
  rw [this]
  show _ = 2305843009213693952 * ones n
  rw [ones_eq, vc_mul]; simp

lemma rowD_eq {g ts n lev i : ℕ} {tY sY : CT} {ys : List (ℕ × ℕ)} {v : List Bool} (hR : Run tY sY n) (hY : tY.ok = true) (hn : n ≤ 4096) (hl : n ≤ 2 ^ lev) (hi : i < n) :
    rowD g ts n tY sY ys v i = rowI 0 g ts n 0 n (List.replicate n 1) (zeroT (8388608 * ones n) lev) tY ys v i (blk (List.replicate n 1) i) := by
  unfold rowD rowI
  rw [blk_one n i hi, ex_zero hn hl hi, sS_eq hR hY hi hn (by omega), sS_eq (o := i) (L := 1) hR hY hi hn (by omega)]

noncomputable def rowsD (g ts n : ℕ) (tY sY : CT) (ys : List (ℕ × ℕ)) : List (List Bool) → ℕ → Bool :=
  fun l => List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun v _ ih i => rowD g ts n tY sY ys v i && ih (Nat.add i 1)) l

lemma rowsD_ok {g ts n : ℕ} {tY sY : CT} {ys : List (ℕ × ℕ)} : ∀ (vs : List (List Bool)) (i : ℕ),
    rowsD g ts n tY sY ys vs i = true → ∀ j < vs.length, rowD g ts n tY sY ys (vs.getD j []) (i + j) = true := by
  intro vs
  induction vs with
  | nil => intro i _ j h; simp at h
  | cons v vs ih =>
    intro i h j hj
    have h' : (rowD g ts n tY sY ys v i && rowsD g ts n tY sY ys vs (Nat.add i 1)) = true := h
    rw [Bool.and_eq_true] at h'
    obtain _ | j := j
    · exact h'.1
    · have := ih _ h'.2 j (by simpa using hj)
      rw [show i + (j + 1) = Nat.add i 1 + j by show _ = i + 1 + j; ring]; exact this

/-- A part of the rows. -/
lemma partD {g ts n lev i0 k b : ℕ} {tY sY : CT} {ys : List (ℕ × ℕ)} {ws : List (List Bool)} (hR : Run tY sY n) (hY : tY.ok = true) (hn : n ≤ 4096) (hlev : n ≤ 2 ^ lev)
    (h : rowsD g ts n tY sY ys ((ws.drop i0).take k) i0 = true) (hb : i0 + k = b) (hl : ws.length = n) (hr : b ≤ n) :
    ∀ i, i0 ≤ i → i < b → rowI 0 g ts n 0 n (List.replicate n 1) (zeroT (8388608 * ones n) lev) tY ys (ws.getD i []) i (blk (List.replicate n 1) i) = true := by
  intro i h1 h2
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have := rowsD_ok _ _ h j (by simp; omega)
  rw [getD_part _ _ _ _ _ (by omega)] at this
  rwa [rowD_eq hR hY hn hlev (by omega)] at this

end OMA.RendezvousGrid
