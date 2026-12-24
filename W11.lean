import W10

namespace OMA.RendezvousGrid

/-- Every digit of X is at least the digit of Y. O holds the ones. -/
def tst (O X Y : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add X (Nat.mul 9223372036854775808 O)) Y) (Nat.mul 9223372036854775808 O)) (Nat.mul 9223372036854775808 O)

lemma tst_le {n : ℕ} {x y : ℕ → ℕ} (hx : ∀ i < n, x i < 2 ^ 63) (hy : ∀ i < n, y i < 2 ^ 63) (h : tst (ones n) (vc n x) (vc n y) = true) :
    ∀ i < n, y i ≤ x i := by
  refine vc_le_of_test hx hy ?_
  have := Nat.eq_of_beq_eq_true h
  rw [ones_eq] at this
  rw [show (2 : ℕ) ^ 63 = 9223372036854775808 by norm_num]
  exact this

/-- Cost of one row, all lanes at the start: parallel distance 1, opposite distance c, not yet separated. -/
lemma run_eq {n : ℕ} {ys : List (ℕ × ℕ)} {U : ℕ → List Bool} (v : List Bool) (c : ℕ) (h : Lets n ys U) (hT : ys.length ≤ 40) (hc : c ≤ 2) :
    runN (ones n) v ys (ones n) (Nat.mul c (ones n)) (ones n) 0 = vc n fun j => runW ys.length v (U j) 1 c 1 0 := by
  have z : vc n (fun _ => 0) = 0 := by have := vc_mul n 0 (fun _ => 0); simpa using this.symm
  have e : Nat.mul c (ones n) = vc n fun _ => c := by show c * ones n = _; rw [ones_eq, vc_mul]; simp
  rw [e, ones_eq]
  have := runN_eq n ys U v (fun _ => 1) (fun _ => c) (fun _ => 1) (fun _ => 0) h (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => le_rfl)
  rw [z] at this; exact this

/-- The row of group i of the main table against the groups from o on. -/
noncomputable def rowX (c g o L o' len : ℕ) (t : CT) (ys : List (ℕ × ℕ)) (v : List Bool) (i0 : ℕ) : Bool :=
  tst (ones L)
    (Nat.add (Nat.mul 1099511627776 (runN (ones L) v ys (ones L) (Nat.mul c (ones L)) (ones L) 0))
      (Nat.mul 8388608 (Nat.add (t.sumT o L (Nat.add (Nat.add o' i0) 1)) (Nat.mul (t.sumT (Nat.add o' i0) 1 (Nat.add (Nat.add o' i0) 1)) (ones L)))))
    (Nat.add (Nat.mul (Nat.add g (Nat.mul (Nat.add (Nat.add o' i0) 1) 70368744177664)) (ones L)) (t.dotT o' len i0 o L (Nat.add (Nat.add o' i0) 1)))

lemma sum_one (t : CT) (h : t.ok = true) (i n : ℕ) : t.sumT i 1 n = ∑ k ∈ Finset.range n, fd (t.col k) i := by
  rw [CT.sumT_eq t n h]; simp [vc]

theorem rowX_ok {c g o L o' len i0 r : ℕ} {t : CT} {ys : List (ℕ × ℕ)} {v : List Bool} {U : ℕ → List Bool} (hi : i0 < len) (hir : o' + i0 < r) (hr : r ≤ 4096)
    (ho : o' + i0 ≤ o) (ht : t.ok = true) (hU : Lets L ys U) (hT : ys.length ≤ 40) (hc : c ≤ 2) (hg : g ≤ 2 ^ 60)
    (h : rowX c g o L o' len t ys v i0 = true) :
    ∀ j < L, (g : ℤ) + ∑ k ∈ Finset.range r, ent t (o' + i0) k * ent t (o + j) k ≤ 1099511627776 * runW ys.length v (U j) 1 c 1 0 := by
  intro j hj
  unfold rowX at h
  rw [run_eq v c hU hT hc, CT.dotT_eq hi t _ ht, sum_one t ht, CT.sumT_eq t _ ht] at h
  set s : ℕ := ∑ k ∈ Finset.range (Nat.add (Nat.add o' i0) 1), fd (t.col k) (Nat.add o' i0) with hs
  have hsb : s ≤ (o' + i0 + 1) * 16777216 := fd_sum_le t _ _
  have eX : (Nat.add (Nat.mul 1099511627776 (vc L fun j => runW ys.length v (U j) 1 c 1 0))
      (Nat.mul 8388608 (Nat.add (vc L fun j => ∑ k ∈ Finset.range (Nat.add (Nat.add o' i0) 1), fd (t.col k) (o + j)) (Nat.mul s (ones L))))) =
      vc L fun j => 1099511627776 * runW ys.length v (U j) 1 c 1 0 + 8388608 * (∑ k ∈ Finset.range (o' + i0 + 1), fd (t.col k) (o + j) + s) := by
    show 1099511627776 * vc L _ + 8388608 * (vc L _ + s * ones L) = _
    rw [ones_eq, vc_mul, vc_mul, vc_add, vc_mul, vc_add]
    exact vc_congr fun j _ => by rw [mul_one]; rfl
  have eY : (Nat.add (Nat.mul (Nat.add g (Nat.mul (Nat.add (Nat.add o' i0) 1) 70368744177664)) (ones L))
      (vc L fun j => ∑ k ∈ Finset.range (Nat.add (Nat.add o' i0) 1), fd (t.col k) (o' + i0) * fd (t.col k) (o + j))) =
      vc L fun j => g + (o' + i0 + 1) * 70368744177664 + ∑ k ∈ Finset.range (o' + i0 + 1), fd (t.col k) (o' + i0) * fd (t.col k) (o + j) := by
    show (g + (o' + i0 + 1) * 70368744177664) * ones L + vc L _ = _
    rw [ones_eq, vc_mul, vc_add]
    exact vc_congr fun j _ => by rw [mul_one]; rfl
  rw [eX, eY] at h
  have hn : o' + i0 + 1 ≤ 4096 := by omega
  have h2 := tst_le (fun j _ => ?_) (fun j _ => ?_) h j hj
  · rw [ent_mul t (by omega) hir]
    have : (g : ℤ) + (o' + i0 + 1) * 70368744177664 + (∑ k ∈ Finset.range (o' + i0 + 1), fd (t.col k) (o' + i0) * fd (t.col k) (o + j) : ℕ) ≤
      1099511627776 * runW ys.length v (U j) 1 c 1 0 + 8388608 * ((∑ k ∈ Finset.range (o' + i0 + 1), fd (t.col k) (o + j) : ℕ) + (s : ℤ)) := by exact_mod_cast h2
    have e : (s : ℤ) = (∑ k ∈ Finset.range (o' + i0 + 1), fd (t.col k) (o' + i0) : ℕ) := rfl
    rw [← e]; push_cast at this ⊢; linarith
  · have a1 := runW_bd ys.length v (U j) 1 c 1 0 le_rfl
    have a2 := fd_sum_le t (o' + i0 + 1) (o + j)
    omega
  · have a2 := fd_dot_le t (o' + i0 + 1) (o' + i0) (o + j)
    omega

end OMA.RendezvousGrid
