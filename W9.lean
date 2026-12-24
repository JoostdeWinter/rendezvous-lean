import W8

namespace OMA.RendezvousGrid

/-! ### The factors as columns of digits -/

/-- A digit of 24 bits. -/
def fd (c j : ℕ) : ℕ := dig c j % 16777216

lemma fd_lt (c j : ℕ) : fd c j < 16777216 := Nat.mod_lt _ (by norm_num)

/-- L digits of the column c, from digit o on. -/
def cut (o L c : ℕ) : ℕ := Nat.land (Nat.div c (Nat.pow 2 (Nat.mul 64 o))) (Nat.mul 16777215 (ones L))

lemma land_vc (n : ℕ) : ∀ (x : ℕ) {g : ℕ → ℕ}, (∀ i < n, g i < 2 ^ 64) → x &&& vc n g = vc n fun i => dig x i &&& g i := by
  induction n with
  | zero => intro x g _; simp [vc]
  | succ n ih =>
    intro x g hg
    have e : x = x % 2 ^ 64 + 2 ^ 64 * (x / 2 ^ 64) := (Nat.mod_add_div x _).symm
    simp only [vc]
    conv_lhs => rw [e]
    rw [land_step (Nat.mod_lt _ (by norm_num)) (hg 0 (by omega)), ih (x / 2 ^ 64) fun i hi => hg (i + 1) (by omega)]
    congr 1
    · simp [dig]
    · congr 1
      refine vc_congr fun i _ => ?_
      have := dig_shift x 1 i
      rw [mul_one] at this; rw [this, Nat.add_comm]

lemma cut_eq (o L c : ℕ) : cut o L c = vc L fun j => fd c (o + j) := by
  show (c / 2 ^ (64 * o)) &&& (16777215 * ones L) = _
  rw [ones_eq, vc_mul, land_vc L _ (fun _ _ => by norm_num)]
  refine vc_congr fun j _ => ?_
  rw [dig_shift]
  exact Nat.and_two_pow_sub_one_eq_mod _ 24

/-- Digit o + i of a column, read from its part of len digits. -/
def rd (o len c i : ℕ) : ℕ := Nat.mod (Nat.div (Nat.mod (Nat.div c (Nat.pow 2 (Nat.mul 64 o))) (Nat.pow 2 (Nat.mul 64 len))) (Nat.pow 2 (Nat.mul 64 i))) 16777216

lemma mod_div_mod (a s l q : ℕ) (h : s + q ≤ l) : a % 2 ^ l / 2 ^ s % 2 ^ q = a / 2 ^ s % 2 ^ q := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < q
  · have : i + s < l := by omega
    simp [hi, this]
  · simp [hi]

lemma rd_eq {o len c i : ℕ} (h : i < len) : rd o len c i = fd c (o + i) := by
  have e : (16777216 : ℕ) = 2 ^ 24 := by norm_num
  have h1 : rd o len c i = c / 2 ^ (64 * o) % 2 ^ (64 * len) / 2 ^ (64 * i) % 2 ^ 24 := by rw [← e]; rfl
  have h2 : fd c (o + i) = c / 2 ^ (64 * (o + i)) % 2 ^ 64 % 2 ^ 24 := by rw [← e]; rfl
  rw [h1, h2, mod_div_mod _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add, ← mul_add,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num))]

/-- A binary tree of columns. The number at a node counts the columns on its left. -/
inductive CT | lf (c : ℕ) | nd (s : ℕ) (l r : CT)

namespace CT

def col : CT → ℕ → ℕ
  | lf c, k => if k = 0 then c else 0
  | nd s l r, k => if k < s then l.col k else r.col (k - s)

def sz : CT → ℕ
  | lf _ => 1
  | nd _ l r => Nat.add l.sz r.sz

def ok : CT → Bool
  | lf _ => true
  | nd s l r => Nat.beq s l.sz && l.ok && r.ok

/-- A sum of the values F c over the first n columns, written with the recursor so that the kernel needs few steps. -/
noncomputable def fsum (F : ℕ → ℕ) (t : CT) : ℕ → ℕ :=
  CT.rec (motive := fun _ => ℕ → ℕ) (fun c n => cond (Nat.beq n 0) 0 (F c))
    (fun s _ _ il ir n => cond (Nat.ble n s) (il n) (Nat.add (il s) (ir (Nat.sub n s)))) t

lemma fsum_zero (F : ℕ → ℕ) : ∀ t : CT, fsum F t 0 = 0 := by
  intro t
  induction t with
  | lf c => rfl
  | nd s l r hl _ => exact hl

/-- The sum over the first n columns of digit o' + i times the part from o on. -/
noncomputable def dotT (o' len i o L : ℕ) (t : CT) (n : ℕ) : ℕ := fsum (fun c => Nat.mul (rd o' len c i) (cut o L c)) t n

/-- The sum of the parts from o on of the first n columns. -/
noncomputable def sumT (o L : ℕ) (t : CT) (n : ℕ) : ℕ := fsum (fun c => cut o L c) t n

lemma fd_zero (j : ℕ) : fd 0 j = 0 := by simp [fd, dig]

lemma sum_split (g : ℕ → ℕ) {n s : ℕ} (h : s ≤ n) : ∑ k ∈ Finset.range n, g k = ∑ k ∈ Finset.range s, g k + ∑ k ∈ Finset.range (n - s), g (s + k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add, Nat.add_sub_cancel_left]

lemma gen (f : ℕ → ℕ → ℕ) (hf : ∀ j, f 0 j = 0) (F : ℕ → ℕ) (L : ℕ) (hF : ∀ c, F c = vc L (f c)) (T : CT → ℕ → ℕ)
    (h0 : ∀ t, T t 0 = 0) (h1 : ∀ c n, T (lf c) (n + 1) = F c)
    (h2 : ∀ s l r n, T (nd s l r) (n + 1) = match Nat.ble (n + 1) s with
      | true => T l (n + 1)
      | false => Nat.add (T l s) (T r (Nat.sub (n + 1) s))) :
    ∀ (t : CT) (n : ℕ), t.ok = true → T t n = vc L fun j => ∑ k ∈ Finset.range n, f (t.col k) j := by
  have z : vc L (fun _ => 0) = 0 := by have := vc_mul L 0 (fun _ => 0); simpa using this.symm
  intro t
  induction t with
  | lf c =>
    intro n _
    obtain _ | n := n
    · rw [h0]; simp [z]
    · rw [h1, hF]
      refine vc_congr fun j _ => ?_
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by simp [col, hf]]; simp [col]
  | nd s l r hl hr =>
    intro n hok
    obtain _ | n := n
    · rw [h0]; simp [z]
    simp only [ok, Bool.and_eq_true] at hok
    obtain ⟨⟨hs, h3⟩, h4⟩ := hok
    rw [h2]
    rcases hb : Nat.ble (n + 1) s with _ | _
    · have hlt : ¬ n + 1 ≤ s := fun h => by rw [Nat.ble_eq_true_of_le h] at hb; exact absurd hb (by simp)
      simp only
      rw [hl s h3, hr _ h4]
      show vc L _ + vc L _ = _
      rw [vc_add]
      refine vc_congr fun j _ => ?_
      rw [sum_split (fun k => f ((nd s l r).col k) j) (show s ≤ n + 1 by omega)]
      congr 1
      · exact Finset.sum_congr rfl fun k hk => by simp only [col]; rw [if_pos (Finset.mem_range.1 hk)]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [col]; rw [if_neg (by omega), Nat.add_sub_cancel_left]
    · have hle := Nat.le_of_ble_eq_true hb
      simp only
      rw [hl _ h3]
      refine vc_congr fun j _ => Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      simp only [col]; rw [if_pos (by omega)]

lemma dotT_eq {o' len i o L : ℕ} (hi : i < len) (t : CT) (n : ℕ) (h : t.ok = true) :
    dotT o' len i o L t n = vc L fun j => ∑ k ∈ Finset.range n, fd (t.col k) (o' + i) * fd (t.col k) (o + j) := by
  refine gen (fun c j => fd c (o' + i) * fd c (o + j)) (fun j => by simp [fd_zero]) (fun c => Nat.mul (rd o' len c i) (cut o L c)) L (fun c => ?_)
    (dotT o' len i o L) (fsum_zero _) (fun _ _ => rfl) (fun s l r n => by cases hb : Nat.ble (n + 1) s <;> simp only [dotT, fsum, hb, cond]) t n h
  show rd o' len c i * cut o L c = _
  rw [rd_eq hi, cut_eq, vc_mul]

lemma sumT_eq {o L : ℕ} (t : CT) (n : ℕ) (h : t.ok = true) : sumT o L t n = vc L fun j => ∑ k ∈ Finset.range n, fd (t.col k) (o + j) :=
  gen (fun c j => fd c (o + j)) (fun j => fd_zero _) (cut o L) L (cut_eq o L) (sumT o L) (fsum_zero _) (fun _ _ => rfl) (fun s l r n => by cases hb : Nat.ble (n + 1) s <;> simp only [sumT, fsum, hb, cond]) t n h

end CT

/-- Entry (i, k) of a triangular factor whose columns are given by digits with offset 2^23. -/
def ent (t : CT) (i k : ℕ) : ℤ := if k ≤ i then (fd (t.col k) i : ℤ) - 8388608 else 0

/-- A product of two rows in terms of the digits. -/
lemma ent_mul (t : CT) {i j r : ℕ} (hij : i ≤ j) (hr : i < r) :
    ∑ k ∈ Finset.range r, ent t i k * ent t j k = (∑ k ∈ Finset.range (i + 1), fd (t.col k) i * fd (t.col k) j : ℕ) + (i + 1) * 70368744177664 -
      8388608 * (∑ k ∈ Finset.range (i + 1), fd (t.col k) i : ℕ) - 8388608 * (∑ k ∈ Finset.range (i + 1), fd (t.col k) j : ℕ) := by
  have h1 : ∑ k ∈ Finset.range r, ent t i k * ent t j k = ∑ k ∈ Finset.range (i + 1), ((fd (t.col k) i : ℤ) - 8388608) * ((fd (t.col k) j : ℤ) - 8388608) := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (show i + 1 ≤ r by omega))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      unfold ent; rw [if_pos (by omega), if_pos (by omega)]
    · intro k _ hk
      have : ¬ k < i + 1 := fun h => hk (Finset.mem_range.2 h)
      unfold ent; rw [if_neg (by omega), zero_mul]
  rw [h1]
  have h2 : ∀ k, ((fd (t.col k) i : ℤ) - 8388608) * ((fd (t.col k) j : ℤ) - 8388608) =
      (fd (t.col k) i * fd (t.col k) j : ℤ) + 70368744177664 - 8388608 * fd (t.col k) i - 8388608 * fd (t.col k) j := fun k => by ring
  simp_rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast; simp

end OMA.RendezvousGrid
