import W1

namespace OMA.RendezvousGrid

/-! ### Many small numbers inside one large number -/

/-- The numbers f 0, …, f (n-1) as digits in base 2^64. -/
def vc : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + 2 ^ 64 * vc n fun i => f (i + 1)

lemma vc_congr {n : ℕ} : ∀ {f g : ℕ → ℕ}, (∀ i < n, f i = g i) → vc n f = vc n g := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro f g h; simp only [vc]; rw [h 0 (by omega), ih fun i hi => h (i + 1) (by omega)]

lemma vc_add (n : ℕ) : ∀ f g : ℕ → ℕ, vc n f + vc n g = vc n fun i => f i + g i := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro f g; simp only [vc]; rw [← ih]; ring

lemma vc_mul (n c : ℕ) : ∀ f : ℕ → ℕ, c * vc n f = vc n fun i => c * f i := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro f; simp only [vc]; rw [← ih]; ring

lemma vc_sub (n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) : vc n f - vc n g = vc n fun i => f i - g i := by
  have : vc n (fun i => f i - g i) + vc n g = vc n f := by
    rw [vc_add]; exact vc_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

lemma vc_div (n c : ℕ) (hc : 0 < c) (f : ℕ → ℕ) : vc n (fun i => c * f i) / c = vc n f := by
  rw [← vc_mul, Nat.mul_div_cancel_left _ hc]

lemma land_step {a a' r r' : ℕ} (h : a < 2 ^ 64) (h' : a' < 2 ^ 64) :
    (a + 2 ^ 64 * r) &&& (a' + 2 ^ 64 * r') = (a &&& a') + 2 ^ 64 * (r &&& r') := by
  have e1 : ∀ x y : ℕ, x < 2 ^ 64 → (x + 2 ^ 64 * y) = 2 ^ 64 * y ||| x := fun x y hx => by
    rw [Nat.add_comm, Nat.two_pow_add_eq_or_of_lt hx]
  apply Nat.eq_of_testBit_eq
  intro i
  have h3 : (a &&& a') < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_left h
  rw [e1 _ _ h, e1 _ _ h', e1 _ _ h3]
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_mul]
  by_cases hi : 64 ≤ i
  · have t : ∀ x < 2 ^ 64, x.testBit i = false := fun x hx =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))
    simp [hi, t a h, t a' h']
  · simp [hi]

lemma vc_and (n : ℕ) : ∀ {f g : ℕ → ℕ}, (∀ i < n, f i < 2 ^ 64) → (∀ i < n, g i < 2 ^ 64) →
    vc n f &&& vc n g = vc n fun i => f i &&& g i := by
  induction n with
  | zero => intros; simp [vc]
  | succ n ih =>
    intro f g hf hg
    simp only [vc]
    rw [land_step (hf 0 (by omega)) (hg 0 (by omega)), ih (fun i hi => hf (i + 1) (by omega)) fun i hi => hg (i + 1) (by omega)]

lemma vc_inj (n : ℕ) : ∀ {f g : ℕ → ℕ}, (∀ i < n, f i < 2 ^ 64) → (∀ i < n, g i < 2 ^ 64) → vc n f = vc n g → ∀ i < n, f i = g i := by
  induction n with
  | zero => intro f g _ _ _ i hi; omega
  | succ n ih =>
    intro f g hf hg h i hi
    simp only [vc] at h
    have a := hf 0 (by omega); have b := hg 0 (by omega)
    have h0 : f 0 = g 0 := by
      have := congrArg (· % 2 ^ 64) h
      simp only [Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at this
    obtain _ | i := i
    · exact h0
    · exact ih (fun i hi => hf (i + 1) (by omega)) (fun i hi => hg (i + 1) (by omega)) (by omega) i (by omega)

/-- Digit i of a number. -/
def dig (c i : ℕ) : ℕ := c / 2 ^ (64 * i) % 2 ^ 64

lemma dig_lt (c i : ℕ) : dig c i < 2 ^ 64 := Nat.mod_lt _ (by norm_num)

lemma dig_shift (c k i : ℕ) : dig (c / 2 ^ (64 * k)) i = dig c (k + i) := by
  unfold dig; rw [Nat.div_div_eq_div_mul, ← pow_add, mul_add]

lemma vc_dig (n : ℕ) : ∀ c : ℕ, c < 2 ^ (64 * n) → vc n (dig c) = c := by
  induction n with
  | zero => intro c h; simp at h; simp [vc, h]
  | succ n ih =>
    intro c h
    have h1 : c / 2 ^ 64 < 2 ^ (64 * n) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_add]; simpa [mul_add] using h
    have h2 : (fun i => dig c (i + 1)) = dig (c / 2 ^ 64) := by
      funext i; have := dig_shift c 1 i; rw [mul_one] at this; rw [this, Nat.add_comm]
    simp only [vc]; rw [h2, ih _ h1]
    simp only [dig, mul_zero, pow_zero, Nat.div_one]
    exact Nat.mod_add_div c (2 ^ 64)

/-- The test that every digit of X is at least the digit of Y. -/
theorem vc_le_of_test {n : ℕ} {x y : ℕ → ℕ} (hx : ∀ i < n, x i < 2 ^ 63) (hy : ∀ i < n, y i < 2 ^ 63)
    (h : (vc n x + 2 ^ 63 * vc n (fun _ => 1) - vc n y) &&& (2 ^ 63 * vc n fun _ => 1) = 2 ^ 63 * vc n fun _ => 1) :
    ∀ i < n, y i ≤ x i := by
  intro i hi
  rw [vc_mul, vc_add, vc_sub n fun i hi => by have := hy i hi; omega] at h
  rw [vc_and n (fun i hi => by have := hx i hi; omega) (fun i hi => by norm_num)] at h
  have h1 := vc_inj n (fun i hi => lt_of_le_of_lt Nat.and_le_right (by norm_num)) (fun i hi => by norm_num) h i hi
  by_contra hlt
  push Not at hlt
  have h2 : x i + 2 ^ 63 * 1 - y i < 2 ^ 63 := by omega
  have h3 := Nat.and_le_left (n := x i + 2 ^ 63 * 1 - y i) (m := 2 ^ 63 * 1)
  have h4 : (x i + 2 ^ 63 * 1 - y i) &&& (2 ^ 63 * 1) = 2 ^ 63 * 1 := h1
  omega

/-- Fast packing of a list, joining neighbours first. -/
def join (b : ℕ) : List ℕ → List ℕ
  | x :: y :: l => (x + 2 ^ b * y) :: join b l
  | l => l
def pack : ℕ → ℕ → List ℕ → ℕ
  | 0, b, l => l.foldr (fun a r => a + 2 ^ b * r) 0
  | n + 1, b, l => pack n (2 * b) (join b l)

lemma join_val (b : ℕ) : ∀ l : List ℕ, (join b l).foldr (fun a r => a + 2 ^ (2 * b) * r) 0 = l.foldr (fun a r => a + 2 ^ b * r) 0
  | [] => rfl
  | [x] => by simp [join]
  | x :: y :: l => by
    simp only [join, List.foldr_cons, join_val b l]; rw [two_mul, pow_add]; ring

lemma pack_val (n : ℕ) : ∀ (b : ℕ) (l : List ℕ), pack n b l = l.foldr (fun a r => a + 2 ^ b * r) 0 := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro b l; rw [pack, ih, join_val]

lemma vc_list (l : List ℕ) : l.foldr (fun a r => a + 2 ^ 64 * r) 0 = vc l.length fun i => l.getD i 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, List.length_cons, vc, ih]; rfl

end OMA.RendezvousGrid
