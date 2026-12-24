import W2

namespace OMA.RendezvousGrid

/-! ### The greedy bound for one row against many words at once -/

/-- Letter chosen by the second walk once its known letters are used up. -/
def gl (a b : ℕ) : Bool := decide (a ≠ 0) && (decide (b = 0) || decide (a ≤ b))

def runW : ℕ → List Bool → List Bool → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, a, b, _, c => c + a + b + min a b
  | T + 1, v, u, a, b, e, c =>
    runW T v.tail u.tail (stA a (v.headD false) (u.head?.getD (gl a b))) (stB b (v.headD false) (u.head?.getD (gl a b)))
      (if v.headD false = u.head?.getD (gl a b) then e else 0) (c + pos a + pos b + e)

/-- All ones: 1 + 2^64 + … -/
def ones (n : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 64 n)) 1) 18446744073709551615

lemma ones_eq (n : ℕ) : ones n = vc n fun _ => 1 := by
  have h : ∀ n, vc n (fun _ => 1) * 18446744073709551615 + 1 = 2 ^ (64 * n) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [vc]; rw [mul_add, pow_add, ← ih]; ring
  have h1 : 2 ^ (64 * n) - 1 = vc n (fun _ => 1) * 18446744073709551615 := by have := h n; omega
  show (2 ^ (64 * n) - 1) / 18446744073709551615 = _
  rw [h1, Nat.mul_div_cancel _ (by norm_num)]

/-- 1 for every positive digit. -/
def pN (o A : ℕ) : ℕ := Nat.div (Nat.land (Nat.add A (Nat.mul 127 o)) (Nat.mul 128 o)) 128
/-- 1 for every digit with A ≤ B. -/
def lN (o A B : ℕ) : ℕ := Nat.div (Nat.land (Nat.sub (Nat.add B (Nat.mul 128 o)) A) (Nat.mul 128 o)) 128

/-- One row: the first walk has the letters xs, the second walks have the letters ys, and ms marks those whose
known letters are used up. -/
def runN (o : ℕ) : List Bool → List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ
  | _, [], A, B, _, c =>
    (fun l => Nat.add (Nat.add (Nat.add c A) B) (Nat.add (Nat.land (Nat.mul 127 l) A) (Nat.land (Nat.sub (Nat.mul 127 o) (Nat.mul 127 l)) B))) (lN o A B)
  | v, (y, m) :: ys, A, B, e, c =>
    (fun za zb x => (fun y =>
      runN o v.tail ys (Nat.sub (Nat.add A (Nat.land x za)) (Nat.land y za)) (Nat.sub (Nat.add (Nat.add B (Nat.land x zb)) (Nat.land y zb)) zb)
        (Nat.sub e (Nat.land e (Nat.add x y))) (Nat.add (Nat.add (Nat.add c za) zb) e))
      (Nat.add y (Nat.land m (Nat.land za (Nat.sub (Nat.add (lN o A B) o) zb))))) (pN o A) (pN o B)
      (match v with
        | true :: _ => o
        | _ => 0)

lemma pN_eq {n : ℕ} {a : ℕ → ℕ} (ha : ∀ i < n, a i ≤ 100) : pN (vc n fun _ => 1) (vc n a) = vc n fun i => pos (a i) := by
  have key : ∀ a ≤ 100, (a + 127 * 1) &&& (128 * 1) = 128 * pos a := by decide
  show ((vc n a + 127 * vc n fun _ => 1) &&& (128 * vc n fun _ => 1)) / 128 = _
  rw [vc_mul, vc_mul, vc_add, vc_and n (fun i hi => by have := ha i hi; omega) (fun i _ => by norm_num),
    vc_congr fun i hi => key (a i) (ha i hi), vc_div n 128 (by norm_num)]

lemma lN_eq {n : ℕ} {a b : ℕ → ℕ} (ha : ∀ i < n, a i ≤ 100) (hb : ∀ i < n, b i ≤ 100) :
    lN (vc n fun _ => 1) (vc n a) (vc n b) = vc n fun i => if a i ≤ b i then 1 else 0 := by
  have key : ∀ d < 256, d &&& (128 * 1) = 128 * if 128 ≤ d then 1 else 0 := by decide +kernel
  show ((vc n b + 128 * (vc n fun _ => 1) - vc n a) &&& (128 * vc n fun _ => 1)) / 128 = _
  rw [vc_mul, vc_add, vc_sub n (fun i hi => by have := ha i hi; omega),
    vc_and n (fun i hi => by have := hb i hi; omega) (fun i _ => by norm_num),
    vc_congr (g := fun i => 128 * if a i ≤ b i then 1 else 0) fun i hi => ?_, vc_div n 128 (by norm_num)]
  have h1 := ha i hi; have h2 := hb i hi
  rw [key _ (by omega)]; congr 1; split_ifs <;> omega

lemma bit_and {x : Bool} {p : ℕ} (hp : p ≤ 1) : x.toNat &&& p = if x then p else 0 := by
  have : p = 0 ∨ p = 1 := by omega
  rcases this with rfl | rfl <;> cases x <;> rfl

lemma pos_le (a : ℕ) : pos a ≤ 1 := by unfold pos; split_ifs <;> omega
lemma toNat_le (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide

lemma stA_pt (a : ℕ) (x y : Bool) : a + (if x then pos a else 0) - (if y then pos a else 0) = stA a x y := by
  unfold stA pos; rcases eq_or_ne a 0 with rfl | h
  · cases x <;> cases y <;> rfl
  · cases x <;> cases y <;> simp [h]
lemma stB_pt (a : ℕ) (x y : Bool) : a + (if x then pos a else 0) + (if y then pos a else 0) - pos a = stB a x y := by
  unfold stB pos; rcases eq_or_ne a 0 with rfl | h
  · cases x <;> cases y <;> rfl
  · cases x <;> cases y <;> simp [h]
lemma eE_pt {e : ℕ} (he : e ≤ 1) (x y : Bool) : e - (e &&& (x.toNat + y.toNat)) = if x = y then e else 0 := by
  have : e = 0 ∨ e = 1 := by omega
  rcases this with rfl | rfl <;> cases x <;> cases y <;> rfl

lemma yN_eq {n : ℕ} {a b : ℕ → ℕ} (ha : ∀ i < n, a i ≤ 100) (hb : ∀ i < n, b i ≤ 100) (U : ℕ → List Bool) {y m : ℕ}
    (hy : y = vc n fun i => ((U i).headD false).toNat) (hm : m = vc n fun i => if U i = [] then 1 else 0) :
    Nat.add y (Nat.land m (Nat.land (vc n fun i => pos (a i)) (Nat.sub (Nat.add (lN (vc n fun _ => 1) (vc n a) (vc n b)) (vc n fun _ => 1)) (vc n fun i => pos (b i))))) =
      vc n fun i => ((U i).head?.getD (gl (a i) (b i))).toNat := by
  show y + (m &&& ((vc n fun i => pos (a i)) &&& (lN (vc n fun _ => 1) (vc n a) (vc n b) + (vc n fun _ => 1) - (vc n fun i => pos (b i))))) = _
  rw [lN_eq ha hb, vc_add, vc_sub n (fun i _ => by have := pos_le (b i); omega),
    vc_and n (fun i _ => by have := pos_le (a i); omega) (fun i _ => by split_ifs <;> omega), hy, hm,
    vc_and n (fun i _ => by split_ifs <;> omega) (fun i _ => lt_of_le_of_lt Nat.and_le_left (by have := pos_le (a i); omega)), vc_add]
  refine vc_congr fun i _ => ?_
  rcases h : U i with _ | ⟨x, l⟩
  · simp only [List.headD_nil, Bool.toNat_false, if_true, List.head?_nil, Option.getD_none, gl, pos, zero_add]
    by_cases h1 : a i = 0
    · simp [h1]
    · by_cases h2 : b i = 0
      · simp [h1, h2]
      · by_cases h3 : a i ≤ b i <;> simp [h1, h2, h3]
  · simp

lemma x_eq (n : ℕ) (v : List Bool) : (match v with
        | true :: _ => vc n fun _ => 1
        | _ => 0) = vc n fun _ => (v.headD false).toNat := by
  have h0 := vc_mul n 0 (fun _ => 0)
  rw [zero_mul] at h0
  rcases v with _ | ⟨_ | _, v⟩
  · exact h0
  · exact h0
  · rfl

/-- Letters and end marks of the second walks. -/
def Lets (n : ℕ) (ys : List (ℕ × ℕ)) (U : ℕ → List Bool) : Prop :=
  ∀ t < ys.length, (ys.getD t (0, 0)).1 = (vc n fun i => (((U i).drop t).headD false).toNat) ∧ (ys.getD t (0, 0)).2 = vc n fun i => if (U i).drop t = [] then 1 else 0

theorem runN_eq (n : ℕ) : ∀ (ys : List (ℕ × ℕ)) (U : ℕ → List Bool) (v : List Bool) (a b e c : ℕ → ℕ), Lets n ys U →
    (∀ i < n, a i + ys.length ≤ 100) → (∀ i < n, b i + ys.length ≤ 100) → (∀ i < n, e i ≤ 1) →
    runN (vc n fun _ => 1) v ys (vc n a) (vc n b) (vc n e) (vc n c) = vc n fun i => runW ys.length v (U i) (a i) (b i) (e i) (c i) := by
  intro ys
  induction ys with
  | nil =>
    intro U v a b e c _ ha hb _
    simp only [List.length_nil, add_zero] at ha hb
    simp only [runN, runW, List.length_nil]
    rw [lN_eq ha hb]
    show vc n c + vc n a + vc n b + ((127 * _ &&& vc n a) + ((127 * _ - 127 * _) &&& vc n b)) = _
    rw [vc_mul, vc_mul, vc_sub n (fun i _ => by split_ifs <;> omega),
      vc_and n (fun i _ => by split_ifs <;> norm_num) (fun i hi => by have := ha i hi; omega),
      vc_and n (fun i _ => by split_ifs <;> norm_num) (fun i hi => by have := hb i hi; omega), vc_add, vc_add, vc_add, vc_add]
    refine vc_congr fun i hi => ?_
    have k : ∀ a ≤ 100, (127 * 1 &&& a) = a := by decide
    have h1 := k _ (ha i hi); have h2 := k _ (hb i hi)
    by_cases h : a i ≤ b i
    · simp only [if_pos h, h1, Nat.sub_self, Nat.zero_and, min_eq_left h, add_zero]
    · simp only [if_neg h, mul_zero, Nat.zero_and, Nat.sub_zero, h2, min_eq_right (le_of_not_ge h), zero_add]
  | cons y ys ih =>
    intro U v a b e c hx ha hb he
    obtain ⟨y, m⟩ := y
    simp only [List.length_cons] at ha hb
    have ha' : ∀ i < n, a i ≤ 100 := fun i hi => by have := ha i hi; omega
    have hb' : ∀ i < n, b i ≤ 100 := fun i hi => by have := hb i hi; omega
    have y0 : y = vc n fun i => ((U i).headD false).toNat := by simpa using (hx 0 (by simp)).1
    have m0 : m = vc n fun i => if U i = [] then 1 else 0 := by simpa using (hx 0 (by simp)).2
    set x : Bool := v.headD false with hx'
    set Y : ℕ → Bool := fun i => (U i).head?.getD (gl (a i) (b i)) with hY
    simp only [runN, runW, List.length_cons]
    rw [pN_eq ha', pN_eq hb', yN_eq ha' hb' U y0 m0, x_eq]
    have eA : Nat.sub (Nat.add (vc n a) (Nat.land (vc n fun _ => x.toNat) (vc n fun i => pos (a i)))) (Nat.land (vc n fun i => (Y i).toNat) (vc n fun i => pos (a i))) =
        vc n fun i => stA (a i) x (Y i) := by
      show vc n a + (vc n _ &&& vc n _) - (vc n _ &&& vc n _) = _
      rw [vc_and n (fun i _ => by have := toNat_le x; omega) (fun i _ => by have := pos_le (a i); omega),
        vc_and n (fun i _ => by have := toNat_le (Y i); omega) (fun i _ => by have := pos_le (a i); omega), vc_add]
      have pt : ∀ i, (x.toNat &&& pos (a i)) = (if x then pos (a i) else 0) ∧ ((Y i).toNat &&& pos (a i)) = (if Y i then pos (a i) else 0) :=
        fun i => ⟨bit_and (pos_le _), bit_and (pos_le _)⟩
      rw [vc_sub n (fun i _ => by rw [(pt i).1, (pt i).2]; unfold pos; split_ifs <;> omega)]
      refine vc_congr fun i _ => ?_
      rw [(pt i).1, (pt i).2]; exact stA_pt _ _ _
    have eB : Nat.sub (Nat.add (Nat.add (vc n b) (Nat.land (vc n fun _ => x.toNat) (vc n fun i => pos (b i)))) (Nat.land (vc n fun i => (Y i).toNat) (vc n fun i => pos (b i)))) (vc n fun i => pos (b i)) =
        vc n fun i => stB (b i) x (Y i) := by
      show vc n b + (vc n _ &&& vc n _) + (vc n _ &&& vc n _) - vc n _ = _
      rw [vc_and n (fun i _ => by have := toNat_le x; omega) (fun i _ => by have := pos_le (b i); omega),
        vc_and n (fun i _ => by have := toNat_le (Y i); omega) (fun i _ => by have := pos_le (b i); omega), vc_add, vc_add]
      have pt : ∀ i, (x.toNat &&& pos (b i)) = (if x then pos (b i) else 0) ∧ ((Y i).toNat &&& pos (b i)) = (if Y i then pos (b i) else 0) :=
        fun i => ⟨bit_and (pos_le _), bit_and (pos_le _)⟩
      rw [vc_sub n (fun i _ => by unfold pos; split_ifs <;> omega)]
      refine vc_congr fun i _ => ?_
      rw [(pt i).1, (pt i).2]; exact stB_pt _ _ _
    have eE : Nat.sub (vc n e) (Nat.land (vc n e) (Nat.add (vc n fun _ => x.toNat) (vc n fun i => (Y i).toNat))) =
        vc n fun i => if x = Y i then e i else 0 := by
      show vc n e - (vc n e &&& (vc n _ + vc n _)) = _
      rw [vc_add, vc_and n (fun i hi => by have := he i hi; omega) (fun i _ => by have := toNat_le x; have := toNat_le (Y i); omega),
        vc_sub n (fun i _ => Nat.and_le_left)]
      exact vc_congr fun i hi => eE_pt (he i hi) _ _
    have eC : Nat.add (Nat.add (Nat.add (vc n c) (vc n fun i => pos (a i))) (vc n fun i => pos (b i))) (vc n e) = vc n fun i => c i + pos (a i) + pos (b i) + e i := by
      show vc n _ + vc n _ + vc n _ + vc n _ = _
      rw [vc_add, vc_add, vc_add]
    rw [eA, eB, eE, eC]
    have sA : ∀ i, stA (a i) x (Y i) ≤ a i + 1 := fun i => by unfold stA; have := toNat_le x; split_ifs <;> omega
    have sB : ∀ i, stB (b i) x (Y i) ≤ b i + 1 := fun i => by unfold stB; have := toNat_le x; have := toNat_le (Y i); split_ifs <;> omega
    refine ih (fun i => (U i).tail) v.tail _ _ _ _ (fun t ht => ?_)
      (fun i hi => by have := ha i hi; have := sA i; omega) (fun i hi => by have := hb i hi; have := sB i; omega)
      (fun i hi => by have := he i hi; split_ifs <;> omega)
    have := hx (t + 1) (by simpa using ht)
    simpa only [List.getD_cons_succ, List.drop_tail] using this

end OMA.RendezvousGrid
