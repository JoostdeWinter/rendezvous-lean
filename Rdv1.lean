import RdvBase

namespace OMA.RendezvousGrid
open MeasureTheory Set
open scoped ENNReal

/-! ### Lower bound for a pair of words from their first letters -/

def sg (b : Bool) : ℤ := if b then 1 else -1

/-- First time at which z + e₁ x + e₂ y = t. -/
noncomputable def tau (t e₁ e₂ z : ℤ) (w₁ w₂ : ℕ → Bool) : ℝ≥0∞ :=
  ⨅ k : {k : ℕ // z + e₁ * walk w₁ k + e₂ * walk w₂ k = t}, (k.val : ℝ≥0∞)

lemma walk_one_add (w : ℕ → Bool) (k : ℕ) : walk w (k + 1) = sg (w 0) + walk (sh 1 w) k := by
  rw [Nat.add_comm, walk_add]; congr 1; simp [walk, sg]

lemma tau_step {t e₁ e₂ z : ℤ} (h : z ≠ t) (w₁ w₂ : ℕ → Bool) :
    1 + tau t e₁ e₂ (z + e₁ * sg (w₁ 0) + e₂ * sg (w₂ 0)) (sh 1 w₁) (sh 1 w₂) ≤ tau t e₁ e₂ z w₁ w₂ := by
  refine le_iInf fun ⟨k, hk⟩ => ?_
  obtain _ | k := k
  · simp [walk_zero] at hk; exact absurd hk h
  · rw [walk_one_add, walk_one_add] at hk
    have : tau t e₁ e₂ (z + e₁ * sg (w₁ 0) + e₂ * sg (w₂ 0)) (sh 1 w₁) (sh 1 w₂) ≤ (k : ℝ≥0∞) :=
      iInf_le (fun k : {k : ℕ // _ = t} => (k.val : ℝ≥0∞)) ⟨k, by linarith⟩
    push_cast; rw [add_comm]; gcongr

/-- Sum of the outstanding meeting times. -/
noncomputable def Rem (g s : ℤ) (a b o : Bool) (w₁ w₂ : ℕ → Bool) : ℝ≥0∞ :=
  (if a then tau 2 1 (-1) g w₁ w₂ else 0) + (if b then tau (-2) 1 (-1) g w₁ w₂ else 0) +
    (if o then tau (-2) 1 1 s w₁ w₂ else 0)

def cnt (a b o : Bool) : ℕ := a.toNat + b.toNat + o.toNat

/-- Every step serves either a parallel meeting or an opposite one. -/
def fin (g s : ℤ) (a b o : Bool) : ℕ :=
  let c := ((s + 2) / 2).toNat
  let d := if a then ((2 - g) / 2).toNat else ((g + 2) / 2).toNat
  match a, b, o with
  | false, false, true => c
  | true, false, false => d
  | false, true, false => d
  | true, false, true => c + d + min c d
  | false, true, true => c + d + min c d
  | _, _, _ => 0

def low : ℕ → List Bool → List Bool → ℤ → ℤ → Bool → Bool → Bool → ℕ
  | 0, _, _, _, _, _, _, _ => 0
  | n + 1, u, v, g, s, a, b, o =>
    let go (x y : Bool) := low n u.tail v.tail (g + sg x - sg y) (s + sg x + sg y)
      (a && !decide (g + sg x - sg y = 2)) (b && !decide (g + sg x - sg y = -2)) (o && !decide (s + sg x + sg y = -2))
    match a, b, o with
    | false, false, false => 0
    | _, _, _ =>
    match u, v with
    | [], [] => fin g s a b o
    | x :: _, y :: _ => cnt a b o + go x y
    | [], y :: _ => cnt a b o + min (go true y) (go false y)
    | x :: _, [] => cnt a b o + min (go x true) (go x false)

/-- The walk starts with the letters of the list. -/
def ext : List Bool → (ℕ → Bool) → Prop
  | [], _ => True
  | b :: u, w => w 0 = b ∧ ext u (sh 1 w)

lemma two_low {t : ℤ} {g s : ℤ} {d : ℕ}
    (hd : (d : ℤ) * 2 ≤ |t - g|) (w₁ w₂ : ℕ → Bool) :
    ((((s + 2) / 2).toNat + d + min ((s + 2) / 2).toNat d : ℕ) : ℝ≥0∞) ≤ tau t 1 (-1) g w₁ w₂ + tau (-2) 1 1 s w₁ w₂ := by
  unfold tau
  rw [ENNReal.iInf_add]
  refine le_iInf fun ⟨k, hk⟩ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun ⟨l, hl⟩ => ?_
  simp only at hk hl ⊢
  have hk0 := walk_bound w₁ k
  have hk1 := walk_bound w₂ k
  have hl0 := walk_bound w₁ l
  have hl1 := walk_bound w₂ l
  have step (w : ℕ → Bool) {i j : ℕ} (h : i ≤ j) :
      -(j - (i : ℤ)) ≤ walk w j - walk w i ∧ walk w j - walk w i ≤ j - (i : ℤ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [walk_add, add_sub_cancel_left, Nat.cast_add, add_sub_cancel_left]
    exact walk_bound (sh i w) m
  have h : ((s + 2) / 2).toNat + d + min ((s + 2) / 2).toNat d ≤ k + l := by
    rcases le_total k l with h | h <;> have h₁ := step w₁ h <;> have h₂ := step w₂ h <;>
      rcases abs_cases (t - g) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at hd <;> omega
  exact_mod_cast h

lemma one_low {t e : ℤ} (he : e = 1 ∨ e = -1) {z : ℤ} {d : ℕ} (hd : (d : ℤ) * 2 ≤ |t - z|) (w₁ w₂ : ℕ → Bool) :
    (d : ℝ≥0∞) ≤ tau t 1 e z w₁ w₂ := by
  refine le_iInf fun ⟨k, hk⟩ => ?_
  have hk0 := walk_bound w₁ k
  have hk1 := walk_bound w₂ k
  have h : d ≤ k := by
    rcases he with rfl | rfl <;> rcases abs_cases (t - z) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at hd <;> omega
  exact_mod_cast h

lemma toNat_two (z : ℤ) : (((z / 2).toNat : ℕ) : ℤ) * 2 ≤ |z| := by
  rcases abs_cases z with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

lemma fin_low (g s : ℤ) (a b o : Bool) (w₁ w₂ : ℕ → Bool) : (fin g s a b o : ℝ≥0∞) ≤ Rem g s a b o w₁ w₂ := by
  have hs : ((((s + 2) / 2).toNat : ℕ) : ℤ) * 2 ≤ |(-2) - s| := by
    rw [abs_sub_comm]; simpa using toNat_two (s + 2)
  have hg : ((((g + 2) / 2).toNat : ℕ) : ℤ) * 2 ≤ |(-2) - g| := by
    rw [abs_sub_comm]; simpa using toNat_two (g + 2)
  have hh := toNat_two (2 - g)
  cases a <;> cases b <;> cases o <;> simp only [fin, Rem, if_true, if_false, Bool.false_eq_true, zero_add, add_zero, Nat.cast_zero, zero_le, le_refl]
  · exact one_low (Or.inl rfl) hs w₁ w₂
  · exact one_low (Or.inr rfl) hg w₁ w₂
  · exact two_low hg w₁ w₂
  · exact one_low (Or.inr rfl) hh w₁ w₂
  · exact two_low hh w₁ w₂

lemma rem_step {g s : ℤ} {a b o : Bool} (ha : a = true → g ≠ 2) (hb : b = true → g ≠ -2) (ho : o = true → s ≠ -2)
    (w₁ w₂ : ℕ → Bool) :
    (cnt a b o : ℝ≥0∞) + Rem (g + sg (w₁ 0) - sg (w₂ 0)) (s + sg (w₁ 0) + sg (w₂ 0))
      (a && !decide (g + sg (w₁ 0) - sg (w₂ 0) = 2)) (b && !decide (g + sg (w₁ 0) - sg (w₂ 0) = -2))
      (o && !decide (s + sg (w₁ 0) + sg (w₂ 0) = -2)) (sh 1 w₁) (sh 1 w₂) ≤ Rem g s a b o w₁ w₂ := by
  have key : ∀ (c : Bool) (t e z z' : ℤ), (c = true → z ≠ t) → z' = z + 1 * sg (w₁ 0) + e * sg (w₂ 0) →
      ((c.toNat : ℕ) : ℝ≥0∞) + (if (c && !decide (z' = t)) = true then tau t 1 e z' (sh 1 w₁) (sh 1 w₂) else 0) ≤
        if c = true then tau t 1 e z w₁ w₂ else 0 := by
    rintro c t e z z' hc rfl
    cases c
    · simp
    · refine le_trans ?_ (tau_step (hc rfl) w₁ w₂)
      simp only [Bool.toNat_true, Nat.cast_one, Bool.true_and]
      gcongr
      split_ifs <;> simp
  have h1 := key a 2 (-1) g (g + sg (w₁ 0) - sg (w₂ 0)) ha (by ring)
  have h2 := key b (-2) (-1) g (g + sg (w₁ 0) - sg (w₂ 0)) hb (by ring)
  have h3 := key o (-2) 1 s (s + sg (w₁ 0) + sg (w₂ 0)) ho (by ring)
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add h1 h2) h3)
  unfold cnt Rem; push_cast; ring

lemma low_succ {n : ℕ} {u v : List Bool} {g s : ℤ} {a b o : Bool} (h0 : ¬(a = false ∧ b = false ∧ o = false)) :
    low (n + 1) u v g s a b o =
      let go (x y : Bool) := low n u.tail v.tail (g + sg x - sg y) (s + sg x + sg y)
        (a && !decide (g + sg x - sg y = 2)) (b && !decide (g + sg x - sg y = -2)) (o && !decide (s + sg x + sg y = -2))
      match u, v with
      | [], [] => fin g s a b o
      | x :: _, y :: _ => cnt a b o + go x y
      | [], y :: _ => cnt a b o + min (go true y) (go false y)
      | x :: _, [] => cnt a b o + min (go x true) (go x false) := by
  revert h0
  cases a <;> cases b <;> cases o <;> intro h0 <;>
    first
    | exact absurd ⟨rfl, rfl, rfl⟩ h0
    | (rcases u with _ | ⟨x, u⟩ <;> rcases v with _ | ⟨y, v⟩ <;> rfl)

theorem low_le (n : ℕ) : ∀ (u v : List Bool) (g s : ℤ) (a b o : Bool) (w₁ w₂ : ℕ → Bool), ext u w₁ → ext v w₂ →
    (a = true → g ≠ 2) → (b = true → g ≠ -2) → (o = true → s ≠ -2) → (low n u v g s a b o : ℝ≥0∞) ≤ Rem g s a b o w₁ w₂ := by
  induction n with
  | zero => intros; simp [low]
  | succ n ih =>
    intro u v g s a b o w₁ w₂ hu hv ha hb ho
    by_cases h0 : a = false ∧ b = false ∧ o = false
    · obtain ⟨rfl, rfl, rfl⟩ := h0; simp [low]
    have tl : ∀ (u : List Bool) (w : ℕ → Bool), ext u w → ext u.tail (sh 1 w) := by
      rintro (_ | ⟨x, u⟩) w h
      · trivial
      · exact h.2
    have rest := ih u.tail v.tail (g + sg (w₁ 0) - sg (w₂ 0)) (s + sg (w₁ 0) + sg (w₂ 0))
      (a && !decide (g + sg (w₁ 0) - sg (w₂ 0) = 2)) (b && !decide (g + sg (w₁ 0) - sg (w₂ 0) = -2))
      (o && !decide (s + sg (w₁ 0) + sg (w₂ 0) = -2)) (sh 1 w₁) (sh 1 w₂) (tl u w₁ hu) (tl v w₂ hv)
      (by simp) (by simp) (by simp)
    have st := (add_le_add (le_refl (cnt a b o : ℝ≥0∞)) rest).trans (rem_step ha hb ho w₁ w₂)
    rw [low_succ h0]
    rcases u with _ | ⟨x, u⟩ <;> rcases v with _ | ⟨y, v⟩
    · exact fin_low g s a b o w₁ w₂
    · refine le_trans ?_ st
      obtain ⟨rfl, -⟩ := hv; push_cast; gcongr
      cases w₁ 0
      · exact min_le_right _ _
      · exact min_le_left _ _
    · refine le_trans ?_ st
      obtain ⟨rfl, -⟩ := hu; push_cast; gcongr
      cases w₂ 0
      · exact min_le_right _ _
      · exact min_le_left _ _
    · refine le_trans ?_ st
      obtain ⟨rfl, -⟩ := hu; obtain ⟨rfl, -⟩ := hv; push_cast; exact le_rfl

end OMA.RendezvousGrid
