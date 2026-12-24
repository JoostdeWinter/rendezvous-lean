import W7

namespace OMA.RendezvousGrid
open MeasureTheory Set Tr
open scoped ENNReal

/-! ### What the table has to satisfy -/

/-- The scale of the table. -/
def SS : ℕ := 1099511627776

/-- The data of a table. Class K has n K groups with the words w K i. Group i lies in the main group a K i, whose row in the
main factor is F (a K i). The factor of class K is Y K. For i < j the word of group i is the larger one: om K i j charges a next move plus of group i
against group j, and oq K i j charges a next move minus of group j against group i. -/
structure Tab where
  N : ℕ
  n : ℕ → ℕ
  w : ℕ → ℕ → List Bool
  a : ℕ → ℕ → ℕ
  r : ℕ
  F : ℕ → ℕ → ℤ
  y : ℕ → ℕ
  Y : ℕ → ℕ → ℕ → ℤ
  om : ℕ → ℕ → ℕ → ℕ
  oq : ℕ → ℕ → ℕ → ℕ

variable (D : Tab) (c g ts : ℕ)

def Tab.PP (i j : ℕ) : ℤ := ∑ k ∈ Finset.range D.r, D.F i k * D.F j k
def Tab.YY (K i j : ℕ) : ℤ := ∑ k ∈ Finset.range (D.y K), D.Y K i k * D.Y K j k
def Tab.UU (K i j : ℕ) : ℕ := ∑ k ∈ Finset.range (D.n K), D.om K k i * D.om K k j
def Tab.VV (K i j : ℕ) : ℕ := ∑ k ∈ Finset.range (D.n K), D.oq K i k * D.oq K j k

/-- Different classes. -/
def Tab.Cross : Prop := ∀ K L, K < L → L < D.N → ∀ i < D.n K, ∀ j < D.n L, ∃ e : ℕ,
  (∀ x y : W, ext (D.w K i) x → ext (D.w L j) y → (e : ℝ≥0∞) ≤ T3 c x y) ∧ (g : ℤ) + D.PP (D.a K i) (D.a L j) ≤ SS * e

/-- Two groups of one class. -/
def Tab.Inside : Prop := ∀ K < D.N, ∀ i j, i < j → j < D.n K → ∀ p q : Bool, ∃ e : ℕ,
  (∀ x y : W, ext (D.w K i ++ [p]) x → ext (D.w K j ++ [q]) y → (e : ℝ≥0∞) ≤ T3 c x y) ∧
    (g : ℤ) + D.PP (D.a K i) (D.a K j) + D.YY K i j + 32768 * (D.UU K i j + D.VV K i j : ℕ) + (if p then 1431655766 * (D.om K i j : ℤ) else 0) + (if q then 0 else 1431655766 * (D.oq K i j : ℤ)) ≤
      SS * e + 268435456 * (D.om K i j + D.oq K i j : ℕ)

/-- One group against itself. -/
def Tab.Diag : Prop := ∀ K < D.N, ∀ i < D.n K, ∃ o : ℕ, (∀ x y : W, ext (D.w K i) x → ext (D.w K i) y → (o : ℝ≥0∞) ≤ OT c x y) ∧
  (g : ℤ) + D.PP (D.a K i) (D.a K i) + D.YY K i i + 32768 * (D.UU K i i + D.VV K i i : ℕ) ≤ SS * (2 * (D.w K i).length + o) + ts

def Tab.Up : Prop := ∀ K i j, D.om K i j ≠ 0 ∨ D.oq K i j ≠ 0 → i < j ∧ j < D.n K

variable {D c g ts}

lemma sq_sum_nonneg {ι : Type*} (R : Finset ι) (r : ℕ) (f : ι → ℕ → ℝ) (m : ι → ℝ) :
    0 ≤ ∑ p ∈ R, ∑ q ∈ R, (∑ k ∈ Finset.range r, f p k * f q k) * (m p * m q) := by
  have : ∑ p ∈ R, ∑ q ∈ R, (∑ k ∈ Finset.range r, f p k * f q k) * (m p * m q) = ∑ k ∈ Finset.range r, (∑ p ∈ R, f p k * m p) ^ 2 := by
    calc _ = ∑ p ∈ R, ∑ q ∈ R, ∑ k ∈ Finset.range r, (f p k * m p) * (f q k * m q) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ p ∈ R, ∑ k ∈ Finset.range r, ∑ q ∈ R, (f p k * m p) * (f q k * m q) := Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ k ∈ Finset.range r, ∑ p ∈ R, ∑ q ∈ R, (f p k * m p) * (f q k * m q) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by rw [pow_two, Finset.sum_mul_sum]
  rw [this]; exact Finset.sum_nonneg fun k _ => sq_nonneg _

theorem Tab.bound {t : Tr} (hc : Cover t D.N D.n D.w) (h1 : D.Cross c g) (h2 : D.Inside c g) (h3 : D.Diag c g ts) (h4 : D.Up)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ ts / SS) (hd2 : d ≤ 17 / 2) (hD : Dir (ENNReal.ofReal d)) (ν : Measure W) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (g / SS - (ts / SS - d)) ≤ ∫⁻ z, T3 c z.1 z.2 ∂(ν.prod ν) := by
  set γ : ℝ := g / SS - (ts / SS - d) with hγ
  have hS : (0 : ℝ) < SS := by norm_num [SS]
  have hγ' : γ * SS ≤ g := by
    have : γ * SS = g - (ts - d * SS) := by rw [hγ]; field_simp
    have h5 : d * SS ≤ ts := (le_div_iff₀ hS).1 hd1
    linarith
  set R := Ix D.N D.n with hR
  set w : (Σ _ : ℕ, ℕ) → List Bool := fun p => D.w p.1 p.2 with hw
  set m : (Σ _ : ℕ, ℕ) → ℝ := fun p => ms ν (w p) with hm
  set a : (Σ _ : ℕ, ℕ) → ℝ := fun p => ms ν (w p ++ [false]) with ha
  set b : (Σ _ : ℕ, ℕ) → ℝ := fun p => ms ν (w p ++ [true]) with hb
  set U : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → ℝ := fun p q => if p.1 = q.1 then 1 / 4096 * (D.om p.1 p.2 q.2 : ℝ) else 0 with hU
  set V : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → ℝ := fun p q => if p.1 = q.1 then 1 / 4096 * (D.oq p.1 q.2 p.2 : ℝ) else 0 with hV
  set G : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) → ℝ := fun p q => (D.PP (D.a p.1 p.2) (D.a q.1 q.2) + if p.1 = q.1 then (D.YY p.1 p.2 q.2 : ℝ) else 0) / SS with hG
  have huniv : ν (cyl []) = 1 := by simp [cyl, ext]
  have hI : I2 (T3 c) ν [] [] = ∫⁻ z, T3 c z.1 z.2 ∂(ν.prod ν) := by
    unfold I2; have : cyl [] = univ := by ext w; simp [cyl, ext]
    rw [this, univ_prod_univ, Measure.restrict_univ]
  have h1' : ∑ p ∈ R, m p = 1 := by rw [hm, ms_total hc]; unfold ms; rw [huniv]; rfl
  have hsplit : ∀ p, m p = a p + b p := fun p => ms_split (w p)
  have hG0 : 0 ≤ ∑ p ∈ R, ∑ q ∈ R, G p q * (m p * m q) := by
    have e : ∀ p q, G p q * (m p * m q) = ((∑ k ∈ Finset.range D.r, (D.F (D.a p.1 p.2) k : ℝ) * D.F (D.a q.1 q.2) k) * (m p * m q)) / SS +
        ((if p.1 = q.1 then (D.YY p.1 p.2 q.2 : ℝ) else 0) * (m p * m q)) / SS := fun p q => by
      rw [hG]; simp only [Tab.PP]; push_cast; ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_div]
    refine add_nonneg (div_nonneg (sq_sum_nonneg R D.r (fun p k => (D.F (D.a p.1 p.2) k : ℝ)) m) hS.le) (div_nonneg ?_ hS.le)
    rw [hR, Ix, Finset.sum_sigma]
    refine Finset.sum_nonneg fun K hK => ?_
    have e2 : ∀ i, ∑ q ∈ (Finset.range D.N).sigma (fun K => Finset.range (D.n K)), (if K = q.1 then (D.YY K i q.2 : ℝ) else 0) * (m ⟨K, i⟩ * m q) =
        ∑ j ∈ Finset.range (D.n K), (∑ k ∈ Finset.range (D.y K), (D.Y K i k : ℝ) * D.Y K j k) * (m ⟨K, i⟩ * m ⟨K, j⟩) := by
      intro i
      rw [Finset.sum_sigma, Finset.sum_eq_single K]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [if_true, Tab.YY]; push_cast; rfl
      · intro L _ hL; exact Finset.sum_eq_zero fun j _ => by rw [if_neg (Ne.symm hL), zero_mul]
      · intro h; exact absurd hK h
    simp_rw [e2]
    exact sq_sum_nonneg (Finset.range (D.n K)) (D.y K) (fun i k => (D.Y K i k : ℝ)) fun i => m ⟨K, i⟩
  have key := table_sum R (γ := γ) hd2 m a b (fun p => ms_nonneg _) (fun p => ms_nonneg _) hsplit h1' G U V
    (fun p q => by rw [hU]; simp only; split_ifs <;> positivity) (fun p q => by rw [hV]; simp only; split_ifs <;> positivity) hG0
  rw [← hI]
  refine le_trans (ENNReal.ofReal_le_ofReal key) (all_pairs hc _ ?_)
  -- the sum of the products of the charges
  have hUU : ∀ p ∈ R, ∀ q ∈ R, ∑ k ∈ R, U k p * U k q = if p.1 = q.1 then 1 / 16777216 * (D.UU p.1 p.2 q.2 : ℝ) else 0 := by
    intro p hp q _
    rw [hR, Ix, Finset.sum_sigma]
    by_cases h : p.1 = q.1
    · rw [if_pos h, Finset.sum_eq_single p.1]
      · simp only [hU, if_true, if_pos h, Tab.UU]; push_cast; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      · intro L _ hL; exact Finset.sum_eq_zero fun j _ => by simp only [hU]; rw [if_neg hL, zero_mul]
      · intro h'; exact absurd (Finset.mem_range.2 (mem_Ix.1 hp).1) h'
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun L _ => Finset.sum_eq_zero fun j _ => ?_
      simp only [hU]
      by_cases h' : L = p.1
      · rw [if_neg (show ¬ L = q.1 by rw [h']; exact h), mul_zero]
      · rw [if_neg h', zero_mul]
  have hVV : ∀ p ∈ R, ∀ q ∈ R, ∑ k ∈ R, V k p * V k q = if p.1 = q.1 then 1 / 16777216 * (D.VV p.1 p.2 q.2 : ℝ) else 0 := by
    intro p hp q _
    rw [hR, Ix, Finset.sum_sigma]
    by_cases h : p.1 = q.1
    · rw [if_pos h, Finset.sum_eq_single p.1]
      · simp only [hV, if_true, if_pos h, Tab.VV]; push_cast; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      · intro L _ hL; exact Finset.sum_eq_zero fun j _ => by simp only [hV]; rw [if_neg hL, zero_mul]
      · intro h'; exact absurd (Finset.mem_range.2 (mem_Ix.1 hp).1) h'
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun L _ => Finset.sum_eq_zero fun j _ => ?_
      simp only [hV]
      by_cases h' : L = p.1
      · rw [if_neg (show ¬ L = q.1 by rw [h']; exact h), mul_zero]
      · rw [if_neg h', zero_mul]
  -- one order of two different groups
  have two : ∀ p ∈ R, ∀ q ∈ R, (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) →
      ENNReal.ofReal ((γ + G p q + (∑ k ∈ R, U k p * U k q) / 2 + (∑ k ∈ R, V k p * V k q) / 2 - U p q - V q p) * (m p * m q) + 16 / 3 * (U p q * (b p * m q)) +
        16 / 3 * (V q p * (m p * a q))) ≤ I2 (T3 c) ν (w p) (w q) ∧ U q p = 0 ∧ V p q = 0 := by
    intro p hp q hq hlt
    obtain ⟨hp1, hp2⟩ := mem_Ix.1 hp
    obtain ⟨hq1, hq2⟩ := mem_Ix.1 hq
    rw [hUU p hp q hq, hVV p hp q hq]
    rcases hlt with hlt | ⟨he, hlt⟩
    · have hne : ¬ p.1 = q.1 := by omega
      refine ⟨?_, by simp only [hU]; rw [if_neg (Ne.symm hne)], by simp only [hV]; rw [if_neg hne]⟩
      obtain ⟨e, he1, he2⟩ := h1 p.1 q.1 hlt hq1 p.2 hp2 q.2 hq2
      have h5 := I2_const (ν := ν) (T := T3 c) he1
      rw [← ENNReal.ofReal_natCast, mass_mul (by positivity)] at h5
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) h5
      have h6 : ((g : ℝ) + D.PP (D.a p.1 p.2) (D.a q.1 q.2)) ≤ SS * e := by exact_mod_cast he2
      simp only [hU, hV, hG, if_neg hne, if_neg (Ne.symm hne)]
      have h7 : γ + (D.PP (D.a p.1 p.2) (D.a q.1 q.2) + 0) / SS ≤ e := by
        rw [add_zero, ← le_sub_iff_add_le', div_le_iff₀ hS]; nlinarith
      have h8 : 0 ≤ m p * m q := mul_nonneg (ms_nonneg _) (ms_nonneg _)
      have h9 := mul_le_mul_of_nonneg_right h7 h8
      calc _ = (γ + (D.PP (D.a p.1 p.2) (D.a q.1 q.2) + 0) / SS) * (m p * m q) := by ring
        _ ≤ _ := h9
    · obtain ⟨K, i⟩ := p; obtain ⟨L, j⟩ := q
      simp only at he hlt hp1 hp2 hq1 hq2
      subst he
      refine ⟨?_, ?_, ?_⟩
      · set O : ℝ := (D.om K i j : ℝ) with hO
        set O' : ℝ := (D.oq K i j : ℝ) with hO'
        have hO0 : 0 ≤ O := by rw [hO]; positivity
        have hO1 : 0 ≤ O' := by rw [hO']; positivity
        set B : ℝ := γ + (D.PP (D.a K i) (D.a K j) + D.YY K i j) / SS + 1 / 33554432 * ((D.UU K i j : ℝ) + D.VV K i j) - 1 / 4096 * O - 1 / 4096 * O' with hB
        have h6 : ∀ x y : Bool, ENNReal.ofReal (B + (if x then 1 / 768 * O else 0) + if y then 0 else 1 / 768 * O') * (ν (cyl (D.w K i ++ [x])) * ν (cyl (D.w K j ++ [y]))) ≤ I2 (T3 c) ν (D.w K i ++ [x]) (D.w K j ++ [y]) := by
          intro x y
          obtain ⟨e, he1, he2⟩ := h2 K hp1 i j hlt hq2 x y
          have h5 := I2_const (ν := ν) (T := T3 c) he1
          refine le_trans (mul_le_mul' ?_ le_rfl) h5
          rw [← ENNReal.ofReal_natCast]; apply ENNReal.ofReal_le_ofReal
          have h7 : ((g : ℝ) + D.PP (D.a K i) (D.a K j) + D.YY K i j + 32768 * (D.UU K i j + D.VV K i j) + (if x then 1431655766 * O else 0) + (if y then 0 else 1431655766 * O')) ≤ SS * e + 268435456 * (O + O') := by
            rw [hO, hO']; exact_mod_cast he2
          have h8 : (SS : ℝ) = 1099511627776 := by norm_num [SS]
          have h9 : (B + (if x then 1 / 768 * O else 0) + if y then 0 else 1 / 768 * O') * SS ≤ e * SS := by
            have : (D.PP (D.a K i) (D.a K j) + D.YY K i j : ℝ) / SS * SS = D.PP (D.a K i) (D.a K j) + D.YY K i j := div_mul_cancel₀ _ hS.ne'
            have h10 : γ * 1099511627776 ≤ g := by rw [← h8]; exact hγ'
            rw [hB, add_mul, add_mul, sub_mul, sub_mul, add_mul, add_mul, this]
            rw [h8] at h7 ⊢
            split_ifs at h7 ⊢ <;> linarith
          exact le_of_mul_le_mul_right h9 hS
        have h7 := pair_split (ν := ν) (T := T3 c) (fun x y => B + (if x then 1 / 768 * O else 0) + if y then 0 else 1 / 768 * O') h6
        refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) h7
        have e1 : m ⟨K, i⟩ = ms ν (D.w K i ++ [false]) + ms ν (D.w K i ++ [true]) := ms_split _
        have e2 : m ⟨K, j⟩ = ms ν (D.w K j ++ [false]) + ms ν (D.w K j ++ [true]) := ms_split _
        simp only [hU, hV, hG, if_true, hB, ← hO, ← hO', e1, e2, hb, ha, hw, Bool.false_eq_true, if_false]
        ring
      · simp only [hU, if_true]
        have : D.om K j i = 0 := by by_contra h; have := (h4 K j i (Or.inl h)).1; omega
        rw [this]; simp
      · simp only [hV, if_true]
        have : D.oq K j i = 0 := by by_contra h; have := (h4 K j i (Or.inr h)).1; omega
        rw [this]; simp
  intro p hp q hq
  by_cases hpq : p = q
  · subst hpq
    obtain ⟨hp1, hp2⟩ := mem_Ix.1 hp
    obtain ⟨o, ho1, ho2⟩ := h3 p.1 hp1 p.2 hp2
    have h5 := pair_same (ν := ν) hd0 hD (c := c) (o := o) (u := w p) ho1
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h5
    rw [hUU p hp p hp, hVV p hp p hp, if_pos rfl, if_pos rfl, if_pos rfl]
    have u0 : U p p = 0 := by
      simp only [hU, if_true]
      have : D.om p.1 p.2 p.2 = 0 := by by_contra h; have := (h4 _ _ _ (Or.inl h)).1; omega
      rw [this]; simp
    have v0 : V p p = 0 := by
      simp only [hV, if_true]
      have : D.oq p.1 p.2 p.2 = 0 := by by_contra h; have := (h4 _ _ _ (Or.inr h)).1; omega
      rw [this]; simp
    have h6 : ((g : ℝ) + D.PP (D.a p.1 p.2) (D.a p.1 p.2) + D.YY p.1 p.2 p.2 + 32768 * (D.UU p.1 p.2 p.2 + D.VV p.1 p.2 p.2)) ≤ SS * (2 * (w p).length + o) + ts := by exact_mod_cast ho2
    have h8 : (SS : ℝ) = 1099511627776 := by norm_num [SS]
    have h7 : γ + G p p + 1 / 16777216 * (D.UU p.1 p.2 p.2 : ℝ) / 2 + 1 / 16777216 * (D.VV p.1 p.2 p.2 : ℝ) / 2 ≤ 2 * (w p).length + d + o := by
      refine le_of_mul_le_mul_right ?_ hS
      have e : G p p * SS = D.PP (D.a p.1 p.2) (D.a p.1 p.2) + D.YY p.1 p.2 p.2 := by
        simp only [hG, if_true]; exact div_mul_cancel₀ _ hS.ne'
      have e2 : γ * SS = g - (ts - d * SS) := by rw [hγ]; field_simp
      rw [add_mul, add_mul, add_mul, e, e2, add_mul, add_mul]
      rw [h8] at h6 ⊢
      linarith
    rw [u0, v0]
    have h9 := mul_le_mul_of_nonneg_right h7 (mul_nonneg (ms_nonneg (ν := ν) (w p)) (ms_nonneg (ν := ν) (w p)))
    have e3 : b p = ms ν (w p ++ [true]) := rfl
    have e4 : a p = ms ν (w p ++ [false]) := rfl
    have e5 : m p = ms ν (w p) := rfl
    rw [e3, e4, e5, mul_comm (ms ν (w p ++ [false])) (ms ν (w p ++ [true]))]
    nlinarith [h9]
  · rw [if_neg hpq, add_zero]
    have hor : (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∨ q.1 = p.1 ∧ q.2 < p.2) := by
      obtain ⟨K, i⟩ := p; obtain ⟨L, j⟩ := q
      simp only
      rcases Nat.lt_trichotomy K L with h | h | h
      · exact Or.inl (Or.inl h)
      · subst h
        have : i ≠ j := fun h => hpq (by rw [h])
        omega
      · exact Or.inr (Or.inl h)
    rcases hor with h | h
    · obtain ⟨h5, h6⟩ := two p hp q hq h
      rw [h6.1, h6.2]; refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) h5; ring
    · obtain ⟨h5, h6⟩ := two q hq p hp h
      rw [h6.1, h6.2, I2_swap (T3_swap c)]; refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) h5
      have e1 : G p q = G q p := by
        simp only [hG, Tab.PP, Tab.YY]
        congr 1; congr 1
        · push_cast; exact Finset.sum_congr rfl fun k _ => by ring
        · by_cases h7 : p.1 = q.1
          · rw [if_pos h7, if_pos h7.symm, h7]; push_cast; exact Finset.sum_congr rfl fun k _ => by ring
          · rw [if_neg h7, if_neg (Ne.symm h7)]
      have e2 : ∑ k ∈ R, U k p * U k q = ∑ k ∈ R, U k q * U k p := Finset.sum_congr rfl fun k _ => by ring
      have e3 : ∑ k ∈ R, V k p * V k q = ∑ k ∈ R, V k q * V k p := Finset.sum_congr rfl fun k _ => by ring
      rw [e1, e2, e3]; ring

end OMA.RendezvousGrid
