import W17

namespace OMA.RendezvousGrid
open MeasureTheory Set Tr
open scoped ENNReal

/-- The charges of all classes: the numbers themselves, the sums of their columns, and for every place the list of the charges in it. -/
structure Chg where
  U : ℕ → CT
  V : ℕ → CT
  cU : ℕ → ℕ
  cV : ℕ → ℕ
  lU : ℕ → ℕ → List ℕ
  lV : ℕ → ℕ → List ℕ

namespace Dat
variable (D : Dat) (H : Chg)

/-- The table with charges. -/
noncomputable def tabC : Tab where
  N := D.cl.length
  n := fun K => (D.ws K).length
  w := fun K i => (D.ws K).getD i []
  a := fun K i => D.o K + blk (D.cs K) i
  r := D.pw.length
  F := ent D.F
  y := fun K => (D.ws K).length
  Y := fun K => ent (D.Y K)
  om := fun K i j => if j < (D.ws K).length then chU (H.U K) i j else 0
  oq := fun K i j => if j < (D.ws K).length then chV (H.V K) i j else 0

variable {D H}

lemma map_snoc (l : List (List Bool)) (q : Bool) {i : ℕ} (h : i < l.length) : (l.map (· ++ [q])).getD i [] = l.getD i [] ++ [q] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]; rfl

lemma lets_snoc (T : ℕ) (l : List (List Bool)) (q : Bool) : Lets l.length (letList T (l.map (· ++ [q]))) fun j => l.getD j [] ++ [q] := by
  have h := letList_lets T (l.map (· ++ [q]))
  rw [List.length_map] at h
  intro t ht
  obtain ⟨h1, h2⟩ := h t ht
  exact ⟨h1.trans (vc_congr fun i hi => by beta_reduce; rw [map_snoc l q hi]), h2.trans (vc_congr fun i hi => by beta_reduce; rw [map_snoc l q hi])⟩

/-- The table bound with charges. The hypotheses are the checks of the rows. -/
theorem boundC {c g ts T T' : ℕ} (h1 : D.pw.length = D.st.length) (h2 : D.cl.sum = D.pw.length) (hr : D.pw.length ≤ 4096)
    (hF : D.F.ok = true) (hY : ∀ K < D.cl.length, (D.Y K).ok = true) (hc : c ≤ 2) (hg : g ≤ 2 ^ 47) (hT : T ≤ 40) (hT' : T' ≤ 40)
    (hw : ∀ i < D.pw.length, (D.pw.getD i []).length ≤ T) (hw' : ∀ K < D.cl.length, (D.ws K).length ≤ 4096 ∧ ∀ i < (D.ws K).length, ((D.ws K).getD i []).length + 1 ≤ T')
    (hcU : ∀ K < D.cl.length, Cols (D.ws K).length (H.U K) (H.cU K)) (hcV : ∀ K < D.cl.length, Cols (D.ws K).length (H.V K) (H.cV K))
    (hX : ∀ K < D.cl.length, ∀ al < D.m K, rowX c g (D.o K + D.m K) (D.pw.length - (D.o K + D.m K)) (D.o K) (D.m K) D.F
      (shl (D.o K + D.m K) (letList T D.pw)) (D.pw.getD (D.o K + al) []) al = true)
    (hI : ∀ K < D.cl.length, ∀ i < (D.ws K).length, rowC c g ts (D.ws K).length (D.o K) (D.m K) (D.cs K) D.F (D.Y K) (H.U K) (H.V K) (H.cU K) (H.cV K)
      (letList T' ((D.ws K).map (· ++ [false]))) (letList T' ((D.ws K).map (· ++ [true]))) ((D.ws K).getD i []) i (blk (D.cs K) i) (H.lU K i) (H.lV K i) = true)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ ts / SS) (hd2 : d ≤ 17 / 2) (hD : Dir (ENNReal.ofReal d)) (ν : Measure W) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (g / SS - (ts / SS - d)) ≤ ∫⁻ z, T3 c z.1 z.2 ∂(ν.prod ν) := by
  have hcov : Cover (gr D.tp D.st).1 (D.tabC H).N (D.tabC H).n (D.tabC H).w := D.cover h1 h2
  have hS : (SS : ℤ) = 1099511627776 := by norm_num [SS]
  have top : ∀ K < D.cl.length, D.o K + D.m K ≤ D.pw.length := fun K hK => by
    rw [← h2, ← o_top]; exact o_mono hK le_rfl
  have pr := lvs_lex D.tp
  have pr2 := lvs_lex (gr D.tp D.st).1
  rw [hcov, List.pairwise_flatMap] at pr2
  have row : ∀ K (hK : K < D.cl.length) i (hi : i < (D.ws K).length), _ := fun K hK i hi =>
    rowC_ok (T := T') (cs_sum K) (cs_len K) hi (hw' K hK).1 (top K hK) hr hF (hY K hK) (hcU K hK) (hcV K hK) (lets_snoc T' (D.ws K) false) (lets_snoc T' (D.ws K) true)
      (letList_length _ _) (letList_length _ _) hT' hc hg (hI K hK i hi)
  refine Tab.bound (D := D.tabC H) hcov ?_ ?_ ?_ ?_ hd0 hd1 hd2 hD ν
  · intro K L hKL hL i hi j hj
    obtain ⟨a1, s1, e1⟩ := D.word_split hi
    obtain ⟨a2, s2, e2⟩ := D.word_split hj
    have hK : K < D.cl.length := lt_trans hKL hL
    have q1 := top K hK
    have q2 := top L hL
    have q3 := o_mono hKL (le_of_lt hL)
    set a := D.o K + blk (D.cs K) i with ha
    set b := D.o L + blk (D.cs L) j with hb
    set o1 := D.o K + D.m K with ho1
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show o1 ≤ b by omega)
    have hU : Lets (D.pw.length - o1) (shl o1 (letList T D.pw)) fun i => D.pw.getD (o1 + i) [] :=
      shl_lets (by rw [Nat.add_sub_cancel' q1]; exact letList_lets T D.pw)
    have hlen : (shl o1 (letList T D.pw)).length = T := by simp [shl, letList_length]
    have h3 := rowX_ok (r := D.pw.length) a1 (by omega) hr (by omega) hF hU (by omega) hc (by omega) (hX K hK _ a1) x (by omega)
    rw [hlen, ← hx] at h3
    refine ⟨runW T (D.pw.getD a []) (D.pw.getD b []) 1 c 1 0, fun x y hx hy => ?_, by rw [hS]; exact h3⟩
    have hlex : Lex (D.pw.getD b []) (D.pw.getD a []) := by
      have := List.pairwise_iff_getElem.1 pr a b (show a < D.pw.length by omega) (show b < D.pw.length by omega) (by omega)
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (show a < D.pw.length by omega), List.getElem?_eq_getElem (show b < D.pw.length by omega)]
      exact this
    refine runW_le hlex (hw b (by omega)) (hw a (by omega)) x y ?_ ?_
    · have hx' : ext ((D.ws K).getD i []) x := hx
      rw [e1] at hx'; exact ext_left _ _ _ hx'
    · have hy' : ext ((D.ws L).getD j []) y := hy
      rw [e2] at hy'; exact ext_left _ _ _ hy'
  · intro K hK i j hij hj p q
    have hK' : K < D.cl.length := hK
    have hj' : j < (D.ws K).length := hj
    have hi' : i < (D.ws K).length := hij.trans hj'
    obtain ⟨_, w2⟩ := hw' K hK'
    have h3 := (row K hK' i hi').1 j hij hj' p q
    refine ⟨runW T' ((D.ws K).getD i [] ++ [p]) ((D.ws K).getD j [] ++ [q]) 1 c 1 0, fun x y hx hy => ?_, ?_⟩
    · have hlex : Lex ((D.ws K).getD j []) ((D.ws K).getD i []) := by
        have := pr2.1 K (List.mem_range.2 hK)
        rw [List.pairwise_map] at this
        have := List.pairwise_iff_getElem.1 this i j (by rw [List.length_range]; exact hi') (by rw [List.length_range]; exact hj') hij
        rw [List.getElem_range, List.getElem_range] at this; exact this
      have l1 := w2 i hi'; have l2 := w2 j hj'
      exact runW_le (hlex.snoc [q] [p]) (by rw [List.length_append]; exact l2) (by rw [List.length_append]; exact l1) x y hx hy
    · have u1 : (D.tabC H).UU K i j = ∑ k ∈ Finset.range (D.ws K).length, chU (H.U K) k i * chU (H.U K) k j := by
        simp only [Tab.UU, tabC, if_pos hi', if_pos hj']
      have v1 : (D.tabC H).VV K i j = ∑ k ∈ Finset.range (D.ws K).length, chV (H.V K) i k * chV (H.V K) j k :=
        Finset.sum_congr rfl fun k hk => by have := Finset.mem_range.1 hk; simp only [tabC] at this ⊢; rw [if_pos this, if_pos this]
      have o1 : (D.tabC H).om K i j = chU (H.U K) i j := if_pos hj'
      have o2 : (D.tabC H).oq K i j = chV (H.V K) i j := if_pos hj'
      rw [u1, v1, o1, o2, hS]
      exact h3
  · intro K hK i hi
    have hK' : K < D.cl.length := hK
    have hi' : i < (D.ws K).length := hi
    have h3 := (row K hK' i hi').2
    refine ⟨R ((D.ws K).getD i []) ((D.ws K).getD i []) 0 c, fun x y hx hy => ?_, ?_⟩
    · have := R_le _ _ 0 c x y hx hy
      refine this.trans (le_of_eq ?_)
      unfold Rm OT; simp
    · have u1 : (D.tabC H).UU K i i = ∑ k ∈ Finset.range (D.ws K).length, chU (H.U K) k i * chU (H.U K) k i := by
        simp only [Tab.UU, tabC, if_pos hi']
      have v1 : (D.tabC H).VV K i i = ∑ k ∈ Finset.range (D.ws K).length, chV (H.V K) i k * chV (H.V K) i k :=
        Finset.sum_congr rfl fun k hk => by have := Finset.mem_range.1 hk; simp only [tabC] at this ⊢; rw [if_pos this]
      rw [u1, v1, hS]
      have e : ((2 * ((D.ws K).getD i []).length + R ((D.ws K).getD i []) ((D.ws K).getD i []) 0 c : ℕ) : ℤ) =
          2 * (((D.ws K).getD i []).length : ℤ) + (R ((D.ws K).getD i []) ((D.ws K).getD i []) 0 c : ℤ) := by push_cast; ring
      rw [e] at h3; exact h3
  · intro K i j h
    show i < j ∧ j < (D.ws K).length
    simp only [tabC] at h
    by_cases hj : j < (D.ws K).length
    · rw [if_pos hj, if_pos hj] at h
      refine ⟨?_, hj⟩
      by_contra hlt
      unfold chU chV at h; rw [if_neg hlt, if_neg hlt] at h; simp at h
    · rw [if_neg hj, if_neg hj] at h; simp at h

end Dat
end OMA.RendezvousGrid
