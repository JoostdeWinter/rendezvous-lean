import W12

namespace OMA.RendezvousGrid
open MeasureTheory Set Tr
open scoped ENNReal

/-! ### From the row checks to the bound -/

/-- Puts the trees of a list in the place of the leaves, the largest leaf first. -/
def gr : Tr → List Tr → Tr × List Tr
  | L, [] => (L, [])
  | L, s :: st => (s, st)
  | N a l r, st => (N a (gr l (gr r st).2).1 (gr r st).1, (gr l (gr r st).2).2)

lemma gr_lvs : ∀ (t : Tr) (st : List Tr), (lvs t).length ≤ st.length →
    (gr t st).2 = st.drop (lvs t).length ∧ lvs (gr t st).1 = (List.range (lvs t).length).flatMap fun b => (lvs (st.getD b L)).map ((lvs t).getD b [] ++ ·) := by
  intro t
  induction t with
  | L =>
    intro st h
    rcases st with _ | ⟨s, st⟩
    · simp [lvs] at h
    · simp [gr, lvs]
  | N a l r hl hr =>
    intro st h
    have hlen : (lvs (N a l r)).length = (lvs r).length + (lvs l).length := by simp [lvs]
    rw [hlen] at h ⊢
    obtain ⟨r1, r2⟩ := hr st (by omega)
    obtain ⟨l1, l2⟩ := hl (st.drop (lvs r).length) (by simp; omega)
    simp only [gr]
    rw [r1]
    refine ⟨by rw [l1, List.drop_drop], ?_⟩
    have e : lvs (N a (gr l (st.drop (lvs r).length)).1 (gr r st).1) = (lvs (gr r st).1).map (true :: ·) ++ (lvs (gr l (st.drop (lvs r).length)).1).map (false :: ·) := rfl
    rw [e, r2, l2, List.range_add, List.flatMap_append, List.flatMap_map, List.map_flatMap, List.map_flatMap]
    congr 1
    · refine List.flatMap_congr fun b hb => ?_
      have hb' := List.mem_range.1 hb
      have : (lvs (N a l r)).getD b [] = true :: (lvs r).getD b [] := by
        simp only [lvs, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simpa using hb'), List.getElem?_map, List.getElem?_eq_getElem hb']; rfl
      rw [this, List.map_map]; rfl
    · refine List.flatMap_congr fun b hb => ?_
      have hb' := List.mem_range.1 hb
      have : (lvs (N a l r)).getD ((lvs r).length + b) [] = false :: (lvs l).getD b [] := by
        simp only [lvs, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hb']; rfl
      have h2 : (st.drop (lvs r).length).getD b L = st.getD ((lvs r).length + b) L := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [this, List.map_map, h2]; rfl

lemma range_blocks {β : Type*} (f : ℕ → List β) : ∀ (cl : List ℕ), (List.range cl.sum).flatMap f =
    (List.range cl.length).flatMap fun K => (List.range (cl.getD K 0)).flatMap fun b => f ((cl.take K).sum + b) := by
  intro cl
  induction cl generalizing f with
  | nil => simp
  | cons c cl ih =>
    rw [List.sum_cons, List.range_add, List.flatMap_append, List.flatMap_map, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    congr 1
    · simp
    · refine List.flatMap_congr fun K _ => ?_
      simp only [List.getD_cons_succ, List.take_succ_cons, List.sum_cons, Nat.succ_eq_add_one]
      exact List.flatMap_congr fun b _ => by rw [Nat.add_assoc]

/-- The data of a table: the tree of the main groups, the tree inside every main group, the number of main groups in each class, and the factors. -/
structure Dat where
  tp : Tr
  st : List Tr
  cl : List ℕ
  F : CT
  Y : ℕ → CT

namespace Dat
variable (D : Dat)

def pw : List (List Bool) := lvs D.tp
def o (K : ℕ) : ℕ := (D.cl.take K).sum
def m (K : ℕ) : ℕ := D.cl.getD K 0
def ws (K : ℕ) : List (List Bool) := (List.range (D.m K)).flatMap fun b => (lvs (D.st.getD (D.o K + b) L)).map (D.pw.getD (D.o K + b) [] ++ ·)
def cs (K : ℕ) : List ℕ := (List.range (D.m K)).map fun b => (lvs (D.st.getD (D.o K + b) L)).length

def tab : Tab where
  N := D.cl.length
  n := fun K => (D.ws K).length
  w := fun K i => (D.ws K).getD i []
  a := fun K i => D.o K + blk (D.cs K) i
  r := D.pw.length
  F := ent D.F
  y := fun K => (D.ws K).length
  Y := fun K => ent (D.Y K)
  om := fun _ _ _ => 0
  oq := fun _ _ _ => 0

variable {D}

lemma map_getD (l : List (List Bool)) : (List.range l.length).map (fun i => l.getD i []) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

lemma app_getD (p : List Bool) (l : List (List Bool)) {j : ℕ} (h : j < l.length) : (l.map (p ++ ·)).getD j [] = p ++ l.getD j [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]; rfl

lemma cs_sum (K : ℕ) : (D.cs K).sum = (D.ws K).length := by
  simp [cs, ws, List.length_flatMap]

lemma cs_len (K : ℕ) : (D.cs K).length = D.m K := by simp [cs]

lemma blocks (f : ℕ → List (List Bool)) : ∀ (k : ℕ) (i : ℕ), i < ((List.range k).flatMap f).length →
    ∃ j, blk ((List.range k).map fun b => (f b).length) i < k ∧ j < (f (blk ((List.range k).map fun b => (f b).length) i)).length ∧
      ((List.range k).flatMap f).getD i [] = (f (blk ((List.range k).map fun b => (f b).length) i)).getD j [] := by
  intro k
  induction k generalizing f with
  | zero => intro i h; simp at h
  | succ k ih =>
    intro i h
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.length_append] at h
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.map_cons, List.map_map]
    simp only [blk]
    split_ifs with h1
    · refine ⟨i, by omega, h1, ?_⟩
      simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left h1]
    · obtain ⟨j, j1, j2, j3⟩ := ih (fun b => f (b + 1)) (i - (f 0).length) (by simp only [Nat.succ_eq_add_one] at h; omega)
      refine ⟨j, by simpa [Function.comp_def] using j1, by simpa [Function.comp_def] using j2, ?_⟩
      simp only [List.getD_eq_getElem?_getD] at j3 ⊢
      rw [List.getElem?_append_right (by omega)]; exact j3

/-- A word of a class starts with the word of its main group. -/
lemma word_split {K i : ℕ} (h : i < (D.ws K).length) : blk (D.cs K) i < D.m K ∧ ∃ s, (D.ws K).getD i [] = D.pw.getD (D.o K + blk (D.cs K) i) [] ++ s := by
  obtain ⟨j, j1, j2, j3⟩ := blocks (fun b => (lvs (D.st.getD (D.o K + b) L)).map (D.pw.getD (D.o K + b) [] ++ ·)) (D.m K) i h
  have e : (List.range (D.m K)).map (fun b => ((lvs (D.st.getD (D.o K + b) L)).map (D.pw.getD (D.o K + b) [] ++ ·)).length) = D.cs K := by simp [cs]
  rw [e] at j1 j2 j3
  refine ⟨j1, (lvs (D.st.getD (D.o K + blk (D.cs K) i) L)).getD j [], ?_⟩
  unfold ws; rw [j3]
  rw [List.length_map] at j2
  exact app_getD _ _ j2

lemma ext_left (p s : List Bool) : ∀ w : W, ext (p ++ s) w → ext p w := by
  induction p with
  | nil => intro w _; trivial
  | cons a p ih => intro w h; exact ⟨h.1, ih _ h.2⟩

lemma o_mono {K L : ℕ} (h : K < L) (hL : L ≤ D.cl.length) : D.o K + D.m K ≤ D.o L := by
  have : D.o (K + 1) = D.o K + D.m K := by
    unfold o m
    rw [List.take_add_one, List.sum_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp
  rw [← this]
  have mono : ∀ d, D.o (K + 1) ≤ D.o (K + 1 + d) := fun d => by
    induction d with
    | zero => exact le_rfl
    | succ d ih => refine ih.trans ?_; unfold o; rw [← Nat.add_assoc, List.take_add_one (i := K + 1 + d), List.sum_append]; omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show K + 1 ≤ L from h)
  exact mono d

lemma o_top : D.o D.cl.length = D.cl.sum := by unfold o; rw [List.take_length]

theorem cover (h1 : D.pw.length = D.st.length) (h2 : D.cl.sum = D.pw.length) : Cover (gr D.tp D.st).1 D.tab.N D.tab.n D.tab.w := by
  obtain ⟨_, h⟩ := gr_lvs D.tp D.st (by rw [← h1]; exact le_rfl)
  unfold Cover
  rw [h]
  show (List.range D.pw.length).flatMap _ = _
  rw [← h2, range_blocks]
  refine List.flatMap_congr fun K _ => ?_
  exact (map_getD (D.ws K)).symm

/-- The table bound. The hypotheses are the checks of the rows. -/
theorem bound {c g ts T T' : ℕ} (h1 : D.pw.length = D.st.length) (h2 : D.cl.sum = D.pw.length) (hr : D.pw.length ≤ 4096)
    (hF : D.F.ok = true) (hY : ∀ K < D.cl.length, (D.Y K).ok = true) (hc : c ≤ 2) (hg : g ≤ 2 ^ 47) (hT : T ≤ 40) (hT' : T' ≤ 40)
    (hw : ∀ i < D.pw.length, (D.pw.getD i []).length ≤ T) (hw' : ∀ K < D.cl.length, (D.ws K).length ≤ 4096 ∧ ∀ i < (D.ws K).length, ((D.ws K).getD i []).length ≤ T')
    (hX : ∀ K < D.cl.length, ∀ al < D.m K, rowX c g (D.o K + D.m K) (D.pw.length - (D.o K + D.m K)) (D.o K) (D.m K) D.F
      (shl (D.o K + D.m K) (letList T D.pw)) (D.pw.getD (D.o K + al) []) al = true)
    (hI : ∀ K < D.cl.length, ∀ i < (D.ws K).length, rowI c g ts (D.ws K).length (D.o K) (D.m K) (D.cs K) D.F (D.Y K) (letList T' (D.ws K))
      ((D.ws K).getD i []) i (blk (D.cs K) i) = true)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ ts / SS) (hd2 : d ≤ 17 / 2) (hD : Dir (ENNReal.ofReal d)) (ν : Measure W) [IsProbabilityMeasure ν] :
    ENNReal.ofReal (g / SS - (ts / SS - d)) ≤ ∫⁻ z, T3 c z.1 z.2 ∂(ν.prod ν) := by
  have hcov := D.cover h1 h2
  have hS : (SS : ℤ) = 1099511627776 := by norm_num [SS]
  have hS' : SS = 1099511627776 := rfl
  have top : ∀ K < D.cl.length, D.o K + D.m K ≤ D.pw.length := fun K hK => by
    rw [← h2, ← o_top]; exact o_mono hK le_rfl
  have pr := lvs_lex D.tp
  have pr2 := lvs_lex (gr D.tp D.st).1
  rw [hcov, List.pairwise_flatMap] at pr2
  refine Tab.bound (D := D.tab) hcov ?_ ?_ ?_ ?_ hd0 hd1 hd2 hD ν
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
    obtain ⟨w1, w2⟩ := hw' K hK'
    have h3 := (rowI_ok (cs_sum K) (cs_len K) (hij.trans hj') w1 (top K hK') hr hF (hY K hK') (letList_lets T' (D.ws K)) (by rw [letList_length]; exact hT') hc hg
      (hI K hK' i (hij.trans hj'))).1 j hij hj'
    rw [letList_length] at h3
    refine ⟨runW T' ((D.ws K).getD i []) ((D.ws K).getD j []) 1 c 1 0, fun x y hx hy => ?_, ?_⟩
    · have hlex : Lex ((D.ws K).getD j []) ((D.ws K).getD i []) := by
        have := pr2.1 K (List.mem_range.2 hK)
        rw [List.pairwise_map] at this
        have := List.pairwise_iff_getElem.1 this i j (by rw [List.length_range]; exact hij.trans hj') (by rw [List.length_range]; exact hj') hij
        rw [List.getElem_range, List.getElem_range] at this; exact this
      exact runW_le hlex (w2 j hj') (w2 i (hij.trans hj')) x y (ext_left _ _ _ hx) (ext_left _ _ _ hy)
    · have u0 : D.tab.UU K i j = 0 := by simp [Tab.UU, tab]
      have v0 : D.tab.VV K i j = 0 := by simp [Tab.VV, tab]
      rw [u0, v0, hS]
      simp only [tab, Tab.PP, Tab.YY, Nat.cast_zero, mul_zero, add_zero, ite_self] at h3 ⊢
      exact h3
  · intro K hK i hi
    have hK' : K < D.cl.length := hK
    have hi' : i < (D.ws K).length := hi
    obtain ⟨w1, w2⟩ := hw' K hK'
    have h3 := (rowI_ok (cs_sum K) (cs_len K) hi' w1 (top K hK') hr hF (hY K hK') (letList_lets T' (D.ws K)) (by rw [letList_length]; exact hT') hc hg
      (hI K hK' i hi')).2
    refine ⟨R ((D.ws K).getD i []) ((D.ws K).getD i []) 0 c, fun x y hx hy => ?_, ?_⟩
    · have := R_le _ _ 0 c x y hx hy
      refine this.trans (le_of_eq ?_)
      unfold Rm OT; simp
    · have u0 : D.tab.UU K i i = 0 := by simp [Tab.UU, tab]
      have v0 : D.tab.VV K i i = 0 := by simp [Tab.VV, tab]
      rw [u0, v0, hS]
      simp only [tab, Tab.PP, Tab.YY, Nat.cast_zero, mul_zero, add_zero] at h3 ⊢
      push_cast at h3 ⊢
      exact h3
  · intro K i j h; rcases h with h | h <;> exact absurd rfl h

end Dat
end OMA.RendezvousGrid
