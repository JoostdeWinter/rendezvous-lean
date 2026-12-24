import W20

namespace OMA.RendezvousGrid
open MeasureTheory Set Tr
open scoped ENNReal
open OMA.S_opg_rendezvous_on_a_line

/-- The one-direction price from a table that has one class with a single word in every group. -/
theorem dir_tab {D : Dat} {g ts T n : ℕ} {ws : List (List Bool)} {cs : List ℕ} {ys : List (ℕ × ℕ)} {t : ℝ}
    (hcl : D.cl = [n]) (hn : n ≤ 4096) (hp : D.pw = ws) (hl : ws.length = n) (hs : D.st.length = n) (hw : D.ws 0 = ws) (hcs : D.cs 0 = cs)
    (hF : D.F.ok = true) (hY : (D.Y 0).ok = true) (hg : g ≤ 2 ^ 47) (hT : T ≤ 40) (hlen : lenW T ws = true) (hys : letList T ws = ys)
    (hX : ∀ al < n, rowX 0 g n 0 0 n D.F (shl n ys) (ws.getD al []) al = true)
    (hI : ∀ i < n, rowI 0 g ts n 0 n cs D.F (D.Y 0) ys (ws.getD i []) i (blk cs i) = true)
    (h0 : ts < g) (ht : t ≤ ts / SS) (ht0 : 0 ≤ t) (ht2 : t ≤ 17 / 2) : Dir (ENNReal.ofReal t) := by
  have hSS : (0 : ℝ) < SS := by norm_num [SS]
  have e0 : D.o 0 = 0 := by simp [Dat.o]
  have em : D.m 0 = n := by simp [Dat.m, hcl]
  have ec : D.cl.length = 1 := by simp [hcl]
  have hw0 := lenW_ok hlen
  refine dir_of_step (η := ((g : ℝ) - ts) / SS) (div_pos (sub_pos.2 (by exact_mod_cast h0)) hSS) ht0 fun d hd0 hd hD ν hν => ?_
  have hb := Dat.bound (D := D) (c := 0) (g := g) (ts := ts) (T := T) (T' := T) (by rw [hp, hl, hs]) (by rw [hcl, hp, hl]; simp) (by rw [hp, hl]; exact hn)
    hF (fun K hK => by obtain rfl : K = 0 := by omega
                       exact hY) (by norm_num) hg hT hT (by rw [hp]; exact hw0)
    (fun K hK => by obtain rfl : K = 0 := by omega
                    rw [hw]; exact ⟨by omega, hw0⟩)
    (fun K hK al hal => by
      obtain rfl : K = 0 := by omega
      rw [em] at hal
      have := hX al hal
      rw [e0, em, hp, hl, hys, zero_add, zero_add, Nat.sub_self]; exact this)
    (fun K hK i hi => by
      obtain rfl : K = 0 := by omega
      rw [hw] at hi
      have := hI i (by omega)
      rw [e0, em, hw, hl, hys, hcs]; exact this)
    hd0 (hd.trans ht) (hd.trans ht2) hD ν
  simp only [T3_zero] at hb
  refine le_trans (le_of_eq ?_) hb
  congr 1; field_simp; ring

/-- Everything that is checked for one class. -/
structure ClassOK (D : Dat) (H : Chg) (g ts T T' K : ℕ) : Prop where
  hY : (D.Y K).ok = true
  hw : (D.ws K).length ≤ 4096 ∧ ∀ i < (D.ws K).length, ((D.ws K).getD i []).length + 1 ≤ T'
  hcU : Cols (D.ws K).length (H.U K) (H.cU K)
  hcV : Cols (D.ws K).length (H.V K) (H.cV K)
  hX : ∀ al < D.m K, rowX 2 g (D.o K + D.m K) (D.pw.length - (D.o K + D.m K)) (D.o K) (D.m K) D.F
      (shl (D.o K + D.m K) (letList T D.pw)) (D.pw.getD (D.o K + al) []) al = true
  hI : ∀ i < (D.ws K).length, rowC 2 g ts (D.ws K).length (D.o K) (D.m K) (D.cs K) D.F (D.Y K) (H.U K) (H.V K) (H.cU K) (H.cV K)
      (letList T' ((D.ws K).map (· ++ [false]))) (letList T' ((D.ws K).map (· ++ [true]))) ((D.ws K).getD i []) i (blk (D.cs K) i) (H.lU K i) (H.lV K i) = true

theorem class_ok {tp : Tr} {st : List Tr} {cl : List ℕ} {F : CT} {Y : ℕ → CT} {H : Chg} {K g ts T T' n o m r e s : ℕ} {cs : List ℕ} {Z : List (List Bool × List ℕ × List ℕ)}
    {yF yT yP : List (ℕ × ℕ)} {pwL : List (List Bool)} {YK UK VK : CT} {cUK cVK : ℕ}
    (hw : (⟨tp, st, cl, CT.lf 0, fun _ => CT.lf 0⟩ : Dat).ws K = Z.map Prod.fst) (ho : (⟨tp, st, cl, CT.lf 0, fun _ => CT.lf 0⟩ : Dat).o K = o)
    (hm : (⟨tp, st, cl, CT.lf 0, fun _ => CT.lf 0⟩ : Dat).m K = m) (hb : (⟨tp, st, cl, CT.lf 0, fun _ => CT.lf 0⟩ : Dat).cs K = cs)
    (hn : (Z.map Prod.fst).length = n) (hn4 : n ≤ 4096) (hf : letList T' ((Z.map Prod.fst).map (· ++ [false])) = yF) (ht : letList T' ((Z.map Prod.fst).map (· ++ [true])) = yT)
    (hy : YK.ok = true) (hu : Cols n UK cUK) (hv : Cols n VK cVK) (hl : lenW (T' - 1) (Z.map Prod.fst) = true) (hT' : 0 < T')
    (hp : lvs tp = pwL) (hr : pwL.length = r) (hyP : letList T pwL = yP)
    (eY : Y K = YK) (eU : H.U K = UK) (eV : H.V K = VK) (ecU : H.cU K = cUK) (ecV : H.cV K = cVK)
    (elU : ∀ i, H.lU K i = (Z.getD i ([], [], [])).2.1) (elV : ∀ i, H.lV K i = (Z.getD i ([], [], [])).2.2) (he : o + m = e) (hs : r - e = s)
    (hx : ∀ i < m, rowX 2 g e s o m F (shl e yP) (pwL.getD (o + i) []) i = true)
    (hi : ∀ i < n, rowC 2 g ts n o m cs F YK UK VK cUK cVK yF yT (Z.getD i ([], [], [])).1 i (blk cs i) (Z.getD i ([], [], [])).2.1 (Z.getD i ([], [], [])).2.2 = true) :
    ClassOK ⟨tp, st, cl, F, Y⟩ H g ts T T' K := by
  have hw' : (⟨tp, st, cl, F, Y⟩ : Dat).ws K = Z.map Prod.fst := hw
  have ho' : (⟨tp, st, cl, F, Y⟩ : Dat).o K = o := ho
  have hm' : (⟨tp, st, cl, F, Y⟩ : Dat).m K = m := hm
  have hb' : (⟨tp, st, cl, F, Y⟩ : Dat).cs K = cs := hb
  have hp' : (⟨tp, st, cl, F, Y⟩ : Dat).pw = pwL := hp
  constructor
  · show (Y K).ok = true; rw [eY]; exact hy
  · rw [hw', hn]; refine ⟨hn4, fun i h => ?_⟩
    have := lenW_ok hl i (by omega); omega
  · rw [hw', hn, eU, ecU]; exact hu
  · rw [hw', hn, eV, ecV]; exact hv
  · rw [ho', hm', hp', hr, hyP, he, hs]; exact hx
  · rw [hw', ho', hm', hb', hn, hf, ht, eU, eV, ecU, ecV]
    show ∀ i < n, rowC 2 g ts n o m cs F (Y K) _ _ _ _ _ _ _ _ _ _ _ = true
    rw [eY]; intro i h
    rw [elU, elV, fst_getD]; exact hi i h

/-- The bound for the whole game from the checks of all classes and the one-direction price. -/
theorem value_of_classes {D : Dat} {H : Chg} {g ts T T' : ℕ} {d : ℝ} (h1 : D.pw.length = D.st.length) (h2 : D.cl.sum = D.pw.length) (hr : D.pw.length ≤ 4096)
    (hF : D.F.ok = true) (hg : g ≤ 2 ^ 47) (hT : T ≤ 40) (hT' : T' ≤ 40) (hw : lenW T D.pw = true) (h : ∀ K < D.cl.length, ClassOK D H g ts T T' K)
    (hd0 : 0 ≤ d) (hd1 : d ≤ ts / SS) (hd2 : d ≤ 17 / 2) (hD : Dir (ENNReal.ofReal d)) (hb : 13 < (g : ℝ) / SS - (ts / SS - d)) :
    ENNReal.ofReal ((4 + ((g : ℝ) / SS - (ts / SS - d))) / 4) ≤ rendezvousValue ∧ ¬ rendezvousValue = 17 / 4 := by
  have key := route_of_walks (b := (g : ℝ) / SS - (ts / SS - d)) (by linarith) fun ν hν =>
    Dat.boundC (D := D) (H := H) (c := 2) h1 h2 hr hF (fun K hK => (h K hK).hY) le_rfl hg hT hT' (lenW_ok hw) (fun K hK => (h K hK).hw)
      (fun K hK => (h K hK).hcU) (fun K hK => (h K hK).hcV) (fun K hK => (h K hK).hX) (fun K hK => (h K hK).hI) hd0 hd1 hd2 hD ν
  exact ⟨key, not_exact hb key⟩

end OMA.RendezvousGrid
