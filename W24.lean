import W23

namespace OMA.RendezvousGrid

/-- With no later groups there is nothing to check. -/
lemma rowX_zero (c g o o' len : ℕ) (t : CT) (ys : List (ℕ × ℕ)) (v : List Bool) (i : ℕ) : rowX c g o 0 o' len t ys v i = true := by
  have h0 : ones 0 = 0 := by decide
  unfold rowX tst
  rw [h0]
  show Nat.beq ((_ : ℕ) &&& (9223372036854775808 * 0)) (9223372036854775808 * 0) = true
  simp

lemma getD_repl (n b : ℕ) : (List.replicate n Tr.L).getD b Tr.L = Tr.L := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl

/-- A table with one class and a single word in every group: the words of the class are the words of the table. -/
lemma single_ws {D : Dat} {n : ℕ} (hcl : D.cl = [n]) (hs : D.st = List.replicate n Tr.L) (hn : D.pw.length = n) : D.ws 0 = D.pw := by
  have e0 : D.o 0 = 0 := by simp [Dat.o]
  have em : D.m 0 = n := by simp [Dat.m, hcl]
  unfold Dat.ws
  rw [e0, em, hs]
  simp only [zero_add, getD_repl, lvs, List.map_cons, List.map_nil, List.append_nil]
  rw [← hn]
  rw [← List.map_eq_flatMap]; exact Dat.map_getD D.pw

lemma single_cs {D : Dat} {n : ℕ} (hcl : D.cl = [n]) (hs : D.st = List.replicate n Tr.L) : D.cs 0 = List.replicate n 1 := by
  have em : D.m 0 = n := by simp [Dat.m, hcl]
  unfold Dat.cs
  rw [em, hs]
  simp only [getD_repl, lvs, List.length_singleton]
  simp

/-- The words of a class, read along two lists. -/
noncomputable def zz (p : List (List Bool)) : List Tr → List (List Bool) :=
  List.rec (motive := fun _ => List Tr → List (List Bool)) (fun _ => []) (fun w _ ih s => (lvs (s.headD Tr.L)).map (w ++ ·) ++ ih s.tail) p
noncomputable def zl : List Tr → List ℕ := fun s => s.map fun t => (lvs t).length

lemma zz_eq : ∀ (p : List (List Bool)) (s : List Tr), zz p s = (List.range p.length).flatMap fun b => (lvs (s.getD b Tr.L)).map (p.getD b [] ++ ·) := by
  intro p
  induction p with
  | nil => intro s; rfl
  | cons w p ih =>
    intro s
    show (lvs (s.headD Tr.L)).map (w ++ ·) ++ zz p s.tail = _
    rw [ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    cases s <;> simp

lemma getD_part {α : Type*} (l : List α) (d : α) (o m b : ℕ) (h : b < m) : ((l.drop o).take m).getD b d = l.getD (o + b) d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt h, List.getElem?_drop]

/-- The words of a class from the parts of the two lists that belong to it. -/
lemma ws_ok {tp : Tr} {st : List Tr} {cl : List ℕ} {F : CT} {Y : ℕ → CT} {K o m : ℕ} {pwL ws : List (List Bool)} (hp : lvs tp = pwL)
    (ho : (⟨tp, st, cl, F, Y⟩ : Dat).o K = o) (hm : (⟨tp, st, cl, F, Y⟩ : Dat).m K = m) (hl : ((pwL.drop o).take m).length = m)
    (h : eqL (zz ((pwL.drop o).take m) ((st.drop o).take m)) ws = true) : (⟨tp, st, cl, F, Y⟩ : Dat).ws K = ws := by
  rw [← eqL_ok h, zz_eq, hl]
  unfold Dat.ws
  rw [ho, hm]
  refine List.flatMap_congr fun b hb => ?_
  have hb := List.mem_range.1 hb
  rw [getD_part _ _ _ _ _ hb, getD_part _ _ _ _ _ hb, ← hp]; rfl

lemma cs_ok {tp : Tr} {st : List Tr} {cl : List ℕ} {F : CT} {Y : ℕ → CT} {K o m : ℕ} {cs : List ℕ}
    (ho : (⟨tp, st, cl, F, Y⟩ : Dat).o K = o) (hm : (⟨tp, st, cl, F, Y⟩ : Dat).m K = m) (hl : ((st.drop o).take m).length = m)
    (h : ((st.drop o).take m).map (fun t => (lvs t).length) = cs) : (⟨tp, st, cl, F, Y⟩ : Dat).cs K = cs := by
  rw [← h]
  unfold Dat.cs
  rw [ho, hm]
  refine List.ext_getElem (by simp only [List.length_map, List.length_range]; exact hl.symm) fun b h1 h2 => ?_
  have hb : b < m := by simpa using h1
  have := getD_part st Tr.L o m b hb
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
  simp only [Option.getD_some] at this
  rw [this]

end OMA.RendezvousGrid
