import W19

namespace OMA.RendezvousGrid
open Tr

/-! ### Reading trees, words and charges from numbers -/

deriving instance Lean.ToExpr for Tr

/-- Words from text: 1 for plus and 0 for minus, with a space between two words. -/
def rdW (s : String) : List (List Bool) := (s.splitOn " ").map fun w => w.toList.map (· == '1')

/-- The tree of a list of words, largest first. The fuel is the longest length. -/
def mkT : ℕ → List (List Bool) → Tr
  | 0, _ => L
  | f + 1, ws => match ws with
    | [] => L
    | [[]] => L
    | ws => N 0 (mkT f ((ws.filter fun w => w.headD true == false).map List.tail)) (mkT f ((ws.filter fun w => w.headD false == true).map List.tail))

/-- A balanced tree over the numbers of an array. -/
def mkA (a : Array ℕ) : ℕ → ℕ → ℕ → CT
  | 0, lo, _ => CT.lf (a.getD lo 0)
  | f + 1, lo, hi => if hi ≤ lo + 1 then CT.lf (a.getD lo 0) else
      let mid := (lo + hi) / 2
      CT.nd (mid - lo) (mkA a f lo mid) (mkA a f mid hi)

/-- Charges from text: entries of 24 bits, three for each charge: row, place, value. Row k holds the value times 2^(64 place).
The bits 12 to 63 of the first place are free and keep the rows apart. -/
def mkS (n seed : ℕ) (s : String) : CT :=
  let e := rdT s
  let a := (List.range (e.size / 3)).foldl (fun (a : Array ℕ) t => a.modify (e.getD (3 * t) 0) (· + (e.getD (3 * t + 2) 0) <<< (64 * e.getD (3 * t + 1) 0)))
    ((Array.range n).map fun k => 4096 * (seed + 7919 * k + 1))
  mkA a 20 0 n

/-- For every place the list of the rows with a charge there. -/
def mkL (n : ℕ) (s : String) : Array (List ℕ) :=
  let e := rdT s
  (List.range (e.size / 3)).foldr (fun t (a : Array (List ℕ)) => a.modify (e.getD (3 * t + 1) 0) (e.getD (3 * t) 0 :: ·)) (Array.replicate n [])

/-- The words of a class with their two lists. -/
def mkZ (ws : List (List Bool)) (u v : Array (List ℕ)) : List (List Bool × List ℕ × List ℕ) :=
  ws.zipIdx.map fun (w, i) => (w, u.getD i [], v.getD i [])

/-- Equality of lists of words, step by step. -/
def eqW : List Bool → List Bool → Bool
  | [], [] => true
  | a :: u, b :: v => (match a, b with | true, true => true | false, false => true | _, _ => false) && eqW u v
  | _, _ => false
def eqL : List (List Bool) → List (List Bool) → Bool
  | [], [] => true
  | a :: u, b :: v => eqW a b && eqL u v
  | _, _ => false

lemma eqW_ok : ∀ {u v : List Bool}, eqW u v = true → u = v := by
  intro u
  induction u with
  | nil => intro v h; cases v <;> simp_all [eqW]
  | cons a u ih =>
    intro v h
    cases v with
    | nil => simp [eqW] at h
    | cons b v =>
      simp only [eqW, Bool.and_eq_true] at h
      rw [ih h.2]; cases a <;> cases b <;> simp_all
lemma eqL_ok : ∀ {u v : List (List Bool)}, eqL u v = true → u = v := by
  intro u
  induction u with
  | nil => intro v h; cases v <;> simp_all [eqL]
  | cons a u ih =>
    intro v h
    cases v with
    | nil => simp [eqL] at h
    | cons b v =>
      simp only [eqL, Bool.and_eq_true] at h
      rw [ih h.2, eqW_ok h.1]

/-- All words of a list have at most T letters. -/
def lenW (T : ℕ) (l : List (List Bool)) : Bool := l.all fun w => Nat.ble w.length T
lemma lenW_ok {T : ℕ} {l : List (List Bool)} (h : lenW T l = true) : ∀ i < l.length, (l.getD i []).length ≤ T := by
  intro i hi
  have := List.all_eq_true.1 h (l.getD i []) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
  exact Nat.le_of_ble_eq_true this

lemma fst_getD (Z : List (List Bool × List ℕ × List ℕ)) (i : ℕ) : (Z.map Prod.fst).getD i [] = (Z.getD i ([], [], [])).1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Z[i]? <;> rfl

end OMA.RendezvousGrid
