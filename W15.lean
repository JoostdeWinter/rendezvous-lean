import W14
import Mathlib.Tactic.Eval

namespace OMA.RendezvousGrid

/-! ### Reading the data and checking many rows -/

deriving instance Lean.ToExpr for CT

/-- A word from its length and its code. -/
def dw : ℕ → ℕ → List Bool
  | 0, _ => []
  | l + 1, x => Nat.beq (Nat.mod (Nat.div x (Nat.pow 2 l)) 2) 1 :: dw l x

/-- A word from one number: the length times 2^32 plus the code. -/
def dc (x : ℕ) : List Bool := dw (Nat.div x 4294967296) (Nat.mod x 4294967296)

/-! The next four functions are used only while a file is read. They produce plain numbers. -/

def b64 (c : Char) : ℕ :=
  let n := c.toNat
  if n ≥ 97 then n - 71 else if n ≥ 65 then n - 65 else if n ≥ 48 then n + 4 else if n = 43 then 62 else 63

/-- Entries of 24 bits from text, four letters for each entry. -/
def rdT (s : String) : Array ℕ := Id.run do
  let mut out := #[]
  let mut a := 0
  let mut k := 0
  for c in s.toList do
    a := a * 64 + b64 c
    k := k + 1
    if k = 4 then
      out := out.push a
      a := 0
      k := 0
  return out

def pkA (a : Array ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => a.getD lo 0
  | f + 1, lo, hi => if hi ≤ lo then 0 else if hi = lo + 1 then a.getD lo 0 else
      let mid := (lo + hi) / 2
      pkA a f lo mid + (pkA a f mid hi) <<< (64 * (mid - lo))

/-- Filling for the places above the diagonal, which play no part. Distinct values keep the numbers apart. -/
def fill (k : ℕ) : ℕ := pkA ((Array.range k).map fun i => (k * 7919 + i * 104729 + 12345) % 16777216) 20 0 k

/-- Column lo from its entries on and below the diagonal. -/
def mk1 (r : ℕ) (a : Array ℕ) (base lo : ℕ) : ℕ :=
  let s := lo * r - lo * (lo - 1) / 2 - base
  (pkA a 20 s (s + (r - lo))) <<< (64 * lo) + fill lo

/-- The columns lo, …, hi - 1 of a triangular factor with r rows. Column k holds the entries of the rows k, …, r - 1. -/
def mkC (r : ℕ) (a : Array ℕ) (base : ℕ) : ℕ → ℕ → ℕ → CT
  | 0, lo, _ => CT.lf (mk1 r a base lo)
  | f + 1, lo, hi => if hi ≤ lo + 1 then mkC r a base 0 lo hi else
      let mid := (lo + hi) / 2
      CT.nd (mid - lo) (mkC r a base f lo mid) (mkC r a base f mid hi)

noncomputable def rows (c g ts n oK mK : ℕ) (cs : List ℕ) (tP tY : CT) (ys : List (ℕ × ℕ)) : List (List Bool) → ℕ → Bool
  | [], _ => true
  | v :: vs, i => rowI c g ts n oK mK cs tP tY ys v i (blk cs i) && rows c g ts n oK mK cs tP tY ys vs (Nat.add i 1)

lemma rows_ok {c g ts n oK mK : ℕ} {cs : List ℕ} {tP tY : CT} {ys : List (ℕ × ℕ)} : ∀ (vs : List (List Bool)) (i : ℕ),
    rows c g ts n oK mK cs tP tY ys vs i = true → ∀ j < vs.length, rowI c g ts n oK mK cs tP tY ys (vs.getD j []) (i + j) (blk cs (i + j)) = true := by
  intro vs
  induction vs with
  | nil => intro i _ j h; simp at h
  | cons v vs ih =>
    intro i h j hj
    simp only [rows, Bool.and_eq_true] at h
    obtain _ | j := j
    · exact h.1
    · have := ih _ h.2 j (by simpa using hj)
      rw [show i + (j + 1) = Nat.add i 1 + j by show _ = i + 1 + j; ring]; exact this

theorem rows_part {c g ts n oK mK i0 k : ℕ} {cs : List ℕ} {tP tY : CT} {ys : List (ℕ × ℕ)} {ws : List (List Bool)}
    (h : rows c g ts n oK mK cs tP tY ys ((ws.drop i0).take k) i0 = true) :
    ∀ i, i0 ≤ i → i < i0 + k → i < ws.length → rowI c g ts n oK mK cs tP tY ys (ws.getD i []) i (blk cs i) = true := by
  intro i h1 h2 h3
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have := rows_ok _ _ h j (by simp; omega)
  have e : ((ws.drop i0).take k).getD j [] = ws.getD (i0 + j) [] := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  rwa [e] at this

noncomputable def rowsX (c g o L o' len : ℕ) (t : CT) (ys : List (ℕ × ℕ)) : List (List Bool) → ℕ → Bool
  | [], _ => true
  | v :: vs, i => rowX c g o L o' len t ys v i && rowsX c g o L o' len t ys vs (Nat.add i 1)

lemma rowsX_ok {c g o L o' len : ℕ} {t : CT} {ys : List (ℕ × ℕ)} : ∀ (vs : List (List Bool)) (i : ℕ),
    rowsX c g o L o' len t ys vs i = true → ∀ j < vs.length, rowX c g o L o' len t ys (vs.getD j []) (i + j) = true := by
  intro vs
  induction vs with
  | nil => intro i _ j h; simp at h
  | cons v vs ih =>
    intro i h j hj
    simp only [rowsX, Bool.and_eq_true] at h
    obtain _ | j := j
    · exact h.1
    · have := ih _ h.2 j (by simpa using hj)
      rw [show i + (j + 1) = Nat.add i 1 + j by show _ = i + 1 + j; ring]; exact this

theorem rowsX_part {c g o L o' len i0 k : ℕ} {t : CT} {ys : List (ℕ × ℕ)} {pw : List (List Bool)}
    (h : rowsX c g o L o' len t ys ((pw.drop (o' + i0)).take k) i0 = true) :
    ∀ i, i0 ≤ i → i < i0 + k → o' + i < pw.length → rowX c g o L o' len t ys (pw.getD (o' + i) []) i = true := by
  intro i h1 h2 h3
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  have := rowsX_ok _ _ h j (by simp; omega)
  have e : ((pw.drop (o' + i0)).take k).getD j [] = pw.getD (o' + (i0 + j)) [] := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_assoc]
  rwa [e] at this

end OMA.RendezvousGrid
