import W21

namespace OMA.RendezvousGrid

/-- A part of the rows of a class against the later groups, for use in a chain of parts. -/
lemma partX {c g e s o' len i0 k b r : ℕ} {t : CT} {ys : List (ℕ × ℕ)} {pw : List (List Bool)}
    (h : rowsX c g e s o' len t ys ((pw.drop (o' + i0)).take k) i0 = true) (hb : i0 + k = b) (hl : pw.length = r) (hr : o' + b ≤ r) :
    ∀ i, i0 ≤ i → i < b → rowX c g e s o' len t ys (pw.getD (o' + i) []) i = true :=
  fun i h1 h2 => rowsX_part h i h1 (by omega) (by omega)

/-- A part of the rows inside a class. -/
lemma partC {c g ts n oK mK i0 k b : ℕ} {cs : List ℕ} {tP tY tU tV : CT} {cU cV : ℕ} {yF yT : List (ℕ × ℕ)} {Z : List (List Bool × List ℕ × List ℕ)}
    (h : rowsC c g ts n oK mK cs tP tY tU tV cU cV yF yT ((Z.drop i0).take k) i0 = true) (hb : i0 + k = b) (hl : (Z.map Prod.fst).length = n) (hr : b ≤ n) :
    ∀ i, i0 ≤ i → i < b → rowC c g ts n oK mK cs tP tY tU tV cU cV yF yT (Z.getD i ([], [], [])).1 i (blk cs i) (Z.getD i ([], [], [])).2.1 (Z.getD i ([], [], [])).2.2 = true :=
  fun i h1 h2 => rowsC_part h i h1 (by omega) (by rw [List.length_map] at hl; omega)

/-- A part of the rows of a table without charges. -/
lemma partI {c g ts n oK mK i0 k b : ℕ} {cs : List ℕ} {tP tY : CT} {ys : List (ℕ × ℕ)} {ws : List (List Bool)}
    (h : rows c g ts n oK mK cs tP tY ys ((ws.drop i0).take k) i0 = true) (hb : i0 + k = b) (hl : ws.length = n) (hr : b ≤ n) :
    ∀ i, i0 ≤ i → i < b → rowI c g ts n oK mK cs tP tY ys (ws.getD i []) i (blk cs i) = true :=
  fun i h1 h2 => rows_part h i h1 (by omega) (by omega)

lemma upto {P : ℕ → Prop} {n : ℕ} (h : ∀ i, 0 ≤ i → i < n → P i) : ∀ i < n, P i := fun i hi => h i (Nat.zero_le i) hi

/-- A tree of columns that hold only zeros. -/
def zeroT (x : ℕ) : ℕ → CT
  | 0 => CT.lf x
  | k + 1 => CT.nd (Nat.pow 2 k) (zeroT x k) (zeroT x k)

end OMA.RendezvousGrid
