import RC7
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S48 : CT := eval% (mkR Y48 361)
theorem q48 : Run Y48 S48 361 := runB_ok' (by decide +kernel) (by decide +kernel) y48
theorem h48 : cs48.sum = 361 ∧ cs48.length = 64 := by decide +kernel
def S49 : CT := eval% (mkR Y49 1)
theorem q49 : Run Y49 S49 1 := runB_ok' (by decide +kernel) (by decide +kernel) y49
theorem h49 : cs49.sum = 1 ∧ cs49.length = 1 := by decide +kernel
def S50 : CT := eval% (mkR Y50 1)
theorem q50 : Run Y50 S50 1 := runB_ok' (by decide +kernel) (by decide +kernel) y50
theorem h50 : cs50.sum = 1 ∧ cs50.length = 1 := by decide +kernel
def S51 : CT := eval% (mkR Y51 1)
theorem q51 : Run Y51 S51 1 := runB_ok' (by decide +kernel) (by decide +kernel) y51
theorem h51 : cs51.sum = 1 ∧ cs51.length = 1 := by decide +kernel
def S52 : CT := eval% (mkR Y52 1)
theorem q52 : Run Y52 S52 1 := runB_ok' (by decide +kernel) (by decide +kernel) y52
theorem h52 : cs52.sum = 1 ∧ cs52.length = 1 := by decide +kernel
def S53 : CT := eval% (mkR Y53 171)
theorem q53 : Run Y53 S53 171 := runB_ok' (by decide +kernel) (by decide +kernel) y53
theorem h53 : cs53.sum = 171 ∧ cs53.length = 32 := by decide +kernel
def S54 : CT := eval% (mkR Y54 254)
theorem q54 : Run Y54 S54 254 := runB_ok' (by decide +kernel) (by decide +kernel) y54
theorem h54 : cs54.sum = 254 ∧ cs54.length = 48 := by decide +kernel
end OMA.RendezvousGrid
