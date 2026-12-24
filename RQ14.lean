import RC14
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S78 : CT := eval% (mkR Y78 497)
theorem q78 : Run Y78 S78 497 := runB_ok' (by decide +kernel) (by decide +kernel) y78
theorem h78 : cs78.sum = 497 ∧ cs78.length = 79 := by decide +kernel
def S79 : CT := eval% (mkR Y79 81)
theorem q79 : Run Y79 S79 81 := runB_ok' (by decide +kernel) (by decide +kernel) y79
theorem h79 : cs79.sum = 81 ∧ cs79.length = 19 := by decide +kernel
def S80 : CT := eval% (mkR Y80 1)
theorem q80 : Run Y80 S80 1 := runB_ok' (by decide +kernel) (by decide +kernel) y80
theorem h80 : cs80.sum = 1 ∧ cs80.length = 1 := by decide +kernel
def S81 : CT := eval% (mkR Y81 1)
theorem q81 : Run Y81 S81 1 := runB_ok' (by decide +kernel) (by decide +kernel) y81
theorem h81 : cs81.sum = 1 ∧ cs81.length = 1 := by decide +kernel
def S82 : CT := eval% (mkR Y82 1)
theorem q82 : Run Y82 S82 1 := runB_ok' (by decide +kernel) (by decide +kernel) y82
theorem h82 : cs82.sum = 1 ∧ cs82.length = 1 := by decide +kernel
def S83 : CT := eval% (mkR Y83 1)
theorem q83 : Run Y83 S83 1 := runB_ok' (by decide +kernel) (by decide +kernel) y83
theorem h83 : cs83.sum = 1 ∧ cs83.length = 1 := by decide +kernel
def S84 : CT := eval% (mkR Y84 194)
theorem q84 : Run Y84 S84 194 := runB_ok' (by decide +kernel) (by decide +kernel) y84
theorem h84 : cs84.sum = 194 ∧ cs84.length = 32 := by decide +kernel
end OMA.RendezvousGrid
