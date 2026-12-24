import RC10
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S57 : CT := eval% (mkR Y57 226)
theorem q57 : Run Y57 S57 226 := runB_ok' (by decide +kernel) (by decide +kernel) y57
theorem h57 : cs57.sum = 226 ∧ cs57.length = 53 := by decide +kernel
def S58 : CT := eval% (mkR Y58 20)
theorem q58 : Run Y58 S58 20 := runB_ok' (by decide +kernel) (by decide +kernel) y58
theorem h58 : cs58.sum = 20 ∧ cs58.length = 16 := by decide +kernel
def S59 : CT := eval% (mkR Y59 1)
theorem q59 : Run Y59 S59 1 := runB_ok' (by decide +kernel) (by decide +kernel) y59
theorem h59 : cs59.sum = 1 ∧ cs59.length = 1 := by decide +kernel
end OMA.RendezvousGrid
