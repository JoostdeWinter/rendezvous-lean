import RC6
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S47 : CT := eval% (mkR Y47 584)
theorem q47 : Run Y47 S47 584 := runB_ok' (by decide +kernel) (by decide +kernel) y47
theorem h47 : cs47.sum = 584 ∧ cs47.length = 97 := by decide +kernel
end OMA.RendezvousGrid
