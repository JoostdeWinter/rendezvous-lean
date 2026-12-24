import RC17
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S92 : CT := eval% (mkR Y92 545)
theorem q92 : Run Y92 S92 545 := runB_ok' (by decide +kernel) (by decide +kernel) y92
theorem h92 : cs92.sum = 545 ∧ cs92.length = 99 := by decide +kernel
end OMA.RendezvousGrid
