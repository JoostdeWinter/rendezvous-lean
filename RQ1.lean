import RC1
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S25 : CT := eval% (mkR Y25 645)
theorem q25 : Run Y25 S25 645 := runB_ok' (by decide +kernel) (by decide +kernel) y25
theorem h25 : cs25.sum = 645 ∧ cs25.length = 107 := by decide +kernel
end OMA.RendezvousGrid
