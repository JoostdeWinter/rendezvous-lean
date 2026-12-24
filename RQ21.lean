import RC21
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S112 : CT := eval% (mkR Y112 580)
theorem q112 : Run Y112 S112 580 := runB_ok' (by decide +kernel) (by decide +kernel) y112
theorem h112 : cs112.sum = 580 ∧ cs112.length = 90 := by decide +kernel
end OMA.RendezvousGrid
