import RC13
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S77 : CT := eval% (mkR Y77 547)
theorem q77 : Run Y77 S77 547 := runB_ok' (by decide +kernel) (by decide +kernel) y77
theorem h77 : cs77.sum = 547 ∧ cs77.length = 91 := by decide +kernel
end OMA.RendezvousGrid
