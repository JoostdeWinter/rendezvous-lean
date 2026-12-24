import RC9
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S56 : CT := eval% (mkR Y56 555)
theorem q56 : Run Y56 S56 555 := runB_ok' (by decide +kernel) (by decide +kernel) y56
theorem h56 : cs56.sum = 555 ∧ cs56.length = 101 := by decide +kernel
end OMA.RendezvousGrid
