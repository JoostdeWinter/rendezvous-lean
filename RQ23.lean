import RC23
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S114 : CT := eval% (mkR Y114 454)
theorem q114 : Run Y114 S114 454 := runB_ok' (by decide +kernel) (by decide +kernel) y114
theorem h114 : cs114.sum = 454 ∧ cs114.length = 78 := by decide +kernel
end OMA.RendezvousGrid
