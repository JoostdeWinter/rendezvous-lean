import RC19
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S101 : CT := eval% (mkR Y101 483)
theorem q101 : Run Y101 S101 483 := runB_ok' (by decide +kernel) (by decide +kernel) y101
theorem h101 : cs101.sum = 483 ∧ cs101.length = 82 := by decide +kernel
end OMA.RendezvousGrid
