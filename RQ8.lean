import RC8
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S55 : CT := eval% (mkR Y55 620)
theorem q55 : Run Y55 S55 620 := runB_ok' (by decide +kernel) (by decide +kernel) y55
theorem h55 : cs55.sum = 620 ∧ cs55.length = 109 := by decide +kernel
end OMA.RendezvousGrid
