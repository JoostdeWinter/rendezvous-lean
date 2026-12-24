import RC15
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S85 : CT := eval% (mkR Y85 639)
theorem q85 : Run Y85 S85 639 := runB_ok' (by decide +kernel) (by decide +kernel) y85
theorem h85 : cs85.sum = 639 ∧ cs85.length = 98 := by decide +kernel
end OMA.RendezvousGrid
