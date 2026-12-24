import RC22
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S113 : CT := eval% (mkR Y113 364)
theorem q113 : Run Y113 S113 364 := runB_ok' (by decide +kernel) (by decide +kernel) y113
theorem h113 : cs113.sum = 364 ∧ cs113.length = 63 := by decide +kernel
end OMA.RendezvousGrid
