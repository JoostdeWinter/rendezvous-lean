import RC4
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S30 : CT := eval% (mkR Y30 575)
theorem q30 : Run Y30 S30 575 := runB_ok' (by decide +kernel) (by decide +kernel) y30
theorem h30 : cs30.sum = 575 ∧ cs30.length = 87 := by decide +kernel
end OMA.RendezvousGrid
