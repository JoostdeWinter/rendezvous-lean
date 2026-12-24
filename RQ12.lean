import RC12
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S75 : CT := eval% (mkR Y75 464)
theorem q75 : Run Y75 S75 464 := runB_ok' (by decide +kernel) (by decide +kernel) y75
theorem h75 : cs75.sum = 464 ∧ cs75.length = 78 := by decide +kernel
def S76 : CT := eval% (mkR Y76 250)
theorem q76 : Run Y76 S76 250 := runB_ok' (by decide +kernel) (by decide +kernel) y76
theorem h76 : cs76.sum = 250 ∧ cs76.length = 44 := by decide +kernel
end OMA.RendezvousGrid
