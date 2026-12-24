import RC25
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S123 : CT := eval% (mkR Y123 624)
theorem q123 : Run Y123 S123 624 := runB_ok' (by decide +kernel) (by decide +kernel) y123
theorem h123 : cs123.sum = 624 ∧ cs123.length = 96 := by decide +kernel
end OMA.RendezvousGrid
