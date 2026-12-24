import RP
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
/-- Running sums of the main factor. -/
def PS : CT := eval% (mkR PF 2706)
theorem PS_ok : Run PF PS 2706 := runB_ok' (by decide +kernel) (by decide +kernel) PF_ok
end OMA.RendezvousGrid
