import RP0
import RP1
import RP2
import RP3
import RP4
import RP5
import RP6
import RP7

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
/-- The main factor. -/
def PF : CT := (CT.nd 792 (CT.nd 362 (CT.nd 174 PF0 PF1) (CT.nd 204 PF2 PF3)) (CT.nd 561 (CT.nd 257 PF4 PF5) (CT.nd 396 PF6 PF7)))
theorem PF_ok : PF.ok = true := by decide +kernel
end OMA.RendezvousGrid
