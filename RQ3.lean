import RC3
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S28 : CT := eval% (mkR Y28 493)
theorem q28 : Run Y28 S28 493 := runB_ok' (by decide +kernel) (by decide +kernel) y28
theorem h28 : cs28.sum = 493 ∧ cs28.length = 92 := by decide +kernel
def S29 : CT := eval% (mkR Y29 253)
theorem q29 : Run Y29 S29 253 := runB_ok' (by decide +kernel) (by decide +kernel) y29
theorem h29 : cs29.sum = 253 ∧ cs29.length = 41 := by decide +kernel
end OMA.RendezvousGrid
