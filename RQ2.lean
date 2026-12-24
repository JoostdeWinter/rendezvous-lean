import RC2
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S26 : CT := eval% (mkR Y26 74)
theorem q26 : Run Y26 S26 74 := runB_ok' (by decide +kernel) (by decide +kernel) y26
theorem h26 : cs26.sum = 74 ∧ cs26.length = 24 := by decide +kernel
def S27 : CT := eval% (mkR Y27 506)
theorem q27 : Run Y27 S27 506 := runB_ok' (by decide +kernel) (by decide +kernel) y27
theorem h27 : cs27.sum = 506 ∧ cs27.length = 85 := by decide +kernel
end OMA.RendezvousGrid
