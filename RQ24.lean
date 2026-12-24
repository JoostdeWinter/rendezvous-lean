import RC24
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S115 : CT := eval% (mkR Y115 355)
theorem q115 : Run Y115 S115 355 := runB_ok' (by decide +kernel) (by decide +kernel) y115
theorem h115 : cs115.sum = 355 ∧ cs115.length = 55 := by decide +kernel
def S116 : CT := eval% (mkR Y116 1)
theorem q116 : Run Y116 S116 1 := runB_ok' (by decide +kernel) (by decide +kernel) y116
theorem h116 : cs116.sum = 1 ∧ cs116.length = 1 := by decide +kernel
def S117 : CT := eval% (mkR Y117 1)
theorem q117 : Run Y117 S117 1 := runB_ok' (by decide +kernel) (by decide +kernel) y117
theorem h117 : cs117.sum = 1 ∧ cs117.length = 1 := by decide +kernel
def S118 : CT := eval% (mkR Y118 1)
theorem q118 : Run Y118 S118 1 := runB_ok' (by decide +kernel) (by decide +kernel) y118
theorem h118 : cs118.sum = 1 ∧ cs118.length = 1 := by decide +kernel
def S119 : CT := eval% (mkR Y119 1)
theorem q119 : Run Y119 S119 1 := runB_ok' (by decide +kernel) (by decide +kernel) y119
theorem h119 : cs119.sum = 1 ∧ cs119.length = 1 := by decide +kernel
def S120 : CT := eval% (mkR Y120 1)
theorem q120 : Run Y120 S120 1 := runB_ok' (by decide +kernel) (by decide +kernel) y120
theorem h120 : cs120.sum = 1 ∧ cs120.length = 1 := by decide +kernel
def S121 : CT := eval% (mkR Y121 1)
theorem q121 : Run Y121 S121 1 := runB_ok' (by decide +kernel) (by decide +kernel) y121
theorem h121 : cs121.sum = 1 ∧ cs121.length = 1 := by decide +kernel
def S122 : CT := eval% (mkR Y122 1)
theorem q122 : Run Y122 S122 1 := runB_ok' (by decide +kernel) (by decide +kernel) y122
theorem h122 : cs122.sum = 1 ∧ cs122.length = 1 := by decide +kernel
end OMA.RendezvousGrid
