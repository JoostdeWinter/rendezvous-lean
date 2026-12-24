import RC20
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S102 : CT := eval% (mkR Y102 430)
theorem q102 : Run Y102 S102 430 := runB_ok' (by decide +kernel) (by decide +kernel) y102
theorem h102 : cs102.sum = 430 ∧ cs102.length = 83 := by decide +kernel
def S103 : CT := eval% (mkR Y103 35)
theorem q103 : Run Y103 S103 35 := runB_ok' (by decide +kernel) (by decide +kernel) y103
theorem h103 : cs103.sum = 35 ∧ cs103.length = 28 := by decide +kernel
def S104 : CT := eval% (mkR Y104 1)
theorem q104 : Run Y104 S104 1 := runB_ok' (by decide +kernel) (by decide +kernel) y104
theorem h104 : cs104.sum = 1 ∧ cs104.length = 1 := by decide +kernel
def S105 : CT := eval% (mkR Y105 1)
theorem q105 : Run Y105 S105 1 := runB_ok' (by decide +kernel) (by decide +kernel) y105
theorem h105 : cs105.sum = 1 ∧ cs105.length = 1 := by decide +kernel
def S106 : CT := eval% (mkR Y106 1)
theorem q106 : Run Y106 S106 1 := runB_ok' (by decide +kernel) (by decide +kernel) y106
theorem h106 : cs106.sum = 1 ∧ cs106.length = 1 := by decide +kernel
def S107 : CT := eval% (mkR Y107 1)
theorem q107 : Run Y107 S107 1 := runB_ok' (by decide +kernel) (by decide +kernel) y107
theorem h107 : cs107.sum = 1 ∧ cs107.length = 1 := by decide +kernel
def S108 : CT := eval% (mkR Y108 1)
theorem q108 : Run Y108 S108 1 := runB_ok' (by decide +kernel) (by decide +kernel) y108
theorem h108 : cs108.sum = 1 ∧ cs108.length = 1 := by decide +kernel
def S109 : CT := eval% (mkR Y109 1)
theorem q109 : Run Y109 S109 1 := runB_ok' (by decide +kernel) (by decide +kernel) y109
theorem h109 : cs109.sum = 1 ∧ cs109.length = 1 := by decide +kernel
def S110 : CT := eval% (mkR Y110 109)
theorem q110 : Run Y110 S110 109 := runB_ok' (by decide +kernel) (by decide +kernel) y110
theorem h110 : cs110.sum = 109 ∧ cs110.length = 21 := by decide +kernel
def S111 : CT := eval% (mkR Y111 97)
theorem q111 : Run Y111 S111 97 := runB_ok' (by decide +kernel) (by decide +kernel) y111
theorem h111 : cs111.sum = 97 ∧ cs111.length = 24 := by decide +kernel
end OMA.RendezvousGrid
