import RC16
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S86 : CT := eval% (mkR Y86 1)
theorem q86 : Run Y86 S86 1 := runB_ok' (by decide +kernel) (by decide +kernel) y86
theorem h86 : cs86.sum = 1 ∧ cs86.length = 1 := by decide +kernel
def S87 : CT := eval% (mkR Y87 1)
theorem q87 : Run Y87 S87 1 := runB_ok' (by decide +kernel) (by decide +kernel) y87
theorem h87 : cs87.sum = 1 ∧ cs87.length = 1 := by decide +kernel
def S88 : CT := eval% (mkR Y88 1)
theorem q88 : Run Y88 S88 1 := runB_ok' (by decide +kernel) (by decide +kernel) y88
theorem h88 : cs88.sum = 1 ∧ cs88.length = 1 := by decide +kernel
def S89 : CT := eval% (mkR Y89 1)
theorem q89 : Run Y89 S89 1 := runB_ok' (by decide +kernel) (by decide +kernel) y89
theorem h89 : cs89.sum = 1 ∧ cs89.length = 1 := by decide +kernel
def S90 : CT := eval% (mkR Y90 1)
theorem q90 : Run Y90 S90 1 := runB_ok' (by decide +kernel) (by decide +kernel) y90
theorem h90 : cs90.sum = 1 ∧ cs90.length = 1 := by decide +kernel
def S91 : CT := eval% (mkR Y91 415)
theorem q91 : Run Y91 S91 415 := runB_ok' (by decide +kernel) (by decide +kernel) y91
theorem h91 : cs91.sum = 415 ∧ cs91.length = 72 := by decide +kernel
end OMA.RendezvousGrid
