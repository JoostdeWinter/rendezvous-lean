import RC18
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S93 : CT := eval% (mkR Y93 175)
theorem q93 : Run Y93 S93 175 := runB_ok' (by decide +kernel) (by decide +kernel) y93
theorem h93 : cs93.sum = 175 ∧ cs93.length = 43 := by decide +kernel
def S94 : CT := eval% (mkR Y94 428)
theorem q94 : Run Y94 S94 428 := runB_ok' (by decide +kernel) (by decide +kernel) y94
theorem h94 : cs94.sum = 428 ∧ cs94.length = 77 := by decide +kernel
def S95 : CT := eval% (mkR Y95 1)
theorem q95 : Run Y95 S95 1 := runB_ok' (by decide +kernel) (by decide +kernel) y95
theorem h95 : cs95.sum = 1 ∧ cs95.length = 1 := by decide +kernel
def S96 : CT := eval% (mkR Y96 1)
theorem q96 : Run Y96 S96 1 := runB_ok' (by decide +kernel) (by decide +kernel) y96
theorem h96 : cs96.sum = 1 ∧ cs96.length = 1 := by decide +kernel
def S97 : CT := eval% (mkR Y97 1)
theorem q97 : Run Y97 S97 1 := runB_ok' (by decide +kernel) (by decide +kernel) y97
theorem h97 : cs97.sum = 1 ∧ cs97.length = 1 := by decide +kernel
def S98 : CT := eval% (mkR Y98 1)
theorem q98 : Run Y98 S98 1 := runB_ok' (by decide +kernel) (by decide +kernel) y98
theorem h98 : cs98.sum = 1 ∧ cs98.length = 1 := by decide +kernel
def S99 : CT := eval% (mkR Y99 1)
theorem q99 : Run Y99 S99 1 := runB_ok' (by decide +kernel) (by decide +kernel) y99
theorem h99 : cs99.sum = 1 ∧ cs99.length = 1 := by decide +kernel
def S100 : CT := eval% (mkR Y100 1)
theorem q100 : Run Y100 S100 1 := runB_ok' (by decide +kernel) (by decide +kernel) y100
theorem h100 : cs100.sum = 1 ∧ cs100.length = 1 := by decide +kernel
end OMA.RendezvousGrid
