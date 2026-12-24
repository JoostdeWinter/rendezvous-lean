import RC5
import W23

set_option maxRecDepth 100000
namespace OMA.RendezvousGrid
def S31 : CT := eval% (mkR Y31 12)
theorem q31 : Run Y31 S31 12 := runB_ok' (by decide +kernel) (by decide +kernel) y31
theorem h31 : cs31.sum = 12 ∧ cs31.length = 11 := by decide +kernel
def S32 : CT := eval% (mkR Y32 82)
theorem q32 : Run Y32 S32 82 := runB_ok' (by decide +kernel) (by decide +kernel) y32
theorem h32 : cs32.sum = 82 ∧ cs32.length = 20 := by decide +kernel
def S33 : CT := eval% (mkR Y33 1)
theorem q33 : Run Y33 S33 1 := runB_ok' (by decide +kernel) (by decide +kernel) y33
theorem h33 : cs33.sum = 1 ∧ cs33.length = 1 := by decide +kernel
def S34 : CT := eval% (mkR Y34 1)
theorem q34 : Run Y34 S34 1 := runB_ok' (by decide +kernel) (by decide +kernel) y34
theorem h34 : cs34.sum = 1 ∧ cs34.length = 1 := by decide +kernel
def S35 : CT := eval% (mkR Y35 1)
theorem q35 : Run Y35 S35 1 := runB_ok' (by decide +kernel) (by decide +kernel) y35
theorem h35 : cs35.sum = 1 ∧ cs35.length = 1 := by decide +kernel
def S36 : CT := eval% (mkR Y36 1)
theorem q36 : Run Y36 S36 1 := runB_ok' (by decide +kernel) (by decide +kernel) y36
theorem h36 : cs36.sum = 1 ∧ cs36.length = 1 := by decide +kernel
def S37 : CT := eval% (mkR Y37 1)
theorem q37 : Run Y37 S37 1 := runB_ok' (by decide +kernel) (by decide +kernel) y37
theorem h37 : cs37.sum = 1 ∧ cs37.length = 1 := by decide +kernel
def S38 : CT := eval% (mkR Y38 1)
theorem q38 : Run Y38 S38 1 := runB_ok' (by decide +kernel) (by decide +kernel) y38
theorem h38 : cs38.sum = 1 ∧ cs38.length = 1 := by decide +kernel
def S39 : CT := eval% (mkR Y39 1)
theorem q39 : Run Y39 S39 1 := runB_ok' (by decide +kernel) (by decide +kernel) y39
theorem h39 : cs39.sum = 1 ∧ cs39.length = 1 := by decide +kernel
def S40 : CT := eval% (mkR Y40 1)
theorem q40 : Run Y40 S40 1 := runB_ok' (by decide +kernel) (by decide +kernel) y40
theorem h40 : cs40.sum = 1 ∧ cs40.length = 1 := by decide +kernel
def S41 : CT := eval% (mkR Y41 1)
theorem q41 : Run Y41 S41 1 := runB_ok' (by decide +kernel) (by decide +kernel) y41
theorem h41 : cs41.sum = 1 ∧ cs41.length = 1 := by decide +kernel
def S42 : CT := eval% (mkR Y42 1)
theorem q42 : Run Y42 S42 1 := runB_ok' (by decide +kernel) (by decide +kernel) y42
theorem h42 : cs42.sum = 1 ∧ cs42.length = 1 := by decide +kernel
def S43 : CT := eval% (mkR Y43 1)
theorem q43 : Run Y43 S43 1 := runB_ok' (by decide +kernel) (by decide +kernel) y43
theorem h43 : cs43.sum = 1 ∧ cs43.length = 1 := by decide +kernel
def S44 : CT := eval% (mkR Y44 1)
theorem q44 : Run Y44 S44 1 := runB_ok' (by decide +kernel) (by decide +kernel) y44
theorem h44 : cs44.sum = 1 ∧ cs44.length = 1 := by decide +kernel
def S45 : CT := eval% (mkR Y45 1)
theorem q45 : Run Y45 S45 1 := runB_ok' (by decide +kernel) (by decide +kernel) y45
theorem h45 : cs45.sum = 1 ∧ cs45.length = 1 := by decide +kernel
def S46 : CT := eval% (mkR Y46 359)
theorem q46 : Run Y46 S46 359 := runB_ok' (by decide +kernel) (by decide +kernel) y46
theorem h46 : cs46.sum = 359 ∧ cs46.length = 58 := by decide +kernel
end OMA.RendezvousGrid
