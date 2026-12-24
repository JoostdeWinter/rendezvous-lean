import RZ

namespace OMA
open OMA.S_opg_rendezvous_on_a_line OMA.RendezvousGrid

/-- The rendezvous value on the line is strictly above 17/4 = 4.25. -/
theorem rendezvous_gt : 17 / 4 < rendezvousValue := by
  refine lt_of_lt_of_le ?_ result.1
  rw [show (17 / 4 : ENNReal) = ENNReal.ofReal (17 / 4) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num [SS])).2 (by norm_num [SS])

/-- The negation of the statement on Left to Solve. -/
theorem rendezvous_refuted : ¬ rendezvousValue = 17 / 4 := rendezvous_gt.ne'

end OMA
#print axioms OMA.rendezvous_refuted
