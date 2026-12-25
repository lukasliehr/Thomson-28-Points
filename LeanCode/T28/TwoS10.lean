import T28.TwoCap
import T28.TwoC06

namespace T28.Two

theorem s10 : S10 := by
  intro Y hY hU
  have h := cap_of_check C06 hY hU
  norm_num [capData] at h ⊢
  exact h

end T28.Two
