import T28.TwoS15
import T28.TwoS09
import T28.TwoS10
import T28.TwoS11
import T28.TwoS16
import T28.TwoS19
import T28.TwoSep
import T28.FanCycle
import T28.FanEdge
import T28.FanUnique
import T28.FanCharged

/-! The facts about the hull and its neighbourhoods which follow from the separation S07 alone. -/
namespace T28

theorem s11 (h7 : S07) : S11 := Two.s11 h7
theorem s19 (h7 : S07) : S19 := Two.s19 h7
theorem s15 (h7 : S07) : S15 := Two.s15 h7 (s19 h7)
theorem s16 (h7 : S07) : S16 := Two.s16 h7
theorem s23 (h7 : S07) : S23 := S23_of h7 (s19 h7)
theorem s24a (h7 : S07) : S24a := S24a_of h7 (s19 h7) (s15 h7)
theorem s24c (h7 : S07) : S24c :=
  S24c_of (Two.sep563 h7) (s19 h7) (s15 h7) (S17_of h7 (Two.s09 h7) (s19 h7) (s11 h7) (s15 h7))

end T28
