import T28.GenBase
import T28.Basics

/-! # The facts of `T28/GenBase.lean` follow from the separation -/
namespace T28

theorem known (h : S07) : Known := ⟨h, s11 h, s15 h, s16 h, s19 h, s23 h, s24a h, s24c h⟩

end T28
#print axioms T28.known
