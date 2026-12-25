import T28.RefStat
import T28.RefGroup

/-! The reference configuration: A06 of the blueprint. -/

namespace T28

/-- A06: existence, uniqueness, digits, admissibility and symmetries of the reference configuration. -/
theorem S06_proof : S06 := by
  obtain ⟨a, b, c, d, h⟩ := Ref.exists_critical
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := Ref.digits h
  exact ⟨a, b, c, d, h, fun _ _ _ _ k => Ref.critical_unique h k, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, h.admissible, h.symmetries⟩

end T28
