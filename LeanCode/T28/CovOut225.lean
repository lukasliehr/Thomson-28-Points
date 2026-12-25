import T28.OnePiece
import T28.CovX225
import T28.CovL225

/-! # The hull number 225 is impossible for a minimizer. Made by `work/final/cov/genmain.py`. -/
namespace T28.Cov
open CaseGeometry T28.One
theorem out225 (h07 : Known) : Out R225.adj :=
  out_of_cover ⟨by decide +kernel, by decide +kernel⟩ (List.all_eq_true.mp A225_ok) (List.all_eq_true.mp P225_ok) S225_ok (long225 h07) (X225 (pieceAll One.piece_sound h07))
end T28.Cov
#print axioms T28.Cov.out225
