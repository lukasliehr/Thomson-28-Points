import T28.OnePiece
import T28.CovX171
import T28.CovL171

/-! # The hull number 171 is impossible for a minimizer. Made by `work/final/cov/genmain.py`. -/
namespace T28.Cov
open CaseGeometry T28.One
theorem out171 (h07 : Known) : Out R171.adj :=
  out_of_cover ⟨by decide +kernel, by decide +kernel⟩ (List.all_eq_true.mp A171_ok) (List.all_eq_true.mp P171_ok) S171_ok (long171 h07) (X171 (pieceAll One.piece_sound h07))
end T28.Cov
#print axioms T28.Cov.out171
