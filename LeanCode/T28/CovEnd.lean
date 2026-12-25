import T28.OnePiece
import T28.CovRef
import T28.CovX226
import T28.CovL226

/-! # A minimizer with the reference hull is near the reference configuration. Made by `work/final/cov/genmain.py`. -/
namespace T28.Cov
open CaseGeometry T28.One T28.Ref
theorem snear_all (h07 : Known) (h09 : S09) : SNear :=
  snear_of_cover h07 h09 gR_le rr226 (List.all_eq_true.mp A226_ok) (List.all_eq_true.mp P226_ok) S226_ok (long226 h07) (X226 (pieceAll One.piece_sound h07))
end T28.Cov
#print axioms T28.Cov.snear_all
