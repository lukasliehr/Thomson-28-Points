import T28.OnePiece
import T28.CovX211
import T28.CovL211

/-! # The hull number 211 is impossible for a minimizer. Made by `work/final/cov/genmain.py`. -/
namespace T28.Cov
open CaseGeometry T28.One
theorem out211 (h07 : Known) : Out R211.adj :=
  out_of_cover ⟨by decide +kernel, by decide +kernel⟩ (List.all_eq_true.mp A211_ok) (List.all_eq_true.mp P211_ok) S211_ok (long211 h07) (X211 (pieceAll One.piece_sound h07))
end T28.Cov
#print axioms T28.Cov.out211
