import T28.OnePiece
import T28.CovX213
import T28.CovL213

/-! # The hull number 213 is impossible for a minimizer. Made by `work/final/cov/genmain.py`. -/
namespace T28.Cov
open CaseGeometry T28.One
theorem out213 (h07 : Known) : Out R213.adj :=
  out_of_cover ⟨by decide +kernel, by decide +kernel⟩ (List.all_eq_true.mp A213_ok) (List.all_eq_true.mp P213_ok) S213_ok (long213 h07) (X213 (pieceAll One.piece_sound h07))
end T28.Cov
#print axioms T28.Cov.out213
