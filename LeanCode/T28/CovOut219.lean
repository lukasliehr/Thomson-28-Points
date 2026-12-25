import T28.OnePiece
import T28.CovX219
import T28.CovL219

/-! # The hull number 219 is impossible for a minimizer. Made by `work/final/cov/genmain.py`. -/
namespace T28.Cov
open CaseGeometry T28.One
theorem out219 (h07 : Known) : Out R219.adj :=
  out_of_cover ⟨by decide +kernel, by decide +kernel⟩ (List.all_eq_true.mp A219_ok) (List.all_eq_true.mp P219_ok) S219_ok (long219 h07) (X219 (pieceAll One.piece_sound h07))
end T28.Cov
#print axioms T28.Cov.out219
