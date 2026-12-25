import CAPNumeral.Hex
import T28.CovKer
import T28.OneRow213

/-! The cover of the hull number 213: pieces, automorphisms and subdivisions. Made by `work/final/cov/gencov.py`. -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
namespace T28.Cov
open T28.One T28.One.K T28.Cov.K
/-- V213_0 -/
def P213_0 : Pc := ⟨0xf15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f00f15f15f15f15f15f00f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f00f15f15f15f15f15f00f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15, [17, 23, 47, 53]⟩
/-- The intervals of the pieces. -/
def P213 : List Pc := [P213_0]
theorem P213_ok : List.all P213 pcK = true := by decide +kernel
/-- Automorphisms of the hull, on the labels and on the edges. -/
def A213 : List Au := [⟨0xdeb38bdab49ca307b9ac5a928398a418820, 0x26cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080⟩]
theorem A213_ok : List.all A213 (auK R213) = true := by decide +kernel
/-- long edges []; 4 edges long or short -/
def S213_0 : Se := ⟨[17, 23, 47, 53], 0xf15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f00f15f15f15f15f15f00f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f00f15f15f15f15f15f00f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15,
  (.lf 0 0)⟩
theorem S213_0_ok : seK P213 A213 S213_0 = true := by decide +kernel
def S213 : List Se := [S213_0]
theorem S213_ok : ∀ s ∈ S213, seK P213 A213 s = true := (List.forall_mem_cons.mpr ⟨S213_0_ok, (List.forall_mem_nil _)⟩)
end T28.Cov
