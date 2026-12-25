import CAPNumeral.Hex
import T28.CovKer
import T28.OneRow219

/-! The cover of the hull number 219: pieces, automorphisms and subdivisions. Made by `work/final/cov/gencov.py`. -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
namespace T28.Cov
open T28.One T28.One.K T28.Cov.K
/-- V219_0 -/
def P219_0 : Pc := ⟨0xf15f15f15f15f15f15f15f00f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f00f15f15f15f15f15f15f15f15f15f00f15f15f15f15f15f15f00f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15, [16, 23, 33, 70]⟩
/-- The intervals of the pieces. -/
def P219 : List Pc := [P219_0]
theorem P219_ok : List.all P219 pcK = true := by decide +kernel
/-- Automorphisms of the hull, on the labels and on the edges. -/
def A219 : List Au := [⟨0xdeb38bdab49ca307b9ac5a928398a418820, 0x26cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080⟩]
theorem A219_ok : List.all A219 (auK R219) = true := by decide +kernel
/-- long edges []; 4 edges long or short -/
def S219_0 : Se := ⟨[16, 23, 33, 70], 0xf15f15f15f15f15f15f15f00f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f00f15f15f15f15f15f15f15f15f15f00f15f15f15f15f15f15f00f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15f15,
  (.lf 0 0)⟩
theorem S219_0_ok : seK P219 A219 S219_0 = true := by decide +kernel
def S219 : List Se := [S219_0]
theorem S219_ok : ∀ s ∈ S219, seK P219 A219 s = true := (List.forall_mem_cons.mpr ⟨S219_0_ok, (List.forall_mem_nil _)⟩)
end T28.Cov
