import T28.GenWScale
import T28.GenCs12kB
import T28.GenCs12kS0

/-! # Class s12k: small facts (written by work/gen/search/mkwu.py) -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace T28.Gen.Cs12k
open Hull27 Finset

theorem der7 : GenW.derOK W (cn N 7) C0 C1 C2 = true := der
theorem h28 : ∀ k, cn N k ≤ 28 := by
  intro k; unfold cn N; rcases k - 4 with _ | _ | _ | _ | _ <;> simp
theorem e0 : encB w0_0 (stV R0 (cn N)) = true := by decide +kernel
theorem good : goodHulls HH nH 0 = true := by decide +kernel
end T28.Gen.Cs12k
