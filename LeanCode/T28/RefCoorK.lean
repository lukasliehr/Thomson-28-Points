module

public import T28.RefCertD
public import T28.RefData

/-! Kernel checks of the rounded coordinates of the reference and of the intervals for its chords (`Init` only). -/

@[expose] public section
namespace T28.Ref.Cert
open CAP

/-- The raw slot `k` of the coordinates: the coordinate with the factor `2 ^ 34`, plus `2 ^ 36`. -/
noncomputable def raw (k : Nat) : Nat := slot 37 xT k

/-- `|2 ^ 34 u + 2 ^ 36 - n| < 1` for the number `u` in the ball. -/
noncomputable def nearQ (u : Ball) (n : Nat) : Bool :=
  gtQ pr bi (ops.add u (ops.nat 4)) (Nat.sub n 1) 17179869184 && ltQ pr bi (ops.add u (ops.nat 4)) (Nat.add n 1) 17179869184 && Nat.ble 1 n

/-- The coordinate `m` of the point `i`. -/
noncomputable def coorOk (i m : Nat) : Bool :=
  frcN (ob i) fun o => frcN (pl m (tn i)) fun k => frcB (ops.mul (bz ops envNear o k).v (brad ops envNear o).v) fun x =>
    nearQ (cond (sneg (sn i) m) (negB bi x) x) (raw (Nat.add (Nat.mul 3 i) m))
noncomputable def coorAll : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => ih && (coorOk i 0 && coorOk i 1 && coorOk i 2)) 28

/-- The square of the distance of two rounded points. -/
noncomputable def sqd (i j : Nat) : Int := sq3 intAr (sub3 intAr (xP i) (xP j))

/-- The chord of the pair is in the interval of its class: `S / 2 ^ 20 < s < (S + 2) / 2 ^ 20`. -/
noncomputable def chordOk (i j : Nat) : Bool :=
  frcN (sN (cls i j)) fun S =>
    decide (Int.add (Int.ofNat (Nat.mul (Nat.pow S 2) 268435456)) (Int.ofNat 1099511627776) ≤ sqd i j) &&
    decide (Int.add (sqd i j) (Int.ofNat 1099511627776) ≤ Int.ofNat (Nat.mul (Nat.pow (Nat.add S 2) 2) 268435456))
end T28.Ref.Cert
