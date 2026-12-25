module

public import CAP.Interval.Kernel
public import CAP.Core.Force

/-! Kernel part for the reference configuration (`Init` only): jets of order two in the parameters `(a, b, c, d)`,
evaluated in balls. The jet formulas are generic in the arithmetic, so that the same definition is read over the
real numbers in `T28/RefJet.lean`. -/

@[expose] public section
namespace T28.Ref
open CAP CAP.Interval

/-- An arithmetic. -/
structure Ops (α : Type) where
  nat : Nat → α
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  inv : α → α
  sqrt : α → α

/-- Value, first and second derivatives. -/
structure J (α : Type) where
  v : α
  a : α
  b : α
  c : α
  d : α
  aa : α
  ab : α
  ac : α
  ad : α
  bb : α
  bc : α
  bd : α
  cc : α
  cd : α
  dd : α

section
variable {α : Type} (O : Ops α)
/-- A constant. -/
def jcst (c : α) : J α :=
  ⟨c, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0⟩
def jnat (n : Nat) : J α := jcst O (O.nat n)
/-- A parameter: its value and the numbers `e₀, …, e₃` as first derivatives. -/
def jvar (x : α) (e0 e1 e2 e3 : Nat) : J α :=
  ⟨x, O.nat e0, O.nat e1, O.nat e2, O.nat e3, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0, O.nat 0⟩
def jmap (f : α → α → α) (u w : J α) : J α :=
  ⟨f u.v w.v, f u.a w.a, f u.b w.b, f u.c w.c, f u.d w.d, f u.aa w.aa, f u.ab w.ab, f u.ac w.ac, f u.ad w.ad, f u.bb w.bb,
    f u.bc w.bc, f u.bd w.bd, f u.cc w.cc, f u.cd w.cd, f u.dd w.dd⟩
def jadd (u w : J α) : J α := jmap O.add u w
def jsub (u w : J α) : J α := jmap O.sub u w

/-- The derivatives of a product. -/
def mul1 (u w ui wi : α) : α := O.add (O.mul ui w) (O.mul u wi)
def mul2 (u w ui uj wi wj uij wij : α) : α :=
  O.add (O.add (O.mul uij w) (O.add (O.mul ui wj) (O.mul uj wi))) (O.mul u wij)
def jmul (u w : J α) : J α :=
  ⟨O.mul u.v w.v, mul1 O u.v w.v u.a w.a, mul1 O u.v w.v u.b w.b, mul1 O u.v w.v u.c w.c, mul1 O u.v w.v u.d w.d,
    mul2 O u.v w.v u.a u.a w.a w.a u.aa w.aa, mul2 O u.v w.v u.a u.b w.a w.b u.ab w.ab, mul2 O u.v w.v u.a u.c w.a w.c u.ac w.ac,
    mul2 O u.v w.v u.a u.d w.a w.d u.ad w.ad, mul2 O u.v w.v u.b u.b w.b w.b u.bb w.bb, mul2 O u.v w.v u.b u.c w.b w.c u.bc w.bc,
    mul2 O u.v w.v u.b u.d w.b w.d u.bd w.bd, mul2 O u.v w.v u.c u.c w.c w.c u.cc w.cc, mul2 O u.v w.v u.c u.d w.c w.d u.cd w.cd,
    mul2 O u.v w.v u.d u.d w.d w.d u.dd w.dd⟩

/-- The derivatives of a reciprocal, with `w = 1 / u` and `s = w ^ 2`. -/
def inv1 (s ui : α) : α := O.sub (O.nat 0) (O.mul ui s)
def inv2 (w s ui uj uij : α) : α := O.sub (O.mul (O.nat 2) (O.mul (O.mul ui uj) (O.mul s w))) (O.mul uij s)
def jinvAux (u : J α) (w s : α) : J α :=
  ⟨w, inv1 O s u.a, inv1 O s u.b, inv1 O s u.c, inv1 O s u.d, inv2 O w s u.a u.a u.aa, inv2 O w s u.a u.b u.ab, inv2 O w s u.a u.c u.ac,
    inv2 O w s u.a u.d u.ad, inv2 O w s u.b u.b u.bb, inv2 O w s u.b u.c u.bc, inv2 O w s u.b u.d u.bd, inv2 O w s u.c u.c u.cc,
    inv2 O w s u.c u.d u.cd, inv2 O w s u.d u.d u.dd⟩
def jinv (u : J α) : J α := jinvAux O u (O.inv u.v) (O.mul (O.inv u.v) (O.inv u.v))

/-- The derivatives of the square root `s`, with `w = 1 / (2 s)` and `z = 2 w ^ 2`. -/
def sqrt2J (w z ui uj uij : α) : α := O.sub (O.mul uij w) (O.mul z (O.mul ui (O.mul uj w)))
def jsqrtAux (u : J α) (s w z : α) : J α :=
  ⟨s, O.mul u.a w, O.mul u.b w, O.mul u.c w, O.mul u.d w, sqrt2J O w z u.a u.a u.aa, sqrt2J O w z u.a u.b u.ab, sqrt2J O w z u.a u.c u.ac,
    sqrt2J O w z u.a u.d u.ad, sqrt2J O w z u.b u.b u.bb, sqrt2J O w z u.b u.c u.bc, sqrt2J O w z u.b u.d u.bd, sqrt2J O w z u.c u.c u.cc,
    sqrt2J O w z u.c u.d u.cd, sqrt2J O w z u.d u.d u.dd⟩
def jsqrt (u : J α) : J α :=
  jsqrtAux O u (O.sqrt u.v) (O.inv (O.mul (O.nat 2) (O.sqrt u.v)))
    (O.mul (O.nat 2) (O.mul (O.inv (O.mul (O.nat 2) (O.sqrt u.v))) (O.inv (O.mul (O.nat 2) (O.sqrt u.v)))))
end

/-! ## Orbit, turn and sign of the 28 points

The point `i` belongs to the orbit `ob i` of `(1, 1, 1)`, `(a, b, 1)` or `(c, 1, d)`; its coordinates are turned by `tn i`
places, and the signs have the number `i % 4`: the number `0` stands for three plus signs, and `s ≥ 1` for a plus sign at the
place `s - 1` only. The product of the signs `s` and `t` has the number `Nat.xor s t`. -/

def ob (i : Nat) : Nat := cond (Nat.blt i 4) 0 (cond (Nat.blt i 16) 1 2)
def tn (i : Nat) : Nat := Nat.mod (Nat.div (Nat.sub i 4) 4) 3
def sn (i : Nat) : Nat := Nat.mod i 4
/-- The sign at the place `m` is negative. -/
def sneg (s m : Nat) : Bool := !(Nat.beq s 0 || Nat.beq s (Nat.add m 1))
/-- The signs `s` seen from coordinates that are turned by `k` places. -/
def sback (s k : Nat) : Nat := cond (Nat.beq s 0) 0 (Nat.add (Nat.mod (Nat.sub (Nat.add s 2) k) 3) 1)
/-- The turn and the signs of a pair. -/
def tn2 (i j : Nat) : Nat := Nat.mod (Nat.sub (Nat.add (tn j) 3) (tn i)) 3
def sg2 (i j : Nat) : Nat := sback (Nat.xor (sn i) (sn j)) (tn i)

/-- The parameters. -/
structure Env (α : Type) where
  a : α
  b : α
  c : α
  d : α

section
variable {α : Type} (O : Ops α) (e : Env α)
/-- The coordinate `m` of the first point of the orbit `o`, before the scaling. -/
def jz (o m : Nat) : J α :=
  cond (Nat.beq o 0) (jnat O 1)
    (cond (Nat.beq o 1) (cond (Nat.beq m 0) (jvar O e.a 1 0 0 0) (cond (Nat.beq m 1) (jvar O e.b 0 1 0 0) (jnat O 1)))
      (cond (Nat.beq m 0) (jvar O e.c 0 0 1 0) (cond (Nat.beq m 1) (jnat O 1) (jvar O e.d 0 0 0 1))))
/-- The reciprocal of the norm of this point. -/
def jrad (o : Nat) : J α :=
  jinv O (jsqrt O (jadd O (jadd O (jmul O (jz O e o 0) (jz O e o 0)) (jmul O (jz O e o 1) (jz O e o 1))) (jmul O (jz O e o 2) (jz O e o 2))))
/-- `x ± y`. -/
def jpm (s : Bool) (x y : J α) : J α := cond s (jsub O x y) (jadd O x y)
/-- The place `m` before a turn by `t` places. -/
def pl (m t : Nat) : Nat := Nat.mod (Nat.sub (Nat.add m 3) t) 3
/-- The inner product of two points of the orbits `o`, `q`, with the turn `t` and the signs `s`. -/
def jdot (o q t s : Nat) : J α :=
  jmul O (jmul O (jrad O e o) (jrad O e q))
    (jpm O (sneg s 2) (jpm O (sneg s 1) (jpm O (sneg s 0) (jnat O 0) (jmul O (jz O e o 0) (jz O e q (pl 0 t))))
      (jmul O (jz O e o 1) (jz O e q (pl 1 t)))) (jmul O (jz O e o 2) (jz O e q (pl 2 t))))
/-- The reciprocal of the chord. -/
def jterm (o q t s : Nat) : J α :=
  jinv O (jsqrt O (jsub O (jnat O 2) (jmul O (jnat O 2) (jdot O e o q t s))))
/-- A sum. -/
noncomputable def jsum (t : Nat → J α) : Nat → J α :=
  Nat.rec (motive := fun _ => J α) (jnat O 0) (fun k ih => jadd O ih (t k))
/-- The energy. -/
noncomputable def jenergy : J α :=
  jsum O (fun i => jsum O (fun j => cond (Nat.blt i j) (jterm O e (ob i) (ob j) (tn2 i j) (sg2 i j)) (jnat O 0)) 28) 28
end

/-! ## Balls -/

abbrev Ball := Nat × Nat × Bool

/-- Newton iteration for the witness of a square root. Its quality is tested by `sqrtB`. -/
noncomputable def root (n t : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) t (fun _ ih => frcN ih (fun s => Nat.div (Nat.add s (Nat.div n s)) 2))

/-- Precision `p`, bias `2 ^ (p + 20)`. -/
noncomputable def ballO (p B : Nat) : Ops Ball where
  nat n := (Nat.add B (Nat.shiftLeft n p), 0, true)
  add := fadd B
  sub := fsub B
  mul := fmul p B
  inv := finv p B
  sqrt x := fsqrt p B x (root (Nat.shiftLeft (Nat.sub x.1 B) p) (Nat.shiftLeft 1 (Nat.add p 1)) 14)

/-- `F x`, with `x` as numerals. -/
noncomputable def frcB {β : Type} (x : Ball) (F : Ball → β) : β :=
  frcN x.1 (fun b => frcN x.2.1 (fun r => Bool.rec (motive := fun _ => β) (F (b, r, false)) (F (b, r, true)) x.2.2))
/-- The jet with numerals. -/
noncomputable def jforce (u : J Ball) : J Ball :=
  frcB u.v fun v => frcB u.a fun a => frcB u.b fun b => frcB u.c fun c => frcB u.d fun d =>
    frcB u.aa fun aa => frcB u.ab fun ab => frcB u.ac fun ac => frcB u.ad fun ad => frcB u.bb fun bb =>
    frcB u.bc fun bc => frcB u.bd fun bd => frcB u.cc fun cc => frcB u.cd fun cd => frcB u.dd fun dd =>
      ⟨v, a, b, c, d, aa, ab, ac, ad, bb, bc, bd, cc, cd, dd⟩

section
variable (O : Ops Ball) (e : Env Ball)
/-- The factors with numerals. -/
noncomputable def bz (o m : Nat) : J Ball := jforce (jz O e o m)
noncomputable def brad (o : Nat) : J Ball :=
  jforce (jinv O (jforce (jsqrt O (jforce (jadd O (jforce (jadd O (jforce (jmul O (bz O e o 0) (bz O e o 0)))
    (jforce (jmul O (bz O e o 1) (bz O e o 1))))) (jforce (jmul O (bz O e o 2) (bz O e o 2))))))))
noncomputable def bdot (o q t s : Nat) : J Ball :=
  jforce (jmul O (jforce (jmul O (brad O e o) (brad O e q)))
    (jforce (jpm O (sneg s 2) (jforce (jpm O (sneg s 1) (jforce (jpm O (sneg s 0) (jnat O 0)
      (jforce (jmul O (bz O e o 0) (bz O e q (pl 0 t)))))) (jforce (jmul O (bz O e o 1) (bz O e q (pl 1 t))))))
        (jforce (jmul O (bz O e o 2) (bz O e q (pl 2 t)))))))
noncomputable def bterm (o q t s : Nat) : J Ball :=
  jforce (jinv O (jforce (jsqrt O (jforce (jsub O (jnat O 2) (jforce (jmul O (jnat O 2) (bdot O e o q t s))))))))
noncomputable def bsum (t : Nat → J Ball) : Nat → J Ball :=
  Nat.rec (motive := fun _ => J Ball) (jnat O 0) (fun k ih => jforce (jadd O ih (t k)))
noncomputable def benergy : J Ball :=
  bsum O (fun i => bsum O (fun j => cond (Nat.blt i j)
    (frcN (ob i) fun o => frcN (ob j) fun q => frcN (tn2 i j) fun t => frcN (sg2 i j) fun s => bterm O e o q t s) (jnat O 0)) 28) 28
end

/-- `x < n / d`. -/
def ltQ (p B : Nat) (x : Ball) (n d : Nat) : Bool :=
  x.2.2 && Nat.blt (Nat.mul d (Nat.add x.1 x.2.1)) (Nat.add (Nat.mul d B) (Nat.shiftLeft n p))
/-- `n / d < x`. -/
def gtQ (p B : Nat) (x : Ball) (n d : Nat) : Bool :=
  x.2.2 && Nat.blt (Nat.add (Nat.add (Nat.mul d B) (Nat.shiftLeft n p)) (Nat.mul d x.2.1)) (Nat.mul d x.1)
/-- `-x`. -/
def negB (B : Nat) (x : Ball) : Ball := fsub B (Nat.add B 0, 0, true) x
/-- `|x| < n / d`. -/
def absQ (p B : Nat) (x : Ball) (n d : Nat) : Bool :=
  ltQ p B x n d && ltQ p B (negB B x) n d

/-- `l - 1000 < x < h - 1000`. -/
def ivQ (p B : Nat) (x : Ball) (l h : Nat) : Bool :=
  (fun y : Ball => gtQ p B y l 1 && ltQ p B y h 1) (fadd B (Nat.add B (Nat.shiftLeft 1000 p), 0, true) x)

/-- A test for all pairs `i < j < n`. -/
noncomputable def pairsAll (n : Nat) (f : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j ih => ih && Nat.rec (motive := fun _ => Bool) true (fun i jh => jh && f i j) j) n

end T28.Ref
