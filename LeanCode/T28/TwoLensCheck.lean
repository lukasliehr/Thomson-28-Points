module

public import T28.TwoWit

/-! Checks for S09. Two unmarked points on the same side of a marked pair, each in a rectangle of chords, are closer
than 0.562: `cornersOK` tests the pairs of corners for all squares `q` of the marked chord in an interval. -/

@[expose] public section
namespace T28.Two

/-- `24 k1 + k2 + k3 ≤ 26 K` in every layer. -/
def kap3 (D : PairData) (k1 k2 k3 : List Int) : Nat → Bool
  | 0 => true
  | m + 1 => decide (24 * k1.getD m 0 + k2.getD m 0 + k3.getD m 0 ≤ 26 * D.kap.getD m 0) && kap3 D k1 k2 k3 m

/-- `2 * 10^6` times the product that belongs to the chord `s / 1000`. -/
def dotI (s : Int) : Int := 2000000 - s * s

/-- `N^2 q (4 - q) (1 - p^2 / (4 - q) - e^2 / q)` for `p = P / N`, `e = E / N`, `N = 2 * 10^6`. -/
def ellP (P E : Int) : Poly := [-4 * E * E, 4000000000000 * 4 - P * P + E * E, -4000000000000]
/-- The same for `T - p p' / (4 - q) - e e' / q`, `T = 1 - 0.562^2 / 2`. -/
def muP (P E P' E' : Int) : Poly := [-4 * E * E', 4 * 1684156 * 2000000 - P * P' + E * E', -(1684156 * 2000000)]

def cornerOK (X H : Int) (a : Int) (cuts : List Int) (u v u' v' : Int) : Bool :=
  posOn X H 3 ((pk X).of (ellP (u + v) (u - v))) 1000000 a cuts && (posOn X H 3 ((pk X).of (ellP (u' + v') (u' - v'))) 1000000 a cuts &&
    posOn X H 5 ((pk X).add ((pk X).mul ((pk X).of (ellP (u + v) (u - v))) ((pk X).of (ellP (u' + v') (u' - v'))))
      ((pk X).smul (-1) ((pk X).mul ((pk X).of (muP (u + v) (u - v) (u' + v') (u' - v'))) ((pk X).of (muP (u + v) (u - v) (u' + v') (u' - v'))))))
      1000000 a cuts)

/-- Chords `r` in `[r0, r1]` and `s` in `[s0, s1]`, in units of 1/1000. -/
structure Rect where
  r0 : Int
  r1 : Int
  s0 : Int
  s1 : Int

def cornersR (X H : Int) (a : Int) (cuts : List Int) (u v r0 r1 s0 s1 : Int) : Bool :=
  cornerOK X H a cuts u v r0 s0 && (cornerOK X H a cuts u v r0 s1 && (cornerOK X H a cuts u v r1 s0 && cornerOK X H a cuts u v r1 s1))

def cornersU (X H : Int) (a : Int) (cuts : List Int) (R : Rect) (r0 r1 s0 s1 : Int) : Bool :=
  cornersR X H a cuts (dotI R.r1) (dotI R.s1) r0 r1 s0 s1 && (cornersR X H a cuts (dotI R.r1) (dotI R.s0) r0 r1 s0 s1 &&
    (cornersR X H a cuts (dotI R.r0) (dotI R.s1) r0 r1 s0 s1 && cornersR X H a cuts (dotI R.r0) (dotI R.s0) r0 r1 s0 s1))

/-- All corners of `R` against all corners of `Q` and of its mirror image. -/
def cornersOK (X H : Int) (R Q : Rect) (a : Int) (cuts : List Int) : Bool :=
  X == 2 * H && (cornersU X H a cuts R (dotI Q.r1) (dotI Q.r0) (dotI Q.s1) (dotI Q.s0) &&
    cornersU X H a cuts R (dotI Q.s1) (dotI Q.s0) (dotI Q.r1) (dotI Q.r0))

end T28.Two
