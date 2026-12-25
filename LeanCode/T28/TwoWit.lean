module

public import T28.TwoPair

/-! The free-point inequality of a marked pair with a loss `J(D)`, where `D = 1 - t - (r^2 + s^2) / 2` and
`J` is a cubic polynomial. It is tested for the points that keep the pair from being an edge of the hull. -/

@[expose] public section
namespace T28.Two

/-- `J(D) = (j0 + j1 D + j2 D^2 + j3 D^3) / S`; `kap` serves the ordinary points and `kapW` the two special ones. -/
structure Wit where
  j0 : Int
  j1 : Int
  j2 : Int
  j3 : Int
  kap : List Int
  kapW : List Int

def PairData.withKap (D : PairData) (k : List Int) : PairData := { D with kap := k }

section generic
variable {α : Type} (o : Ops α)

/-- The coefficients of `s^0, s^2, s^4, s^6` in `-2^41 r^3 * 8 S J`; `E1/C0, E2/C0, E3/C0` stand for the powers of `t`. -/
def jO (w : Wit) (C0 E1 E2 E3 : Int) : Quad α :=
  match o.of [2, 0, -1], o.of [0, 0, 0, -2199023255552] with
  | U, r3 => match o.mul U U with
    | U2 => match o.add (o.smul C0 U) (o.of [-2 * E1]), o.add (o.smul C0 U2) (o.add (o.smul (-4 * E1) U) (o.of [4 * E2])),
        o.add (o.mul U2 (o.smul C0 U)) (o.add (o.smul (-6 * E1) U2) (o.add (o.smul (12 * E2) U) (o.of [-8 * E3]))) with
      | T1, T2, T3 =>
        ⟨o.mul r3 (o.add (o.add (o.of [8 * w.j0 * C0]) (o.smul (4 * w.j1) T1)) (o.add (o.smul (2 * w.j2) T2) (o.smul w.j3 T3))),
          o.mul r3 (o.add (o.of [-4 * w.j1 * C0]) (o.add (o.smul (-4 * w.j2) T1) (o.smul (-3 * w.j3) T2))),
          o.mul r3 (o.add (o.of [2 * w.j2 * C0]) (o.smul (3 * w.j3) T1)),
          o.mul r3 (o.of [-w.j3 * C0])⟩

end generic

def lossLayer (G : Grid) (D : PairData) (w : Wit) (m : Nat) : Quad (Poly × Bool) :=
  match qadd (pk G.X) (jO (pk G.X) w (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b m) (e2 D.Dt D.a D.b m) (e3 D.a D.b m))
      (jO (pk G.X) w (3 * D.Dt ^ 3) (e1 D.Dt D.a D.b (m - 1)) (e2 D.Dt D.a D.b (m - 1)) (e3 D.a D.b (m - 1)))
      (4 - m) m ((pk G.X).of []) with
  | Q => ⟨read G.X G.H 34 Q.a0, read G.X G.H 34 Q.a1, read G.X G.H 34 Q.a2, read G.X G.H 34 Q.a3⟩

/-- The inequality of a special point in layer `m`. -/
def pairWit (G : Grid) (D : PairData) (w : Wit) (m : Nat) : Bool :=
  G.X == 2 * G.H && match layer G (D.withKap w.kapW) m, lossLayer G D w m with
  | Q, J => (Q.a0.2 && (Q.a1.2 && (Q.a2.2 && Q.a3.2))) && ((J.a0.2 && (J.a1.2 && (J.a2.2 && J.a3.2))) &&
    tableOk G.Ht G.M G.d 34 G.q1 G.q2 G.K G.v G.e G.a1 G.l1 G.a2 G.l2
      (add Q.a0.1 J.a0.1) (add Q.a1.1 J.a1.1) (add Q.a2.1 J.a2.1) (add Q.a3.1 J.a3.1))

/-- The constants of 24 ordinary and two special points against `D.kap`. -/
def witKap (D : PairData) (w : Wit) : Nat → Bool
  | 0 => true
  | m + 1 => decide (24 * w.kap.getD m 0 + 2 * w.kapW.getD m 0 ≤ 26 * D.kap.getD m 0) && witKap D w m

/-- The majorant for `D = -y`, `0 ≤ y ≤ 19/100`, if `d^2 ≥ q / f`. -/
def majNeg (X H : Int) (w : Wit) (q f : Int) (cuts : List Int) : Bool :=
  X == 2 * H && (decide (0 < w.j1 ∧ 0 < q) && (decide (0 < f) && posOn X H 5
    (match (pk X).of [w.j2, -w.j3] with
    | N => (pk X).add ((pk X).mul ((pk X).mul N ((pk X).add ((pk X).of [2 * w.j1]) ((pk X).mul ((pk X).of [0, -1]) N))) ((pk X).of [q, 4 * f]))
        ((pk X).of [-4 * f * w.j1 ^ 2])) 1000 0 cuts && decide (190 ≤ last 0 cuts)))

/-- The majorant for `D ≥ 0`, if `q0 / f ≤ d^2 ≤ q1 / f`. -/
def majPos (X H : Int) (w : Wit) (q0 q1 f : Int) (cuts : List Int) : Bool :=
  X == 2 * H && (decide (0 < q0) && (decide (0 < f) && (decide (q1 < 4 * f) && (posOn X H 9
    (match (pk X).of [w.j0, w.j1, w.j2, w.j3], (pk X).of [315844, 1000000] with
    | J, C => (pk X).add ((pk X).mul ((pk X).mul J J) ((pk X).smul f ((pk X).add ((pk X).of [4 * 1000000 * 315844 * q0 * (4 * f - q1)])
        ((pk X).add ((pk X).smul (-4 * f * (4 * f - q1)) ((pk X).mul C C)) ((pk X).of [0, 0, -4 * 1000000 ^ 2 * f * q0])))))
        ((pk X).of [0, 0, -(1000000 ^ 2 * w.j1 ^ 2 * q1 * q0 * (4 * f - q1))])) 1000000 0 cuts &&
    decide (1000000 * q1 ≤ 2 * f * (315844 + last 0 cuts))))))

end T28.Two
