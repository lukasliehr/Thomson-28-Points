import T28.OneState

/-! # Pieces and covers of a hull: statements

A piece is a hull `R` with a number `st` that holds the allowed cells of its 78 edges (twelve bits for an edge). `Excl` and `Bound` are what the
certificates prove for a piece; `Starts` is what the search for long edges proves for a hull. The cover (`T28/CovSound.lean`) puts them together. -/
noncomputable section
namespace T28.Cov
open T28.One T28.One.K CaseGeometry

/-- No minimizer with the hull `R` has its edges in the cells of `st`. -/
def Excl (R : RW) (st : ℕ) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → Cells R st Y σ → False
/-- A minimizer with its edges in the cells of `st` is close to the products `t`: the Gram distance is below `gR / 100`. -/
def Bound (R : RW) (t : List ℕ) (st : ℕ) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → Cells R st Y σ →
    T28.pairs (fun i j => (product Y (σ i) (σ j) - tau t i j) ^ 2) < (gR : ℝ) / 100
/-- A minimizer with the hull `r` has, after a relabelling, its edges in the cells of one of the start boxes of the list. -/
def Starts (r : ℕ) (R : RW) (L : List ℕ) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, (∃ σ : Equiv.Perm Label, ∀ i j, adjacent A.mask (σ i) (σ j) = adjacent r i j) →
    ∃ c ∈ L, ∃ σ : Equiv.Perm Label, Fits R A σ ∧ Cells R c Y σ

/-- A certificate without the term of the Gram distance. -/
theorem Excl.of_piece {R : RW} {t : List ℕ} {P : PC} (h : PieceSound R t P) (n : P.n = 0) : Excl R P.st :=
  fun _ hY A _ f c => h.absurd n hY A f c
theorem Bound.of_piece {R : RW} {t : List ℕ} {P : PC} (h : PieceSound R t P) : Bound R t P.st :=
  fun _ hY A _ f c => h.near hY A f c
theorem Excl.bound {R : RW} {t : List ℕ} {st : ℕ} (h : Excl R st) : Bound R t st :=
  fun Y hY A σ f c => (h Y hY A σ f c).elim

/-- The soundness of the kernel check of a piece, without its geometric hypotheses. -/
def PieceAll : Prop := ∀ R t P, rowK R = true → pieceB R t P = true → PieceSound R t P
theorem PieceAll.excl (h : PieceAll) {R : RW} {t : List ℕ} {P : PC} (r : rowK R = true) (c : pieceB R t P = true) (n : P.n = 0) : Excl R P.st :=
  Excl.of_piece (h R t P r c) n
theorem PieceAll.bound (h : PieceAll) {R : RW} {t : List ℕ} {P : PC} (r : rowK R = true) (c : pieceB R t P = true) : Bound R t P.st :=
  Bound.of_piece (h R t P r c)
theorem pieceAll (T : PieceTheorem) (h07 : Known) : PieceAll := T h07
end T28.Cov
