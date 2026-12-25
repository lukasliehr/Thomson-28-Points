module

public import T28.TwoPlane

/-! The test of a node in pieces. Lean keeps all intermediate results of one theorem in memory; therefore the intervals
in `x` are divided among several theorems. -/

@[expose] public section
namespace T28.Two

/-! ### Evaluation of the numbers before they are used

The functions `frc…` do not change a value; the kernel computes their first argument once, and all later terms contain
the result. Lean finds a term by a hash value, and for a number this is its last 64 bits. The numbers here often end with
many zeros; therefore `frcM` stores `n + t` with different `t`. -/

def frcN (n : Nat) (k : Nat → Bool) : Bool :=
  match n + 1 with
  | 0 => false
  | n + 1 => k n
theorem frcN_eq (n : Nat) (k : Nat → Bool) : frcN n k = k n := rfl

def frcM (t n : Nat) (k : Nat → Bool) : Bool :=
  match n + t + 1 with
  | 0 => false
  | m + 1 => k (m - t)
theorem frcM_eq (t n : Nat) (k : Nat → Bool) : frcM t n k = k n := by
  show k (n + t - t) = k n
  rw [Nat.add_sub_cancel]

def frcI (t : Nat) (i : Int) (k : Int → Bool) : Bool :=
  match i with
  | .ofNat n => frcM t n fun n => k (.ofNat n)
  | .negSucc n => frcM t n fun n => k (.negSucc n)
theorem frcI_eq (t : Nat) (i : Int) (k : Int → Bool) : frcI t i k = k i := by
  cases i with
  | ofNat n => exact frcM_eq t n fun n => k (.ofNat n)
  | negSucc n => exact frcM_eq t n fun n => k (.negSucc n)

def frcP : Nat → Poly → (Poly → Bool) → Bool
  | _, [], k => k []
  | t, a :: l, k => frcI t a fun a => frcP (t + 1) l fun l => k (a :: l)
theorem frcP_eq (l : Poly) (t : Nat) (k : Poly → Bool) : frcP t l k = k l := by
  induction l generalizing t k with
  | nil => rfl
  | cons a l ih => rw [frcP, frcI_eq, ih]

def frcPs : Nat → List Poly → (List Poly → Bool) → Bool
  | _, [], k => k []
  | t, a :: l, k => frcP t a fun a => frcPs (t + 64) l fun l => k (a :: l)
theorem frcPs_eq (l : List Poly) (t : Nat) (k : List Poly → Bool) : frcPs t l k = k l := by
  induction l generalizing t k with
  | nil => rfl
  | cons a l ih => rw [frcPs, frcP_eq, ih]

def frcK (t : Nat) (a : PK) (k : PK → Bool) : Bool := frcI t a.v fun v => frcM t a.b fun b => k ⟨v, b⟩
theorem frcK_eq (t : Nat) (a : PK) (k : PK → Bool) : frcK t a k = k a := by rw [frcK, frcI_eq, frcM_eq]

def frcL : Nat → List PK → (List PK → Bool) → Bool
  | _, [], k => k []
  | t, a :: l, k => frcK t a fun a => frcL (t + 1) l fun l => k (a :: l)
theorem frcL_eq (l : List PK) (t : Nat) (k : List PK → Bool) : frcL t l k = k l := by
  induction l generalizing t k with
  | nil => rfl
  | cons a l ih => rw [frcL, frcK_eq, ih]

def frcR : Nat → List (List PK) → (List (List PK) → Bool) → Bool
  | _, [], k => k []
  | t, a :: l, k => frcL t a fun a => frcR (t + 64) l fun l => k (a :: l)
theorem frcR_eq (l : List (List PK)) (t : Nat) (k : List (List PK) → Bool) : frcR t l k = k l := by
  induction l generalizing t k with
  | nil => rfl
  | cons a l ih => rw [frcR, frcL_eq, ih]

def frcB : Nat → List Ball → (List Ball → Bool) → Bool
  | _, [], k => k []
  | t, a :: l, k => frcK t a.g0 fun x => frcK (t + 1) a.g1 fun y => frcK (t + 2) a.g2 fun z => frcB (t + 3) l fun l => k (⟨x, y, z⟩ :: l)
theorem frcB_eq (l : List Ball) (t : Nat) (k : List Ball → Bool) : frcB t l k = k l := by
  induction l generalizing t k with
  | nil => rfl
  | cons a l ih => rw [frcB, frcK_eq, frcK_eq, frcK_eq, ih]

def frcT : Nat → List (Nat × Nat) → (List (Nat × Nat) → Bool) → Bool
  | _, [], k => k []
  | t, a :: l, k => frcM t a.1 fun x => frcM t a.2 fun y => frcT (t + 1) l fun l => k ((x, y) :: l)
theorem frcT_eq (l : List (Nat × Nat)) (t : Nat) (k : List (Nat × Nat) → Bool) : frcT t l k = k l := by
  induction l generalizing t k with
  | nil => rfl
  | cons a l ih => rw [frcT, frcM_eq, frcM_eq, ih]

/-! ### The rows with shifts in place of multiplications, in pairs -/

theorem ipow_add (x : Int) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ n ih => rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]
theorem ipow_mul (x : Int) (m n : Nat) : (x ^ m) ^ n = x ^ (m * n) := by
  induction n with
  | zero => rw [Nat.mul_zero, Int.pow_zero, Int.pow_zero]
  | succ n ih => rw [Int.pow_succ, ih, Nat.mul_succ, ipow_add]

/-- `shf (2 ^ k)` -/
def shl (k : Nat) (a : PK) : PK :=
  ⟨match a.v with
    | .ofNat n => .ofNat (Nat.shiftLeft n k)
    | .negSucc n => Int.negOfNat (Nat.shiftLeft (n + 1) k), a.b⟩
theorem shl_eq (k : Nat) (a : PK) : shl k a = shf (2 ^ k) a := by
  obtain ⟨v, b⟩ := a
  unfold shl shf
  congr 1
  have e : ∀ n : Nat, ((Nat.shiftLeft n k : Nat) : Int) = 2 ^ k * (n : Int) := fun n => by
    rw [show Nat.shiftLeft n k = n * 2 ^ k from Nat.shiftLeft_eq n k, Int.natCast_mul, Int.natCast_pow, Int.mul_comm]; rfl
  cases v with
  | ofNat n => exact e n
  | negSucc n =>
    show Int.negOfNat (Nat.shiftLeft (n + 1) k) = 2 ^ k * Int.negSucc n
    rw [Int.negOfNat_eq, Int.negSucc_eq, Int.mul_neg]
    exact congrArg Neg.neg (e (n + 1))

def zipS (X : Int) (k : Nat) : List PK → List PK → List PK
  | w :: ws, s :: ss => (pk X).add w (shl k s) :: zipS X k ws ss
  | ws, [] => ws
  | [], _ => []
theorem zipS_eq (X : Int) (k : Nat) (a b : List PK) : zipS X k a b = zipShift X (2 ^ k) a b := by
  induction a generalizing b with
  | nil => cases b <;> simp only [zipS, zipShift]
  | cons x a ih => cases b with
    | nil => simp only [zipS, zipShift]
    | cons y b => simp only [zipS, zipShift, shl_eq, ih]

def pairs (X : Int) (k : Nat) : List (List PK) → List (List PK)
  | a :: b :: l => zipS X k a b :: pairs X k l
  | l => l
/-- `allRows` for at most `2 ^ n` rows (more rows are possible) -/
def rowsP (X : Int) : Nat → Nat → List (List PK) → List PK
  | 0, k, l => allRows X (2 ^ k) l
  | n + 1, k, l => rowsP X n (k + k) (pairs X k l)

theorem zip_len (X M : Int) (a b : List PK) : (zipShift X M a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp only [zipShift]
  | cons x a ih => cases b with
    | nil => simp only [zipShift]
    | cons y b => simp only [zipShift, List.length_cons, ih]
theorem zip_assoc (X M : Int) : ∀ a b c : List PK, a.length = b.length →
    zipShift X (M * M) (zipShift X M a b) c = zipShift X M a (zipShift X M b c)
  | [], [], c, _ => by cases c <;> simp only [zipShift]
  | x :: a, y :: b, [], _ => by simp only [zipShift]
  | x :: a, y :: b, z :: c, h => by
    simp only [zipShift, zip_assoc X M a b c (Nat.succ.inj h)]
    congr 1
    simp only [pk, shf, PK.mk.injEq]
    exact ⟨by rw [Int.mul_add, Int.add_assoc, Int.mul_assoc], Nat.add_assoc _ _ _⟩
theorem pairs_ok (X : Int) (k N : Nat) : ∀ l : List (List PK), (∀ w ∈ l, w.length = N) →
    allRows X (2 ^ (k + k)) (pairs X k l) = allRows X (2 ^ k) l ∧ ∀ w ∈ pairs X k l, w.length = N
  | [], h => ⟨rfl, h⟩
  | [a], h => ⟨by simp only [pairs, allRows, zipShift], h⟩
  | a :: b :: l, h => by
    obtain ⟨e, i⟩ := pairs_ok X k N l fun w m => h w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨?_, fun w m => ?_⟩
    · simp only [pairs, allRows, e, zipS_eq]
      rw [ipow_add]; exact zip_assoc X _ a b _ (ha.trans hb.symm)
    · rcases List.mem_cons.mp m with rfl | m
      · rw [zipS_eq, zip_len, ha]
      · exact i w m
theorem rowsP_eq (X : Int) (N : Nat) : ∀ (n k : Nat) (l : List (List PK)), (∀ w ∈ l, w.length = N) → rowsP X n k l = allRows X (2 ^ k) l
  | 0, _, _, _ => rfl
  | n + 1, k, l, h => by
    obtain ⟨e, i⟩ := pairs_ok X k N l h
    rw [rowsP, rowsP_eq X N n (k + k) _ i, e]

theorem rowW_len (X : Int) (A : PK) (ds : List PK) (p : PK) : (rowW X A ds p).length = ds.length := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih => simp only [rowW, List.length_cons, ih]
theorem rowTab_len (X : Int) (dp : List PK) (l : List Nat) (a : Nat) : ∀ w ∈ rowTab X dp a l, w.length = dp.length := by
  induction l generalizing a with
  | nil => intro w m; cases m
  | cons b l ih =>
    intro w m
    rcases List.mem_cons.mp m with rfl | m
    · exact rowW_len _ _ _ _
    · exact ih b w m

def ballS (X : Int) (k : Nat) (g : Poly × Poly × Poly) : Nat → List (List PK) → List Ball
  | _, [] => []
  | j, w :: l => ⟨shl j (dotP X g.1 w), shl j (dotP X g.2.1 w), shl j (dotP X g.2.2 w)⟩ :: ballS X k g (j + k) l
theorem ballS_eq (X : Int) (k : Nat) (g : Poly × Poly × Poly) (l : List (List PK)) (j : Nat) :
    ballS X k g j l = ballTab X (2 ^ k) g (2 ^ j) l := by
  induction l generalizing j with
  | nil => rfl
  | cons w l ih => simp only [ballS, ballTab, shl_eq, ih, ipow_add]

def cellF (H Z : Nat) (U : List PK) (J : Nat) (W : List (List Nat)) : Bool :=
  match toN Z U with
  | (P, ok) => frcT 1 P fun P => ok && cellN H Z P J W
theorem cellF_eq (H Z : Nat) (U : List PK) (J : Nat) (W : List (List Nat)) : cellF H Z U J W = cellT H Z U J W := by
  unfold cellF cellT; exact frcT_eq _ _ _

/-- `cellsOK` with evaluated numbers -/
def cellsF (X : Int) (H Z : Nat) (U : List PK) (T : List Ball) (B m e : Nat) :
    Nat → List Nat → List (List (Nat × Nat × Nat)) → Bool
  | _, [], _ => true
  | a, b :: l, mu =>
    Nat.blt a b && (Nat.blt ((a + b + 2 * e) ^ m) B &&
      (frcL 1 (yadd X U (match mu with | [] => [] | s :: _ => cellM X a b e T s)) (fun V => cellF H Z V (m + 1)
        (cellW B (m + 1) (a + b * B) (e + e * B) m 0)) &&
      cellsF X H Z U T B m e b l (match mu with | [] => [] | _ :: t => t)))
theorem cellsF_eq (X : Int) (H Z : Nat) (U : List PK) (T : List Ball) (B m e : Nat) :
    ∀ (l : List Nat) (a : Nat) (mu : List (List (Nat × Nat × Nat))), cellsF X H Z U T B m e a l mu = cellsOK X H Z U T B m e a l mu
  | [], _, _ => rfl
  | b :: l, a, [] => by simp only [cellsF, cellsOK, frcL_eq, cellF_eq, cellsF_eq X H Z U T B m e l]
  | b :: l, a, _ :: _ => by simp only [cellsF, cellsOK, frcL_eq, cellF_eq, cellsF_eq X H Z U T B m e l]

/-- `boxesOK` with evaluated numbers -/
def boxesF (v vx n1 L d rc : Nat) (rl : List Nat) (e xc : Nat) (xl : List Nat) (mus : List (List (Nat × Nat × Nat)))
    (Q : List Poly) (g : Poly × Poly × Poly) : Bool :=
  frcN (2 ^ v) fun H => frcI 1 (2 * 2 ^ v) fun X => frcN ((v + 1) * n1) fun k =>
    frcR 1 (rowTab X (powD X ((pk X).of [Int.ofNat d, Int.ofNat d]) (n1 - 1)) rc rl) fun R => frcL 1 (rowsP X 8 k R) fun W =>
      lenOK n1 Q && (lenOK n1 [g.1, g.2.1, g.2.2] && (Nat.ble Q.length (L + 1) && (Nat.ble 3 L &&
        frcN (H * (((2 * H) ^ (n1 * rl.length) - 1) / (2 * H - 1))) fun Z => frcL 1 (Q.map fun q => dotP X q W) fun U =>
          frcB 1 (ballS X k g 0 R) fun T => cellsF X H Z U T (2 * 2 ^ vx) L e xc xl mus)))
theorem boxesF_eq (v vx n1 L d rc : Nat) (rl : List Nat) (e xc : Nat) (xl : List Nat) (mus : List (List (Nat × Nat × Nat)))
    (Q : List Poly) (g : Poly × Poly × Poly) : boxesF v vx n1 L d rc rl e xc xl mus Q g = boxesOK v vx n1 L d rc rl e xc xl mus Q g := by
  have p : ((2 : Int) * 2 ^ v) ^ n1 = 2 ^ ((v + 1) * n1) := by
    rw [← ipow_mul, Int.pow_succ, Int.mul_comm 2]
  unfold boxesF
  simp only [frcN_eq, frcI_eq, frcR_eq, frcL_eq, frcB_eq, cellsF_eq, ballS_eq, rowsP_eq _ _ 8 _ _ (rowTab_len _ _ _ _), ← p]
  rfl

/-- `partOK` with evaluated numbers -/
def partF (D : Node) (xc : Nat) (xl : List Nat) (mus : List (List (Nat × Nat × Nat))) : Bool :=
  geoOK D && match freeQ D with
  | (Q, ok) => frcPs 1 Q fun Q => ok && match scaleP D.E (ballQ D) with
    | (g0, g1, g2) => frcP 1 g0 fun g0 => frcP 1 g1 fun g1 => frcP 1 g2 fun g2 =>
      boxesF D.v D.vx (2 * D.L + 4) D.L D.d D.rc D.rl D.e xc xl mus Q (g0, g1, g2)
theorem partF_eq (D : Node) (xc : Nat) (xl : List Nat) (mus : List (List (Nat × Nat × Nat))) : partF D xc xl mus = partOK D xc xl mus := by
  unfold partF partOK
  simp only [frcPs_eq, frcP_eq, boxesF_eq]

/-! ### Pieces -/

/-- The test for `c` intervals in `x` after the first `a`. -/
def nodePart (a c : Nat) (D : Node) : Bool :=
  partF D (lastN D.xc (D.xl.take a)) ((D.xl.drop a).take c) ((D.mus.drop a).take c)

theorem cells_append {X : Int} {H Z : Nat} {U : List PK} {T : List Ball} {B m e : Nat} :
    ∀ (l l' : List Nat) (a : Nat) (mu : List (List (Nat × Nat × Nat))), cellsOK X H Z U T B m e a l (mu.take l.length) = true →
      cellsOK X H Z U T B m e (lastN a l) l' (mu.drop l.length) = true → cellsOK X H Z U T B m e a (l ++ l') mu = true
  | [], _, _, _, _, h => h
  | b :: l, l', a, [], h, g => by
    simp only [List.cons_append, cellsOK, Bool.and_eq_true, List.take_nil] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, cells_append l l' b [] (by rw [List.take_nil]; exact h.2.2.2)
      (by rw [List.drop_nil] at g ⊢; exact g)⟩
  | b :: l, l', a, s :: t, h, g => by
    simp only [List.cons_append, cellsOK, Bool.and_eq_true, List.length_cons, List.take_succ_cons] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, cells_append l l' b t h.2.2.2 g⟩

theorem part_append {D : Node} {a : Nat} {l l' : List Nat} {mu : List (List (Nat × Nat × Nat))}
    (h : partOK D a l (mu.take l.length) = true) (g : partOK D (lastN a l) l' (mu.drop l.length) = true) :
    partOK D a (l ++ l') mu = true := by
  have h' : (geoOK D && ((freeQ D).2 && boxesOK D.v D.vx (2 * D.L + 4) D.L D.d D.rc D.rl D.e a l (mu.take l.length) (freeQ D).1
    (scaleP D.E (ballQ D)))) = true := h
  have g' : (geoOK D && ((freeQ D).2 && boxesOK D.v D.vx (2 * D.L + 4) D.L D.d D.rc D.rl D.e (lastN a l) l' (mu.drop l.length) (freeQ D).1
    (scaleP D.E (ballQ D)))) = true := g
  show (geoOK D && ((freeQ D).2 && boxesOK D.v D.vx (2 * D.L + 4) D.L D.d D.rc D.rl D.e a (l ++ l') mu (freeQ D).1
    (scaleP D.E (ballQ D)))) = true
  simp only [boxesOK, Bool.and_eq_true] at h' g' ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h'
  exact ⟨h1, h2, h3, h4, h5, h6, cells_append l l' a mu h7 g'.2.2.2.2.2.2⟩

theorem lastN_append (l l' : List Nat) : ∀ a, lastN a (l ++ l') = lastN (lastN a l) l' := by
  induction l with
  | nil => intro a; rfl
  | cons b l ih => intro a; exact ih b

/-- Two neighbouring pieces. -/
theorem part_join {D : Node} (a c c' : Nat) {b s : Nat} (h : nodePart a c D = true) (g : nodePart b c' D = true) (e1 : a + c = b) (e2 : c + c' = s)
    (len : b ≤ D.xl.length) :
    nodePart a s D = true := by
  subst e1; subst e2
  unfold nodePart at h g ⊢; rw [partF_eq] at h g ⊢
  have e : ((D.xl.drop a).take c).length = c := by rw [List.length_take, List.length_drop]; omega
  rw [List.take_add, lastN_append, ← List.drop_drop, ← List.drop_drop] at g
  rw [List.take_add]
  refine part_append ?_ ?_
  · rw [e, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]; exact h
  · rw [e, List.drop_take, Nat.add_sub_cancel_left]; exact g

theorem fst_of {D : Node} {k : Nat} (h : nodePart 0 k D = true) : nodeFst k D = true := by
  unfold nodePart at h; rw [partF_eq] at h; exact h
theorem snd_of {D : Node} {k c : Nat} (h : nodePart k c D = true) (l : D.xl.length ≤ k + c) (l' : D.mus.length ≤ k + c) : nodeSnd k D = true := by
  unfold nodePart at h; rw [partF_eq] at h
  have e : (D.xl.drop k).take c = D.xl.drop k := List.take_of_length_le (by rw [List.length_drop]; omega)
  have e' : (D.mus.drop k).take c = D.mus.drop k := List.take_of_length_le (by rw [List.length_drop]; omega)
  rw [e, e'] at h; exact h

end T28.Two
