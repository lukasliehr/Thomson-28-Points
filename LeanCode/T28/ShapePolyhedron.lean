import T28.ShapeDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The polyhedron of the configuration

This file proves that the convex hull of `X(a, b, c, d)` has the 28 points of the configuration as
vertices, the 78 edges of the list `edges` and, as faces, the 52 triangles of the list `triangles`
(`T28.Shape.polyhedron`). The proof uses only that `a`, `b`, `c` and `d` lie in intervals of length
`0.001`.

1. The table `Z` contains the coordinates of the 28 points, multiplied by `1000` and rounded. The
   coordinates of `X(a, b, c, d)` differ from it by at most `1` (`near`).
2. The orientation of four points `i`, `j`, `k`, `l` is the determinant of the differences
   `j - i`, `k - i`, `l - i`. The integer `lower i j k l` is computed from the table and is a lower
   bound for it (`orient_pos`).
3. For each of the 52 triangles all other points lie on one side of its plane, so that it is a face.
   Every edge and every point is the intersection of two of the triangles, and the sum of two
   supporting functions belongs to the intersection of two faces.
4. If `i` and `j` do not form an edge, then `j - i` is a combination with positive coefficients of
   three linearly independent differences `p - i`, `q - i`, `r - i`; the coefficients are quotients
   of orientations. So no face contains `i` and `j`. Three points of which every two form an edge
   form one of the 52 triangles, and there are no four points of which every two form an edge. So
   there are no other faces.

The facts about the table and about the two lists are finite; the kernel evaluates them.
-/

noncomputable section

namespace T28.Shape

namespace Poly

/-! ## The table of the coordinates -/

/-- The coordinates of the 28 points, multiplied by `1000` and rounded. -/
def Z : Fin 28 → Fin 3 → ℤ :=
  ![![577, 577, 577], ![577, -577, -577], ![-577, 577, -577], ![-577, -577, 577],
    ![-575, 208, 791], ![-575, -208, -791], ![575, 208, -791], ![575, -208, 791],
    ![791, -575, 208], ![791, 575, -208], ![-791, -575, -208], ![-791, 575, 208],
    ![208, 791, -575], ![208, -791, 575], ![-208, 791, 575], ![-208, -791, -575],
    ![315, 943, 110], ![315, -943, -110], ![-315, 943, -110], ![-315, -943, 110],
    ![110, 315, 943], ![110, -315, -943], ![-110, 315, -943], ![-110, -315, 943],
    ![943, 110, 315], ![943, -110, -315], ![-943, 110, -315], ![-943, -110, 315]]

/-- Bounds for `1 / √N`. -/
theorem inv_sqrt_bounds {N lo hi : ℝ} (hN : 0 < N) (hhi : 0 ≤ hi) (h1 : lo ^ 2 * N ≤ 1)
    (h2 : 1 ≤ hi ^ 2 * N) : lo ≤ (√N)⁻¹ ∧ (√N)⁻¹ ≤ hi := by
  rw [← Real.sqrt_inv]
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨hhi, ?_⟩⟩
  · rw [← one_div, le_div_iff₀ hN]
    exact h1
  · rw [← one_div, div_le_iff₀ hN]
    exact h2

/-- Bounds for a product of two numbers in intervals of nonnegative numbers. -/
theorem mul_bounds {r t r₀ r₁ t₀ t₁ : ℝ} (hr : r₀ ≤ r ∧ r ≤ r₁) (ht : t₀ ≤ t ∧ t ≤ t₁)
    (r0 : 0 ≤ r₀) (t0 : 0 ≤ t₀) : r₀ * t₀ ≤ r * t ∧ r * t ≤ r₁ * t₁ :=
  ⟨mul_le_mul hr.1 ht.1 t0 (r0.trans hr.1),
    mul_le_mul hr.2 ht.2 (t0.trans ht.1) (r0.trans (hr.1.trans hr.2))⟩

set_option maxHeartbeats 1000000 in
/-- The coordinates of `X(a, b, c, d)`, multiplied by `1000`, differ from the table by at most
`1`. -/
theorem near {a b c d : ℝ} (ha : -0.727 ≤ a ∧ a ≤ -0.726) (hb : 0.262 ≤ b ∧ b ≤ 0.263)
    (hc : 0.334 ≤ c ∧ c ≤ 0.335) (hd : 0.116 ≤ d ∧ d ≤ 0.117) (i : Fin 28) (k : Fin 3) :
    |1000 * X a b c d i k - Z i k| ≤ 1 := by
  have ha' : 0.726 ≤ -a ∧ -a ≤ 0.727 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have aa := mul_bounds ha' ha' (by norm_num) (by norm_num)
  have bb := mul_bounds hb hb (by norm_num) (by norm_num)
  have cc := mul_bounds hc hc (by norm_num) (by norm_num)
  have dd := mul_bounds hd hd (by norm_num) (by norm_num)
  -- the squares of the three lengths
  obtain ⟨L, hL⟩ : ∃ L, L = (1 : ℝ) + 1 + 1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + a ^ 2 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + c ^ 2 + d ^ 2 := ⟨_, rfl⟩
  have L1 : (1 : ℝ) + 1 + 1 = L := hL.symm
  have M1 : 1 + a ^ 2 + b ^ 2 = M := hM.symm
  have M2 : a ^ 2 + b ^ 2 + 1 = M := by rw [hM]; ring
  have M3 : b ^ 2 + 1 + a ^ 2 = M := by rw [hM]; ring
  have N1 : c ^ 2 + 1 + d ^ 2 = N := by rw [hN]; ring
  have N2 : d ^ 2 + c ^ 2 + 1 = N := by rw [hN]; ring
  have N3 : 1 + d ^ 2 + c ^ 2 = N := by rw [hN]; ring
  have M4 : 1.5957 ≤ M ∧ M ≤ 1.5977 := by rw [hM]; constructor <;> linarith [aa.1, aa.2, bb.1, bb.2]
  have N4 : 1.125 ≤ N ∧ N ≤ 1.126 := by rw [hN]; constructor <;> linarith [cc.1, cc.2, dd.1, dd.2]
  -- the coordinates of the three points `(1, 1, 1)`, `(a, b, 1)`, `(c, 1, d)`
  have l := inv_sqrt_bounds (N := L) (lo := 0.577) (hi := 0.5775) (by rw [hL]; norm_num)
    (by norm_num) (by rw [hL]; norm_num) (by rw [hL]; norm_num)
  have m := inv_sqrt_bounds (N := M) (lo := 0.7911) (hi := 0.7917) (by linarith [M4.1])
    (by norm_num) (by linarith [M4.2]) (by linarith [M4.1])
  have n := inv_sqrt_bounds (N := N) (lo := 0.9423) (hi := 0.9429) (by linarith [N4.1])
    (by norm_num) (by linarith [N4.2]) (by linarith [N4.1])
  have ma := mul_bounds m ha' (by norm_num) (by norm_num)
  have mb := mul_bounds m hb (by norm_num) (by norm_num)
  have nc := mul_bounds n hc (by norm_num) (by norm_num)
  have nd := mul_bounds n hd (by norm_num) (by norm_num)
  clear aa bb cc dd hL hM hN M4 N4 ha ha' hb hc hd
  norm_num at l m n ma mb nc nd
  obtain ⟨l1, l2⟩ := l
  obtain ⟨m1, m2⟩ := m
  obtain ⟨n1, n2⟩ := n
  obtain ⟨ma1, ma2⟩ := ma
  obtain ⟨mb1, mb2⟩ := mb
  obtain ⟨nc1, nc2⟩ := nc
  obtain ⟨nd1, nd2⟩ := nd
  rw [abs_le]
  fin_cases i <;> fin_cases k <;>
    simp [X, direction, Z, L1, M1, M2, M3, N1, N2, N3] <;> clear L1 M1 M2 M3 N1 N2 N3 <;>
    constructor <;> linarith

/-! ## Orientations -/

/-- The determinant of the matrix with the rows `(x₀, x₁, x₂)`, `(y₀, y₁, y₂)`, `(z₀, z₁, z₂)`. -/
def det (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : ℝ) : ℝ :=
  x₀ * y₁ * z₂ + x₁ * y₂ * z₀ + x₂ * y₀ * z₁ +
    -x₀ * y₂ * z₁ + -x₁ * y₀ * z₂ + -x₂ * y₁ * z₀

/-- The orientation of the points `i`, `j`, `k`, `l` of `P`. -/
def orient (P : Fin 28 → Point) (i j k l : Fin 28) : ℝ :=
  det (P j 0 - P i 0) (P j 1 - P i 1) (P j 2 - P i 2) (P k 0 - P i 0) (P k 1 - P i 1)
    (P k 2 - P i 2) (P l 0 - P i 0) (P l 1 - P i 1) (P l 2 - P i 2)

/-- A lower bound for a product of three real numbers that differ from the integers `x`, `y`, `z` by
at most `2`. -/
def lowerProd (x y z : ℤ) : ℤ :=
  x * y * z - ((x.natAbs + 2) * (y.natAbs + 2) * (z.natAbs + 2) - x.natAbs * y.natAbs * z.natAbs)

/-- A lower bound for the determinant of a real matrix whose entries differ from the given integers
by at most `2`. -/
def lowerDet (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : ℤ) : ℤ :=
  lowerProd x₀ y₁ z₂ + lowerProd x₁ y₂ z₀ + lowerProd x₂ y₀ z₁ +
    lowerProd (-x₀) y₂ z₁ + lowerProd (-x₁) y₀ z₂ + lowerProd (-x₂) y₁ z₀

/-- The table `Z` as one natural number, whose digits in base `4096` are the numbers
`Z i k + 1000`. -/
def packed : ℕ :=
  (List.finRange 28).foldr (fun i m => (List.finRange 3).foldr
    (fun k m => 4096 * m + (Z i k + 1000).toNat) m) 0

/-- The entry `Z i k` of the table, read from the number `packed`. -/
def coord (i : Fin 28) (k : Fin 3) : ℤ :=
  ((packed / 2 ^ (12 * (3 * i.val + k.val)) % 4096 : ℕ) : ℤ) - 1000

theorem coord_eq : ∀ i k, coord i k = Z i k := by
  decide +kernel

/-- A lower bound for `10 ^ 9` times the orientation of the points `i`, `j`, `k`, `l`, from the
table. -/
def lower (i j k l : Fin 28) : ℤ :=
  lowerDet (coord j 0 - coord i 0) (coord j 1 - coord i 1) (coord j 2 - coord i 2)
    (coord k 0 - coord i 0) (coord k 1 - coord i 1) (coord k 2 - coord i 2)
    (coord l 0 - coord i 0) (coord l 1 - coord i 1) (coord l 2 - coord i 2)

theorem lowerProd_le {u v w : ℝ} {x y z : ℤ} (hu : |u - x| ≤ 2) (hv : |v - y| ≤ 2)
    (hw : |w - z| ≤ 2) : (lowerProd x y z : ℝ) ≤ u * v * w := by
  have v1 : |v| ≤ |(y : ℝ)| + 2 := by linarith [abs_sub_abs_le_abs_sub v y]
  have w1 : |w| ≤ |(z : ℝ)| + 2 := by linarith [abs_sub_abs_le_abs_sub w z]
  have key : |u * v * w - x * y * z| ≤ (|(x : ℝ)| + 2) * (|(y : ℝ)| + 2) * (|(z : ℝ)| + 2) -
      |(x : ℝ)| * |(y : ℝ)| * |(z : ℝ)| := by
    calc |u * v * w - x * y * z|
        = |(u - x) * v * w + x * (v - y) * w + x * y * (w - z)| := by congr 1; ring
      _ ≤ |(u - x) * v * w| + |x * (v - y) * w| + |x * y * (w - z)| := abs_add_three _ _ _
      _ = |u - x| * |v| * |w| + |(x : ℝ)| * |v - y| * |w| + |(x : ℝ)| * |(y : ℝ)| * |w - z| := by
        simp only [abs_mul]
      _ ≤ 2 * (|(y : ℝ)| + 2) * (|(z : ℝ)| + 2) + |(x : ℝ)| * 2 * (|(z : ℝ)| + 2) +
          |(x : ℝ)| * |(y : ℝ)| * 2 := by gcongr
      _ = _ := by ring
  have h := (abs_le.1 key).1
  simp only [lowerProd, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Nat.cast_natAbs, Int.cast_abs, Int.cast_id]
  linarith

/-- If the lower bound from the table is positive, then the orientation is positive. -/
theorem orient_pos {P : Fin 28 → Point} (hP : ∀ i k, |1000 * P i k - Z i k| ≤ 1) {i j k l : Fin 28}
    (h : 0 < lower i j k l) : 0 < orient P i j k l := by
  have e : ∀ p m, |(1000 * P p m - 1000 * P i m) - ((Z p m - Z i m : ℤ) : ℝ)| ≤ 2 := by
    intro p m
    have h1 := abs_le.1 (hP p m)
    have h2 := abs_le.1 (hP i m)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith
  have e' : ∀ p m, |-(1000 * P p m - 1000 * P i m) - ((-(Z p m - Z i m) : ℤ) : ℝ)| ≤ 2 := by
    intro p m
    rw [Int.cast_neg, ← neg_sub', abs_neg]
    exact e p m
  have h0 : (0 : ℝ) < lower i j k l := by exact_mod_cast h
  have t1 := lowerProd_le (e j 0) (e k 1) (e l 2)
  have t2 := lowerProd_le (e j 1) (e k 2) (e l 0)
  have t3 := lowerProd_le (e j 2) (e k 0) (e l 1)
  have t4 := lowerProd_le (e' j 0) (e k 2) (e l 1)
  have t5 := lowerProd_le (e' j 1) (e k 0) (e l 2)
  have t6 := lowerProd_le (e' j 2) (e k 1) (e l 0)
  simp only [lower, lowerDet, coord_eq] at h0
  push_cast only [Int.cast_add] at h0
  have h1 : 0 < 1000 ^ 3 * orient P i j k l := by
    refine h0.trans_le ?_
    rw [orient, det]
    linarith
  exact (mul_pos_iff_of_pos_left (by norm_num)).1 h1

/-! ## Faces of a general family of 28 points -/

theorem inner_eq (u p : Point) : inner ℝ u p = u 0 * p 0 + u 1 * p 1 + u 2 * p 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- The normal vector `(P k - P i) × (P j - P i)` of the plane of the points `i`, `j`, `k`. -/
def normal (P : Fin 28 → Point) (i j k : Fin 28) : Point :=
  !₂[(P k 1 - P i 1) * (P j 2 - P i 2) - (P k 2 - P i 2) * (P j 1 - P i 1),
    (P k 2 - P i 2) * (P j 0 - P i 0) - (P k 0 - P i 0) * (P j 2 - P i 2),
    (P k 0 - P i 0) * (P j 1 - P i 1) - (P k 1 - P i 1) * (P j 0 - P i 0)]

theorem inner_normal (P : Fin 28 → Point) (i j k l : Fin 28) :
    inner ℝ (normal P i j k) (P l) = inner ℝ (normal P i j k) (P i) - orient P i j k l := by
  rw [inner_eq, inner_eq, orient, det]
  simp only [normal, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- If all other points lie on the positive side of the plane of `i`, `j`, `k`, then `i`, `j`, `k`
form a face. -/
theorem isFace_of_orient {P : Fin 28 → Point} {i j k : Fin 28}
    (h : ∀ l, l = i ∨ l = j ∨ l = k ∨ 0 < orient P i j k l) (ho : ∃ l, 0 < orient P i j k l) :
    IsFace P {i, j, k} := by
  have z1 : orient P i j k i = 0 := by rw [orient, det]; ring
  have z2 : orient P i j k j = 0 := by rw [orient, det]; ring
  have z3 : orient P i j k k = 0 := by rw [orient, det]; ring
  refine ⟨⟨i, by simp⟩, normal P i j k, inner ℝ (normal P i j k) (P i), ?_, fun l => ?_⟩
  · intro hu
    obtain ⟨l, hl⟩ := ho
    have e := inner_normal P i j k l
    rw [hu, inner_zero_left, inner_zero_left] at e
    linarith
  · rw [inner_normal P i j k l]
    have hm : l ∈ ({i, j, k} : Set (Fin 28)) ↔ l = i ∨ l = j ∨ l = k := by simp
    rw [hm]
    rcases h l with rfl | rfl | rfl | hl
    · simp [z1]
    · simp [z2]
    · simp [z3]
    · refine ⟨by linarith, iff_of_false (by linarith) ?_⟩
      rintro (rfl | rfl | rfl) <;> linarith

/-- The intersection of two faces, if it is not empty, is a face: the sum of two supporting
functions supports it. -/
theorem isFace_inter {P : Fin 28 → Point} {S T : Set (Fin 28)} (hS : IsFace P S) (hT : IsFace P T)
    (hne : (S ∩ T).Nonempty) (hu : ∃ i, i ∉ S) : IsFace P (S ∩ T) := by
  obtain ⟨-, u, c, -, h⟩ := hS
  obtain ⟨-, v, d, -, h'⟩ := hT
  refine ⟨hne, u + v, c + d, ?_, fun i => ?_⟩
  · intro h0
    obtain ⟨m, hm, hm'⟩ := hne
    obtain ⟨i, hi⟩ := hu
    have e : ∀ l, inner ℝ u (P l) + inner ℝ v (P l) = 0 := fun l => by
      rw [← inner_add_left, h0, inner_zero_left]
    have e1 := e m
    rw [(h m).2.2 hm, (h' m).2.2 hm'] at e1
    exact hi ((h i).2.1 (le_antisymm (h i).1 (by linarith [e i, (h' i).1])))
  · rw [inner_add_left, Set.mem_inter_iff, ← (h i).2, ← (h' i).2]
    have h1 := (h i).1
    have h2 := (h' i).1
    exact ⟨by linarith, fun e => ⟨by linarith, by linarith⟩, fun e => by rw [e.1, e.2]⟩

/-- If `j - i` is a combination with positive coefficients of the three linearly independent
differences `p - i`, `q - i`, `r - i`, then no face contains `i` and `j`. -/
theorem not_mem_of_orient {P : Fin 28 → Point} {i j p q r : Fin 28} (h0 : 0 < orient P i p q r)
    (h1 : 0 < orient P i j q r) (h2 : 0 < orient P i p j r) (h3 : 0 < orient P i p q j)
    {S : Set (Fin 28)} (hS : IsFace P S) (hi : i ∈ S) (hj : j ∈ S) : False := by
  obtain ⟨-, u, c, hu, h⟩ := hS
  have ei := (h i).2.2 hi
  have ej := (h j).2.2 hj
  have up := (h p).1
  have uq := (h q).1
  have ur := (h r).1
  rw [← ei] at ej up uq ur
  rw [inner_eq, inner_eq] at ej up uq ur
  -- Cramer's rule
  have cr : orient P i j q r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P p 0 + u 1 * P p 1 + u 2 * P p 2)) +
      orient P i p j r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P q 0 + u 1 * P q 1 + u 2 * P q 2)) +
      orient P i p q j * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P r 0 + u 1 * P r 1 + u 2 * P r 2)) = 0 := by
    have e : orient P i p q r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P j 0 + u 1 * P j 1 + u 2 * P j 2)) = 0 := by rw [ej]; ring
    rw [← e]
    simp only [orient, det]
    ring
  have t1 := mul_nonneg h1.le (sub_nonneg.2 up)
  have t2 := mul_nonneg h2.le (sub_nonneg.2 uq)
  have t3 := mul_nonneg h3.le (sub_nonneg.2 ur)
  rw [add_eq_zero_iff_of_nonneg (add_nonneg t1 t2) t3, add_eq_zero_iff_of_nonneg t1 t2] at cr
  have z1 := (mul_eq_zero.1 cr.1.1).resolve_left h1.ne'
  have z2 := (mul_eq_zero.1 cr.1.2).resolve_left h2.ne'
  have z3 := (mul_eq_zero.1 cr.2).resolve_left h3.ne'
  -- the vector `u` is orthogonal to three linearly independent vectors
  refine hu ?_
  have k0 : orient P i p q r * u 0 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 1 - P i 1) * (P r 2 - P i 2) - (P q 2 - P i 2) * (P r 1 - P i 1)) * z1
      - ((P r 1 - P i 1) * (P p 2 - P i 2) - (P r 2 - P i 2) * (P p 1 - P i 1)) * z2
      - ((P p 1 - P i 1) * (P q 2 - P i 2) - (P p 2 - P i 2) * (P q 1 - P i 1)) * z3
  have k1 : orient P i p q r * u 1 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 2 - P i 2) * (P r 0 - P i 0) - (P q 0 - P i 0) * (P r 2 - P i 2)) * z1
      - ((P r 2 - P i 2) * (P p 0 - P i 0) - (P r 0 - P i 0) * (P p 2 - P i 2)) * z2
      - ((P p 2 - P i 2) * (P q 0 - P i 0) - (P p 0 - P i 0) * (P q 2 - P i 2)) * z3
  have k2 : orient P i p q r * u 2 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 0 - P i 0) * (P r 1 - P i 1) - (P q 1 - P i 1) * (P r 0 - P i 0)) * z1
      - ((P r 0 - P i 0) * (P p 1 - P i 1) - (P r 1 - P i 1) * (P p 0 - P i 0)) * z2
      - ((P p 0 - P i 0) * (P q 1 - P i 1) - (P p 1 - P i 1) * (P q 0 - P i 0)) * z3
  ext m
  fin_cases m
  · exact (mul_eq_zero.1 k0).resolve_left h0.ne'
  · exact (mul_eq_zero.1 k1).resolve_left h0.ne'
  · exact (mul_eq_zero.1 k2).resolve_left h0.ne'

/-! ## The finite facts about the table and the lists

The lists `edges` and `triangles` are coded by natural numbers, so that the kernel finds out quickly
whether a pair or a triple belongs to them. -/

/-- The number with the binary digit `1` at the places in the list `w`. -/
def bits (w : List ℕ) : ℕ := w.foldr (fun j m => 2 ^ j ||| m) 0

theorem testBit_bits (w : List ℕ) (j : ℕ) : (bits w).testBit j = true ↔ j ∈ w := by
  induction w with
  | nil => simp [bits]
  | cons i w ih =>
    change (2 ^ i ||| bits w).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_iff,
      List.mem_cons, eq_comm]

/-- The list `edges` as a number: the pair `(i, j)` has the place `28 i + j`. -/
def edgeBits : ℕ := bits (edges.map fun e => 28 * e.1.val + e.2.val)

/-- The list `triangles` as a number: the triple `(i, j, k)` has the place `784 i + 28 j + k`. -/
def triangleBits : ℕ := bits (triangles.map fun t => 784 * t.1.val + 28 * t.2.1.val + t.2.2.val)

/-- The pair `(i, j)` belongs to the list `edges`. -/
def isEdge (i j : Fin 28) : Bool := edgeBits.testBit (28 * i.val + j.val)

/-- The triple `(i, j, k)` belongs to the list `triangles`. -/
def isTriangle (i j k : Fin 28) : Bool :=
  triangleBits.testBit (784 * i.val + 28 * j.val + k.val)

theorem isEdge_iff (i j : Fin 28) : isEdge i j = true ↔ (i, j) ∈ edges := by
  rw [isEdge, edgeBits, testBit_bits, List.mem_map]
  constructor
  · rintro ⟨⟨p, q⟩, h, e⟩
    have e' : 28 * p.val + q.val = 28 * i.val + j.val := e
    obtain rfl : p = i := Fin.ext (by omega)
    obtain rfl : q = j := Fin.ext (by omega)
    exact h
  · exact fun h => ⟨_, h, rfl⟩

theorem isTriangle_iff (i j k : Fin 28) : isTriangle i j k = true ↔ (i, j, k) ∈ triangles := by
  rw [isTriangle, triangleBits, testBit_bits, List.mem_map]
  constructor
  · rintro ⟨⟨p, q, r⟩, h, e⟩
    have e' : 784 * p.val + 28 * q.val + r.val = 784 * i.val + 28 * j.val + k.val := e
    obtain rfl : p = i := Fin.ext (by omega)
    obtain rfl : q = j := Fin.ext (by omega)
    obtain rfl : r = k := Fin.ext (by omega)
    exact h
  · exact fun h => ⟨_, h, rfl⟩

/-- The three corners of the triangle `t` as a number. -/
def corners (t : Fin 28 × Fin 28 × Fin 28) : ℕ := bits [t.1.val, t.2.1.val, t.2.2.val]

theorem mem_corners (t : Fin 28 × Fin 28 × Fin 28) (l : Fin 28) :
    (corners t).testBit l.val = true ↔ l = t.1 ∨ l = t.2.1 ∨ l = t.2.2 := by
  rw [corners, testBit_bits]
  simp [Fin.ext_iff]

/-- The integer `z` is positive. -/
def isPositive : ℤ → Bool
  | .ofNat n => Nat.blt 0 n
  | .negSucc _ => false

theorem isPositive_iff (z : ℤ) : isPositive z = true ↔ 0 < z := by
  cases z with
  | ofNat n => simp [isPositive]
  | negSucc n => simp [isPositive]

/-- The labels `0, …, 27`. -/
def labels : List (Fin 28) := List.finRange 28

/-- For each of the 52 triangles all other points lie on one side of its plane. -/
theorem triangle_side : ∀ t ∈ triangles,
    (∀ l : Fin 28, (corners t).testBit l = true ∨ 0 < lower t.1 t.2.1 t.2.2 l) ∨
      (∀ l : Fin 28, (corners t).testBit l = true ∨ 0 < lower t.1 t.2.2 t.2.1 l) := by
  have h : (triangles.all fun t =>
      (labels.all fun l => (corners t).testBit l || isPositive (lower t.1 t.2.1 t.2.2 l)) ||
        labels.all fun l => (corners t).testBit l || isPositive (lower t.1 t.2.2 t.2.1 l)) =
      true := by
    decide +kernel
  simpa only [List.all_eq_true, Bool.or_eq_true, isPositive_iff, labels, List.mem_finRange,
    true_imp_iff] using h

/-- Every triangle leaves out one of the points. -/
theorem triangle_other : ∀ t ∈ triangles, ∃ l : Fin 28, (corners t).testBit l = false := by
  have h : (triangles.all fun t => labels.any fun l => !(corners t).testBit l) = true := by
    decide +kernel
  simpa only [List.all_eq_true, List.any_eq_true, Bool.not_eq_true', labels, List.mem_finRange,
    true_and] using h

/-- Every edge is the intersection of two of the triangles. -/
theorem edge_inter : ∀ e ∈ edges, ∃ s ∈ triangles, ∃ t ∈ triangles,
    corners s &&& corners t = bits [e.1.val, e.2.val] := by
  have h : (edges.all fun e => triangles.any fun s =>
      Nat.beq (corners s &&& bits [e.1.val, e.2.val]) (bits [e.1.val, e.2.val]) &&
        triangles.any fun t => Nat.beq (corners s &&& corners t) (bits [e.1.val, e.2.val])) =
      true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  intro e he
  obtain ⟨s, hs, -, t, ht, h1⟩ := h e he
  exact ⟨s, hs, t, ht, h1⟩

/-- Every point is the intersection of two of the triangles. -/
theorem vertex_inter : ∀ i : Fin 28, ∃ s ∈ triangles, ∃ t ∈ triangles,
    corners s &&& corners t = bits [i.val] := by
  have h : (labels.all fun i => triangles.any fun s => triangles.any fun t =>
      Nat.beq (corners s &&& corners t) (bits [i.val])) = true := by
    decide +kernel
  simpa only [List.all_eq_true, List.any_eq_true, Nat.beq_eq, labels, List.mem_finRange,
    true_imp_iff] using h

/-- The points that form an edge with the point `i`, in their cyclic order around `i`. -/
def neighbours : Fin 28 → List (Fin 28) :=
  ![[7, 24, 9, 16, 14, 20], [6, 25, 8, 17, 15, 21], [5, 26, 11, 18, 12, 22],
    [4, 27, 10, 19, 13, 23], [3, 23, 20, 14, 11, 27], [2, 22, 21, 15, 10, 26],
    [1, 21, 22, 12, 9, 25], [0, 20, 23, 13, 8, 24], [1, 25, 24, 7, 13, 17],
    [0, 24, 25, 6, 12, 16], [3, 27, 26, 5, 15, 19], [2, 26, 27, 4, 14, 18],
    [2, 18, 16, 9, 6, 22], [3, 19, 17, 8, 7, 23], [0, 16, 18, 11, 4, 20],
    [1, 17, 19, 10, 5, 21], [0, 9, 12, 18, 14], [1, 8, 13, 19, 15],
    [2, 11, 14, 16, 12], [3, 10, 15, 17, 13], [0, 14, 4, 23, 7],
    [1, 15, 5, 22, 6], [2, 12, 6, 21, 5], [3, 13, 7, 20, 4],
    [0, 7, 8, 25, 9], [1, 6, 9, 24, 8], [2, 5, 10, 27, 11],
    [3, 4, 11, 26, 10]]

/-- If `i < j` do not form an edge, then `j - i` is a combination with positive coefficients of the
differences `p - i`, `q - i`, `r - i` for three neighbours `p`, `q`, `r` of `i`. -/
theorem not_edge : ∀ i j : Fin 28, i < j → isEdge i j = true ∨ ∃ p q r, 0 < lower i p q r ∧
    0 < lower i j q r ∧ 0 < lower i p j r ∧ 0 < lower i p q j := by
  have h : (labels.all fun i => labels.all fun j => !Nat.blt i j || (isEdge i j ||
      (neighbours i).any fun p => (neighbours i).any fun q => isPositive (lower i p q j) &&
        (neighbours i).any fun r => isPositive (lower i j q r) && (isPositive (lower i p j r) &&
          isPositive (lower i p q r)))) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    isPositive_iff, labels, List.mem_finRange, true_imp_iff] at h
  intro i j hij
  rcases h i j with h | h | ⟨p, -, q, -, h3, r, -, h1, h2, h0⟩
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq] at h
    exact absurd hij h
  · exact Or.inl h
  · exact Or.inr ⟨p, q, r, h0, h1, h2, h3⟩

/-- Three points of which every two form an edge form one of the triangles. -/
theorem three_edges : ∀ e ∈ edges, ∀ k, isEdge e.1 k = true → isEdge e.2 k = true →
    isTriangle e.1 e.2 k = true := by
  have h : (edges.all fun e => labels.all fun k =>
      !(isEdge e.1 k && isEdge e.2 k) || isTriangle e.1 e.2 k) = true := by
    decide +kernel
  intro e he k h1 h2
  simpa [h1, h2] using List.all_eq_true.1 (List.all_eq_true.1 h e he) k (List.mem_finRange k)

/-- There are no four points of which every two form an edge. -/
theorem four_edges : ∀ t ∈ triangles, ∀ l, isEdge t.1 l = true → isEdge t.2.1 l = true →
    isEdge t.2.2 l = false := by
  have h : (triangles.all fun t => labels.all fun l =>
      !(isEdge t.1 l && (isEdge t.2.1 l && isEdge t.2.2 l))) = true := by
    decide +kernel
  intro t ht l h1 h2
  simpa [h1, h2] using List.all_eq_true.1 (List.all_eq_true.1 h t ht) l (List.mem_finRange l)

end Poly

open Poly in
/-- **The polyhedron.** The faces of the convex hull of `X(a, b, c, d)` are the 28 points, the 78
edges and the 52 triangles of the lists, and no other sets. -/
theorem polyhedron {a b c d : ℝ} (ha : -0.727 ≤ a ∧ a ≤ -0.726) (hb : 0.262 ≤ b ∧ b ≤ 0.263)
    (hc : 0.334 ≤ c ∧ c ≤ 0.335) (hd : 0.116 ≤ d ∧ d ≤ 0.117) : IsPolyhedron (X a b c d) := by
  have hP := near ha hb hc hd
  generalize X a b c d = P at hP
  -- the 52 triangles are faces
  have tri : ∀ t ∈ triangles, IsFace P {t.1, t.2.1, t.2.2} := by
    intro t ht
    obtain ⟨l, hl⟩ := triangle_other t ht
    rcases triangle_side t ht with h | h
    · refine isFace_of_orient (fun l => ?_) ⟨l, orient_pos hP ((h l).resolve_left (by simp [hl]))⟩
      rcases h l with h' | h'
      · rw [mem_corners] at h'
        tauto
      · exact Or.inr (Or.inr (Or.inr (orient_pos hP h')))
    · rw [show ({t.1, t.2.1, t.2.2} : Set (Fin 28)) = {t.1, t.2.2, t.2.1} by rw [Set.pair_comm]]
      refine isFace_of_orient (fun l => ?_) ⟨l, orient_pos hP ((h l).resolve_left (by simp [hl]))⟩
      rcases h l with h' | h'
      · rw [mem_corners] at h'
        tauto
      · exact Or.inr (Or.inr (Or.inr (orient_pos hP h')))
  -- so are the nonempty intersections of two of them
  have inter : ∀ s ∈ triangles, ∀ t ∈ triangles, ∀ w : List ℕ,
      corners s &&& corners t = bits w → ∀ S : Set (Fin 28), S.Nonempty →
      (∀ l : Fin 28, l ∈ S ↔ l.val ∈ w) → IsFace P S := by
    intro s hs t ht w h S hne hS
    have e : S = {s.1, s.2.1, s.2.2} ∩ {t.1, t.2.1, t.2.2} := by
      ext l
      rw [hS l, ← testBit_bits, ← h, Nat.testBit_and, Bool.and_eq_true, mem_corners, mem_corners]
      simp
    obtain ⟨l, hl⟩ := triangle_other s hs
    rw [e] at hne ⊢
    refine isFace_inter (tri s hs) (tri t ht) hne ⟨l, fun hl' => ?_⟩
    rw [(mem_corners s l).2 (by simpa using hl')] at hl
    exact absurd hl (by simp)
  intro S
  constructor
  · intro hS
    -- two points of a face form an edge
    have adj : ∀ i ∈ S, ∀ j ∈ S, i < j → (i, j) ∈ edges := by
      intro i hi j hj hij
      rcases not_edge i j hij with h | ⟨p, q, r, h0, h1, h2, h3⟩
      · exact (isEdge_iff i j).1 h
      · exact (not_mem_of_orient (orient_pos hP h0) (orient_pos hP h1) (orient_pos hP h2)
          (orient_pos hP h3) hS hi hj).elim
    -- the labels of the face in increasing order
    classical
    obtain ⟨w, hw, hs⟩ : ∃ w : List (Fin 28), w.Pairwise (· < ·) ∧ ∀ l, l ∈ S ↔ l ∈ w :=
      ⟨(List.finRange 28).filter (· ∈ S), (List.pairwise_lt_finRange 28).filter _, by simp⟩
    match w, hw, hs with
    | [], _, hs =>
      obtain ⟨i, hi⟩ := hS.1
      simpa using (hs i).1 hi
    | [i], _, hs => exact Or.inl ⟨i, by ext l; rw [hs]; simp⟩
    | [i, j], hw, hs =>
      have h1 : i < j := by simpa using hw
      exact Or.inr (Or.inl ⟨i, j, adj i ((hs i).2 (by simp)) j ((hs j).2 (by simp)) h1,
        by ext l; rw [hs]; simp⟩)
    | [i, j, k], hw, hs =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] at hw
      have mi := (hs i).2 (by simp)
      have mj := (hs j).2 (by simp)
      have mk := (hs k).2 (by simp)
      have ht := three_edges (i, j) (adj i mi j mj hw.1.1) k
        ((isEdge_iff i k).2 (adj i mi k mk hw.1.2)) ((isEdge_iff j k).2 (adj j mj k mk hw.2))
      exact Or.inr (Or.inr ⟨i, j, k, (isTriangle_iff i j k).1 ht, by ext l; rw [hs]; simp⟩)
    | i :: j :: k :: m :: w, hw, hs =>
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hw
      have mi := (hs i).2 (by simp)
      have mj := (hs j).2 (by simp)
      have mk := (hs k).2 (by simp)
      have mm := (hs m).2 (by simp)
      have ht := three_edges (i, j) (adj i mi j mj hw.1.1) k
        ((isEdge_iff i k).2 (adj i mi k mk hw.1.2.1)) ((isEdge_iff j k).2 (adj j mj k mk hw.2.1.1))
      have hf := four_edges (i, j, k) ((isTriangle_iff i j k).1 ht) m
        ((isEdge_iff i m).2 (adj i mi m mm hw.1.2.2.1))
        ((isEdge_iff j m).2 (adj j mj m mm hw.2.1.2.1))
      exact absurd ((isEdge_iff k m).2 (adj k mk m mm hw.2.2.1.1)) (by simp [hf])
  · rintro (⟨i, rfl⟩ | ⟨i, j, h, rfl⟩ | ⟨i, j, k, h, rfl⟩)
    · obtain ⟨s, hs, t, ht, h⟩ := vertex_inter i
      exact inter s hs t ht _ h _ ⟨i, rfl⟩ (by simp [Fin.ext_iff])
    · obtain ⟨s, hs, t, ht, h⟩ := edge_inter (i, j) h
      exact inter s hs t ht _ h _ ⟨i, by simp⟩ (by simp [Fin.ext_iff])
    · exact tri (i, j, k) h

end T28.Shape
