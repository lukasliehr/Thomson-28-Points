import T28.RefKernel
import CAP.Interval.Ball
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The jets of `T28/RefKernel.lean` over the real numbers: they contain the derivatives, and the balls contain them. -/

namespace T28.Ref
open CAP CAP.Interval
noncomputable section

def realO : Ops ℝ := ⟨fun n => (n : ℝ), (· + ·), (· - ·), (· * ·), (·⁻¹), Real.sqrt⟩

/-- Four parameters. -/
abbrev P4 := Fin 4 → ℝ

/-- The jet contains the derivatives of its components of order at most one, along every curve. -/
def Smooth (f : P4 → J ℝ) (p : P4) : Prop :=
  ∀ (γ : ℝ → P4) (e : P4) (s : ℝ), γ s = p → (∀ k, HasDerivAt (fun t => γ t k) (e k) s) →
    HasDerivAt (fun t => (f (γ t)).v) ((f p).a * e 0 + (f p).b * e 1 + (f p).c * e 2 + (f p).d * e 3) s ∧
    HasDerivAt (fun t => (f (γ t)).a) ((f p).aa * e 0 + (f p).ab * e 1 + (f p).ac * e 2 + (f p).ad * e 3) s ∧
    HasDerivAt (fun t => (f (γ t)).b) ((f p).ab * e 0 + (f p).bb * e 1 + (f p).bc * e 2 + (f p).bd * e 3) s ∧
    HasDerivAt (fun t => (f (γ t)).c) ((f p).ac * e 0 + (f p).bc * e 1 + (f p).cc * e 2 + (f p).cd * e 3) s ∧
    HasDerivAt (fun t => (f (γ t)).d) ((f p).ad * e 0 + (f p).bd * e 1 + (f p).cd * e 2 + (f p).dd * e 3) s

variable {f g : P4 → J ℝ} {p : P4}

theorem smooth_cst (c : ℝ) : Smooth (fun _ => jcst realO c) p := by
  intro γ e s _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (hasDerivAt_const s _).congr_deriv (by simp [jcst, realO])

theorem smooth_var (k : Fin 4) (e0 e1 e2 e3 : ℕ) (h : ∀ e : P4, e0 * e 0 + e1 * e 1 + e2 * e 2 + e3 * e 3 = e k) :
    Smooth (fun p => jvar realO (p k) e0 e1 e2 e3) p := by
  intro γ e s _ hd
  refine ⟨(hd k).congr_deriv (h e).symm, ?_, ?_, ?_, ?_⟩ <;>
    exact (hasDerivAt_const s _).congr_deriv (by simp [jvar, realO])

theorem Smooth.add (hf : Smooth f p) (hg : Smooth g p) : Smooth (fun p => jadd realO (f p) (g p)) p := by
  intro γ e s hp h
  obtain ⟨f0, f1, f2, f3, f4⟩ := hf γ e s hp h
  obtain ⟨g0, g1, g2, g3, g4⟩ := hg γ e s hp h
  exact ⟨(f0.fun_add g0).congr_deriv (by simp only [jadd, jmap, realO]; ring),
    (f1.fun_add g1).congr_deriv (by simp only [jadd, jmap, realO]; ring),
    (f2.fun_add g2).congr_deriv (by simp only [jadd, jmap, realO]; ring),
    (f3.fun_add g3).congr_deriv (by simp only [jadd, jmap, realO]; ring),
    (f4.fun_add g4).congr_deriv (by simp only [jadd, jmap, realO]; ring)⟩

theorem Smooth.sub (hf : Smooth f p) (hg : Smooth g p) : Smooth (fun p => jsub realO (f p) (g p)) p := by
  intro γ e s hp h
  obtain ⟨f0, f1, f2, f3, f4⟩ := hf γ e s hp h
  obtain ⟨g0, g1, g2, g3, g4⟩ := hg γ e s hp h
  exact ⟨(f0.fun_sub g0).congr_deriv (by simp only [jsub, jmap, realO]; ring),
    (f1.fun_sub g1).congr_deriv (by simp only [jsub, jmap, realO]; ring),
    (f2.fun_sub g2).congr_deriv (by simp only [jsub, jmap, realO]; ring),
    (f3.fun_sub g3).congr_deriv (by simp only [jsub, jmap, realO]; ring),
    (f4.fun_sub g4).congr_deriv (by simp only [jsub, jmap, realO]; ring)⟩

theorem Smooth.mul (hf : Smooth f p) (hg : Smooth g p) : Smooth (fun p => jmul realO (f p) (g p)) p := by
  intro γ e s hp h
  obtain ⟨f0, f1, f2, f3, f4⟩ := hf γ e s hp h
  obtain ⟨g0, g1, g2, g3, g4⟩ := hg γ e s hp h
  subst hp
  refine ⟨(f0.fun_mul g0).congr_deriv ?_, ((f1.fun_mul g0).fun_add (f0.fun_mul g1)).congr_deriv ?_,
    ((f2.fun_mul g0).fun_add (f0.fun_mul g2)).congr_deriv ?_, ((f3.fun_mul g0).fun_add (f0.fun_mul g3)).congr_deriv ?_,
    ((f4.fun_mul g0).fun_add (f0.fun_mul g4)).congr_deriv ?_⟩ <;>
  · simp only [jmul, mul1, mul2, realO]
    ring

theorem Smooth.inv (hf : Smooth f p) (h0 : (f p).v ≠ 0) : Smooth (fun p => jinv realO (f p)) p := by
  intro γ e s hp h
  obtain ⟨f0, f1, f2, f3, f4⟩ := hf γ e s hp h
  subst hp
  have i1 := f0.fun_inv h0
  have z (t : ℝ → ℝ) (t' : ℝ) (ht : HasDerivAt t t' s) :=
    (hasDerivAt_const s ((0 : ℕ) : ℝ)).fun_sub (ht.fun_mul (i1.fun_mul i1))
  refine ⟨i1.congr_deriv ?_, (z _ _ f1).congr_deriv ?_, (z _ _ f2).congr_deriv ?_, (z _ _ f3).congr_deriv ?_,
    (z _ _ f4).congr_deriv ?_⟩ <;>
  · simp only [jinv, jinvAux, inv1, inv2, realO, Nat.cast_ofNat, Nat.cast_zero]
    field_simp
    ring

theorem Smooth.sqrt (hf : Smooth f p) (h0 : 0 < (f p).v) : Smooth (fun p => jsqrt realO (f p)) p := by
  intro γ e s hp h
  obtain ⟨f0, f1, f2, f3, f4⟩ := hf γ e s hp h
  subst hp
  have r0 : Real.sqrt (f (γ s)).v ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have i1 := f0.sqrt h0.ne'
  have i2 := (i1.const_mul ((2 : ℕ) : ℝ)).fun_inv (by simpa using r0)
  refine ⟨i1.congr_deriv ?_, (f1.fun_mul i2).congr_deriv ?_, (f2.fun_mul i2).congr_deriv ?_, (f3.fun_mul i2).congr_deriv ?_,
    (f4.fun_mul i2).congr_deriv ?_⟩ <;>
  · simp only [jsqrt, jsqrtAux, sqrt2J, realO, Nat.cast_ofNat]
    field_simp
    try ring

/-! ## Balls -/

theorem frcB_eq {β : Type} (x : Ball) (F : Ball → β) : frcB x F = F x := by
  obtain ⟨b, r, f⟩ := x
  cases f <;> rfl

theorem jforce_eq (u : J Ball) : jforce u = u := by simp only [jforce, frcB_eq]

variable {q B : ℕ}

theorem fenc_nat (n : ℕ) : FEnc q B ((ballO q B).nat n) (n : ℝ) := by
  intro _
  have h := nat_sound q B n
  rw [← Nat.shiftLeft_eq] at h
  exact h

/-- The balls contain the jet. -/
structure JRel (q B : ℕ) (u : J Ball) (w : J ℝ) : Prop where
  v : FEnc q B u.v w.v
  a : FEnc q B u.a w.a
  b : FEnc q B u.b w.b
  c : FEnc q B u.c w.c
  d : FEnc q B u.d w.d
  aa : FEnc q B u.aa w.aa
  ab : FEnc q B u.ab w.ab
  ac : FEnc q B u.ac w.ac
  ad : FEnc q B u.ad w.ad
  bb : FEnc q B u.bb w.bb
  bc : FEnc q B u.bc w.bc
  bd : FEnc q B u.bd w.bd
  cc : FEnc q B u.cc w.cc
  cd : FEnc q B u.cd w.cd
  dd : FEnc q B u.dd w.dd

/-- The balls contain the jet, and an accepted value implies that the jet contains the derivatives. -/
structure Has (q B : ℕ) (u : J Ball) (f : P4 → J ℝ) (p : P4) : Prop where
  rel : JRel q B u (f p)
  smooth : u.v.2.2 = true → Smooth f p

variable {u w : J Ball}

theorem has_cst {c : Ball} {r : ℝ} (h : FEnc q B c r) : Has q B (jcst (ballO q B) c) (fun _ => jcst realO r) p :=
  have z := fenc_nat (q := q) (B := B) 0
  ⟨⟨h, z, z, z, z, z, z, z, z, z, z, z, z, z, z⟩, fun _ => smooth_cst r⟩

theorem has_nat (n : ℕ) : Has q B (jnat (ballO q B) n) (fun _ => jnat realO n) p := has_cst (fenc_nat n)

theorem has_var {c : Ball} (k : Fin 4) {e0 e1 e2 e3 : ℕ} (h : FEnc q B c (p k))
    (he : ∀ e : P4, e0 * e 0 + e1 * e 1 + e2 * e 2 + e3 * e 3 = e k) :
    Has q B (jvar (ballO q B) c e0 e1 e2 e3) (fun p => jvar realO (p k) e0 e1 e2 e3) p :=
  have z := fenc_nat (q := q) (B := B) 0
  ⟨⟨h, fenc_nat e0, fenc_nat e1, fenc_nat e2, fenc_nat e3, z, z, z, z, z, z, z, z, z, z⟩, fun _ => smooth_var k e0 e1 e2 e3 he⟩

theorem Has.add (h : Has q B u f p) (k : Has q B w g p) :
    Has q B (jadd (ballO q B) u w) (fun p => jadd realO (f p) (g p)) p :=
  let H := h.rel
  let K := k.rel
  ⟨⟨fadd_sound H.v K.v, fadd_sound H.a K.a, fadd_sound H.b K.b, fadd_sound H.c K.c, fadd_sound H.d K.d,
    fadd_sound H.aa K.aa, fadd_sound H.ab K.ab, fadd_sound H.ac K.ac, fadd_sound H.ad K.ad, fadd_sound H.bb K.bb,
    fadd_sound H.bc K.bc, fadd_sound H.bd K.bd, fadd_sound H.cc K.cc, fadd_sound H.cd K.cd, fadd_sound H.dd K.dd⟩,
   fun t => (h.smooth (fadd_flag t).1).add (k.smooth (fadd_flag t).2)⟩

theorem Has.sub (h : Has q B u f p) (k : Has q B w g p) :
    Has q B (jsub (ballO q B) u w) (fun p => jsub realO (f p) (g p)) p :=
  let H := h.rel
  let K := k.rel
  ⟨⟨fsub_sound H.v K.v, fsub_sound H.a K.a, fsub_sound H.b K.b, fsub_sound H.c K.c, fsub_sound H.d K.d,
    fsub_sound H.aa K.aa, fsub_sound H.ab K.ab, fsub_sound H.ac K.ac, fsub_sound H.ad K.ad, fsub_sound H.bb K.bb,
    fsub_sound H.bc K.bc, fsub_sound H.bd K.bd, fsub_sound H.cc K.cc, fsub_sound H.cd K.cd, fsub_sound H.dd K.dd⟩,
   fun t => (h.smooth (fsub_flag t).1).sub (k.smooth (fsub_flag t).2)⟩

section
variable {x y xi yi xj yj xij yij : Ball} {r s ri si rj sj rij sij : ℝ}
theorem mul1_sound (h : FEnc q B x r) (k : FEnc q B y s) (hi : FEnc q B xi ri) (ki : FEnc q B yi si) :
    FEnc q B (mul1 (ballO q B) x y xi yi) (mul1 realO r s ri si) := fadd_sound (fmul_sound hi k) (fmul_sound h ki)
theorem mul2_sound (h : FEnc q B x r) (k : FEnc q B y s) (hi : FEnc q B xi ri) (hj : FEnc q B xj rj) (ki : FEnc q B yi si)
    (kj : FEnc q B yj sj) (hh : FEnc q B xij rij) (kk : FEnc q B yij sij) :
    FEnc q B (mul2 (ballO q B) x y xi xj yi yj xij yij) (mul2 realO r s ri rj si sj rij sij) :=
  fadd_sound (fadd_sound (fmul_sound hh k) (fadd_sound (fmul_sound hi kj) (fmul_sound hj ki))) (fmul_sound h kk)
theorem inv1_sound (h : FEnc q B y s) (hi : FEnc q B xi ri) : FEnc q B (inv1 (ballO q B) y xi) (inv1 realO s ri) :=
  fsub_sound (fenc_nat 0) (fmul_sound hi h)
theorem inv2_sound (h : FEnc q B x r) (k : FEnc q B y s) (hi : FEnc q B xi ri) (hj : FEnc q B xj rj) (hh : FEnc q B xij rij) :
    FEnc q B (inv2 (ballO q B) x y xi xj xij) (inv2 realO r s ri rj rij) :=
  fsub_sound (fmul_sound (fenc_nat 2) (fmul_sound (fmul_sound hi hj) (fmul_sound k h))) (fmul_sound hh k)
theorem sqrt2J_sound (h : FEnc q B x r) (k : FEnc q B y s) (hi : FEnc q B xi ri) (hj : FEnc q B xj rj) (hh : FEnc q B xij rij) :
    FEnc q B (sqrt2J (ballO q B) x y xi xj xij) (sqrt2J realO r s ri rj rij) :=
  fsub_sound (fmul_sound hh h) (fmul_sound k (fmul_sound hi (fmul_sound hj h)))
end

theorem Has.mul (h : Has q B u f p) (k : Has q B w g p) :
    Has q B (jmul (ballO q B) u w) (fun p => jmul realO (f p) (g p)) p :=
  let H := h.rel
  let K := k.rel
  ⟨⟨fmul_sound H.v K.v, mul1_sound H.v K.v H.a K.a, mul1_sound H.v K.v H.b K.b, mul1_sound H.v K.v H.c K.c, mul1_sound H.v K.v H.d K.d,
    mul2_sound H.v K.v H.a H.a K.a K.a H.aa K.aa, mul2_sound H.v K.v H.a H.b K.a K.b H.ab K.ab,
    mul2_sound H.v K.v H.a H.c K.a K.c H.ac K.ac, mul2_sound H.v K.v H.a H.d K.a K.d H.ad K.ad,
    mul2_sound H.v K.v H.b H.b K.b K.b H.bb K.bb, mul2_sound H.v K.v H.b H.c K.b K.c H.bc K.bc,
    mul2_sound H.v K.v H.b H.d K.b K.d H.bd K.bd, mul2_sound H.v K.v H.c H.c K.c K.c H.cc K.cc,
    mul2_sound H.v K.v H.c H.d K.c K.d H.cd K.cd, mul2_sound H.v K.v H.d H.d K.d K.d H.dd K.dd⟩,
   fun t => (h.smooth (fmul_flag t).1).mul (k.smooth (fmul_flag t).2)⟩

theorem Has.inv (h : Has q B u f p) : Has q B (jinv (ballO q B) u) (fun p => jinv realO (f p)) p :=
  let H := h.rel
  let w := finv_sound H.v
  let s := fmul_sound w w
  ⟨⟨w, inv1_sound s H.a, inv1_sound s H.b, inv1_sound s H.c, inv1_sound s H.d, inv2_sound w s H.a H.a H.aa,
    inv2_sound w s H.a H.b H.ab, inv2_sound w s H.a H.c H.ac, inv2_sound w s H.a H.d H.ad, inv2_sound w s H.b H.b H.bb,
    inv2_sound w s H.b H.c H.bc, inv2_sound w s H.b H.d H.bd, inv2_sound w s H.c H.c H.cc, inv2_sound w s H.c H.d H.cd,
    inv2_sound w s H.d H.d H.dd⟩,
   fun t => (h.smooth (withFlag_ok t).2).inv (finv_ne_zero H.v t)⟩

theorem Has.sqrt (h : Has q B u f p) : Has q B (jsqrt (ballO q B) u) (fun p => jsqrt realO (f p)) p :=
  let H := h.rel
  let two := fenc_nat (q := q) (B := B) 2
  let s : FEnc q B ((ballO q B).sqrt u.v) (Real.sqrt (f p).v) := fsqrt_sound H.v
  let w := finv_sound (fmul_sound two s)
  let z := fmul_sound two (fmul_sound w w)
  ⟨⟨s, fmul_sound H.a w, fmul_sound H.b w, fmul_sound H.c w, fmul_sound H.d w, sqrt2J_sound w z H.a H.a H.aa,
    sqrt2J_sound w z H.a H.b H.ab, sqrt2J_sound w z H.a H.c H.ac, sqrt2J_sound w z H.a H.d H.ad, sqrt2J_sound w z H.b H.b H.bb,
    sqrt2J_sound w z H.b H.c H.bc, sqrt2J_sound w z H.b H.d H.bd, sqrt2J_sound w z H.c H.c H.cc, sqrt2J_sound w z H.c H.d H.cd,
    sqrt2J_sound w z H.d H.d H.dd⟩,
   fun t => (h.smooth (withFlag_ok t).2).sqrt (fsqrt_pos H.v t)⟩

theorem Has.force (h : Has q B u f p) : Has q B (jforce u) f p := (jforce_eq u).symm ▸ h

theorem has_cond (b : Bool) (h : Has q B u f p) (k : Has q B w g p) :
    Has q B (cond b u w) (fun p => cond b (f p) (g p)) p := by cases b <;> assumption

/-! ## The energy -/

/-- The inputs over the real numbers. -/
def envR (p : P4) : Env ℝ := ⟨p 0, p 1, p 2, p 3⟩

structure EnvRel (q B : ℕ) (e : Env Ball) (p : P4) : Prop where
  a : FEnc q B e.a (p 0)
  b : FEnc q B e.b (p 1)
  c : FEnc q B e.c (p 2)
  d : FEnc q B e.d (p 3)

variable {e : Env Ball}

theorem has_z (he : EnvRel q B e p) (o m : ℕ) : Has q B (bz (ballO q B) e o m) (fun p => jz realO (envR p) o m) p :=
  Has.force <| has_cond _ (has_nat 1) <|
    has_cond _ (has_cond _ (has_var 0 he.a (by intro e; simp)) (has_cond _ (has_var 1 he.b (by intro e; simp)) (has_nat 1)))
      (has_cond _ (has_var 2 he.c (by intro e; simp)) (has_cond _ (has_nat 1) (has_var 3 he.d (by intro e; simp))))

theorem has_rad (he : EnvRel q B e p) (o : ℕ) : Has q B (brad (ballO q B) e o) (fun p => jrad realO (envR p) o) p :=
  have z := has_z he o
  ((((((z 0).mul (z 0)).force.add ((z 1).mul (z 1)).force).force.add ((z 2).mul (z 2)).force).force.sqrt).force.inv).force

theorem has_pm (s : Bool) (h : Has q B u f p) (k : Has q B w g p) :
    Has q B (jpm (ballO q B) s u w) (fun p => jpm realO s (f p) (g p)) p := has_cond s (h.sub k) (h.add k)

theorem has_dot (he : EnvRel q B e p) (o r t s : ℕ) :
    Has q B (bdot (ballO q B) e o r t s) (fun p => jdot realO (envR p) o r t s) p :=
  have z := has_z he
  (((has_rad he o).mul (has_rad he r)).force.mul
    (has_pm _ (has_pm _ (has_pm _ (has_nat 0) ((z o 0).mul (z r (pl 0 t))).force).force ((z o 1).mul (z r (pl 1 t))).force).force
      ((z o 2).mul (z r (pl 2 t))).force).force).force

theorem has_term (he : EnvRel q B e p) (o r t s : ℕ) :
    Has q B (bterm (ballO q B) e o r t s) (fun p => jterm realO (envR p) o r t s) p :=
  ((has_nat 2).sub ((has_nat 2).mul (has_dot he o r t s)).force).force.sqrt.force.inv.force

theorem has_sum {t : ℕ → J Ball} {s : P4 → ℕ → J ℝ} (h : ∀ k, Has q B (t k) (fun p => s p k) p) (n : ℕ) :
    Has q B (bsum (ballO q B) t n) (fun p => jsum realO (s p) n) p := by
  induction n with
  | zero => exact has_nat 0
  | succ n ih => exact (ih.add (h n)).force

theorem frcN_eq {α : Type} (v : ℕ) (F : ℕ → α) : frcN v F = F v := by
  cases v <;> exact Eq.trans rfl rfl

/-- One pair of the energy. -/
def pairR (p : P4) (i j : ℕ) : J ℝ :=
  cond (Nat.blt i j) (jterm realO (envR p) (ob i) (ob j) (tn2 i j) (sg2 i j)) (jnat realO 0)

theorem has_pair (he : EnvRel q B e p) (i j : ℕ) :
    Has q B (cond (Nat.blt i j) (frcN (ob i) fun o => frcN (ob j) fun r => frcN (tn2 i j) fun t => frcN (sg2 i j) fun s =>
      bterm (ballO q B) e o r t s) (jnat (ballO q B) 0)) (fun p => pairR p i j) p := by
  simp only [frcN_eq]
  exact has_cond _ (has_term he (ob i) (ob j) (tn2 i j) (sg2 i j)) (has_nat 0)

theorem has_energy (he : EnvRel q B e p) (n : ℕ) :
    Has q B (bsum (ballO q B) (fun i => bsum (ballO q B) (fun j => cond (Nat.blt i j)
        (frcN (ob i) fun o => frcN (ob j) fun r => frcN (tn2 i j) fun t => frcN (sg2 i j) fun s => bterm (ballO q B) e o r t s)
        (jnat (ballO q B) 0)) n) n)
      (fun p => jsum realO (fun i => jsum realO (pairR p i) n) n) p :=
  has_sum (s := fun p i => jsum realO (pairR p i) n)
    (fun i => has_sum (s := fun p j => pairR p i j) (has_pair he i) n) n

/-! ## Tests -/

theorem ltQ_sound {x : Ball} {r : ℝ} {n d : ℕ} (hd : 0 < d) (h : ltQ q B x n d = true) (hx : FEnc q B x r) :
    r < n / d := by
  rw [ltQ, Bool.and_eq_true] at h
  have hx := hx h.1
  have h2 : d * (x.1 + x.2.1) < d * B + n * 2 ^ q := by
    have := h.2; rw [Nat.blt_eq] at this; rw [← Nat.shiftLeft_eq]; exact this
  have h3 : (d : ℝ) * (x.1 + x.2.1) < d * B + n * 2 ^ q := by exact_mod_cast h2
  unfold Enc at hx
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hd'.le
  rw [lt_div_iff₀ hd']
  refine lt_of_mul_lt_mul_right ?_ hp.le
  linarith only [this, h3]

theorem gtQ_sound {x : Ball} {r : ℝ} {n d : ℕ} (hd : 0 < d) (h : gtQ q B x n d = true) (hx : FEnc q B x r) :
    (n : ℝ) / d < r := by
  rw [gtQ, Bool.and_eq_true] at h
  have hx := hx h.1
  have h2 : d * B + n * 2 ^ q + d * x.2.1 < d * x.1 := by
    have := h.2; rw [Nat.blt_eq] at this; rw [← Nat.shiftLeft_eq]; exact this
  have h3 : (d : ℝ) * B + n * 2 ^ q + d * x.2.1 < d * x.1 := by exact_mod_cast h2
  unfold Enc at hx
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hd'.le
  rw [div_lt_iff₀ hd']
  refine lt_of_mul_lt_mul_right ?_ hp.le
  linarith only [this, h3]

theorem negB_sound {x : Ball} {r : ℝ} (hx : FEnc q B x r) : FEnc q B (negB B x) (-r) := by
  have z : FEnc q B (Nat.add B 0, 0, true) (0 : ℝ) := by
    have h := fenc_nat (q := q) (B := B) 0
    rw [Nat.cast_zero] at h
    have e : (ballO q B).nat 0 = (Nat.add B 0, 0, true) :=
      congrArg (fun k => ((Nat.add B k, 0, true) : Ball)) (Nat.zero_shiftLeft q)
    exact e ▸ h
  have h := fsub_sound z hx
  rwa [zero_sub] at h

theorem absQ_sound {x : Ball} {r : ℝ} {n d : ℕ} (hd : 0 < d) (h : absQ q B x n d = true) (hx : FEnc q B x r) :
    |r| < n / d := by
  rw [absQ, Bool.and_eq_true] at h
  have h1 := ltQ_sound hd h.1 hx
  have h2 := ltQ_sound hd h.2 (negB_sound hx)
  exact abs_lt.mpr ⟨by linarith only [h2], h1⟩

theorem ivQ_sound {x : Ball} {r : ℝ} {l h : ℕ} (c : ivQ q B x l h = true) (hx : FEnc q B x r) :
    (l : ℝ) - 1000 < r ∧ r < h - 1000 := by
  have s : FEnc q B (fadd B (Nat.add B (Nat.shiftLeft 1000 q), 0, true) x) (((1000 : ℕ) : ℝ) + r) :=
    fadd_sound (fenc_nat (q := q) (B := B) 1000) hx
  rw [ivQ, Bool.and_eq_true] at c
  have h1 := gtQ_sound one_pos c.1 s
  have h2 := ltQ_sound one_pos c.2 s
  rw [Nat.cast_one, div_one] at h1 h2
  push_cast at h1 h2
  constructor <;> linarith

theorem pairsAll_sound {n : ℕ} {f : ℕ → ℕ → Bool} (h : pairsAll n f = true) {i j : ℕ} (hij : i < j) (hj : j < n) :
    f i j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : (pairsAll n f && Nat.rec (motive := fun _ => Bool) true (fun i jh => jh && f i n) n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih h'.1 hj
    · have key : ∀ m, Nat.rec (motive := fun _ => Bool) true (fun i jh => jh && f i j) m = true → ∀ i < m, f i j = true := by
        intro m
        induction m with
        | zero => intro _ i hi; omega
        | succ m im =>
          intro hm i hi
          have hm' : (Nat.rec (motive := fun _ => Bool) true (fun i jh => jh && f i j) m && f m j) = true := hm
          rw [Bool.and_eq_true] at hm'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact im hm'.1 i hi
          · exact hm'.2
      exact key j h'.2 i hij

end
end T28.Ref
