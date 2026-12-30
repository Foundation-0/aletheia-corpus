module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneCountDefs
public import AbcConjecture.Foundations.HarderNarasimhan.GradedFiber
public import AbcConjecture.Foundations.HarderNarasimhan.StrongCurve
public import AbcConjecture.Foundations.HarderNarasimhan.PlaneCount.Means
import AbcConjecture.Foundations.Preliminaries.Filtrations.GradingInvariants

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
namespace PlaneCount
open HCone HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem inner_strongFiber_of_keeps {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : Fil.Opp n n')
    (hk : ∀ v ∈ N, Fil.Keeps n n' (z v)) (s : OnePoint K) : ip (hInf p N z s) n' = ∑ v ∈ N, ip (z v) n' := by
  have sum : ∑ v ∈ N, ip (z v) n + ∑ v ∈ N, ip (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hv => (hn.keeps_iff _).1 (hk v hv)
  linarith [hInf_pos p N z s n, hInf_pos p N z s n', hn.ip_add_ip_nonpos (hInf p N z s)]

theorem nrm_box_sq_of_keeps {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : Fil.Opp n n')
    (hk : ∀ v ∈ N, Fil.Keeps n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    nrm (hInf p N z s ⊞₂ a • n') ^ 2 = nrm (hInf p N z s' ⊞₂ a • n') ^ 2 := by
  rw [nrm_box_sq, nrm_box_sq, coneInner_smul_right, coneInner_smul_right, inner_strongFiber_of_keeps hn hk, inner_strongFiber_of_keeps hn hk,
    hInf_nrm p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]

theorem continuous_nrm_sq {X : Type*} [MetricSpace X] [HCone X] : Continuous fun x : X => nrm x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2

theorem continuous_hC (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => hC p N z := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim : Continuous fun z' : OnePoint K → M.F => ∑ v ∈ N, dist (z' v) (z v) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun z' => (isHarderNarasimhan_strongCurve p N z').dist_le (isHarderNarasimhan_strongCurve p N z)) ?_
  simpa using lim.tendsto z

theorem continuous_fib (s : OnePoint K) : Continuous fun ξ : StrongCurve₂ p M => ξ.fib s :=
  (LipschitzWith.mk_one fun ξ η => CurveFiltration.dist_fib_le ξ η s).continuous

theorem continuous_gradedFiber (f : ℕ) (s : OnePoint K) (c : Cells M) : Continuous fun ξ : StrongCurve₂ p M => ξ.curveFiltrationGradedFiber f s c :=
  (LipschitzWith.mk_one fun ξ η => CurveFiltration.dist_gradedFiber_le ξ η f s c).continuous

theorem continuous_hInf (N : Finset (OnePoint K)) (s : OnePoint K) :
    Continuous fun z : OnePoint K → M.F => hInf p N z s := by
  simp only [← hC_fib]
  exact (continuous_fib s).comp (continuous_hC N)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem continuous_onRat [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x => onRat p (y x) := continuous_pi fun _ => h _
end Continuity

variable [Algebra (ZMod p) K]

def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) : ℝ :=
  ∑ j, nrm (hC p (allRationalNodes p K) (pencilLabelsAtDirection z₀ z j)) ^ 2 + ∑ a, ∑ b, nrm (hC p (allRationalNodes p K) (pencilLabelsAtAffinePoint z a b)) ^ 2 -
    p * (nrm z₀ ^ 2 + ∑ j, ∑ a, nrm (z j a) ^ 2)

def sH (f : ℕ) (c : Cells M) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : M.F :=
  (hC p (allRationalNodes p K) (pencilLabelsAtDirection (((Lev.frob K p).Q f)⁻¹ • c.z) z j)).curveFiltrationGradedFiber f OnePoint.infty c

def rhs (f : ℕ) (c : Cells M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) : ℝ :=
  nrm (hInf p (allRationalNodes p K) (onRat p (sH f c z)) s ⊞₂ (p : ℝ≥0) • ((Lev.frob K p).Q f)⁻¹ • c.z') ^ 2

theorem continuous_star (z₀ : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => hC p (allRationalNodes p K) (pencilLabelsAtDirection z₀ z j) :=
  (continuous_hC _).comp (continuous_onRat fun t => by cases t; exacts [continuous_const, continuous_apply_apply _ _])

theorem continuous_off (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => hC p (allRationalNodes p K) (pencilLabelsAtAffinePoint z a b) :=
  (continuous_hC _).comp (continuous_onRat fun t => by cases t <;> exact continuous_apply_apply _ _)

theorem continuous_planeInequality_lhs (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => continuous_nrm_sq.comp (continuous_star z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_nrm_sq.comp (continuous_off a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
      continuous_nrm_sq.comp (continuous_apply_apply j a))))

theorem continuous_planeInequality_rhs (f : ℕ) (c : Cells M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have h : Continuous fun z => hInf p (allRationalNodes p K) (onRat p (sH f c z)) s := (continuous_hInf _ s).comp
    (continuous_onRat fun j => (continuous_gradedFiber f _ c).comp (continuous_star _ j))
  have box := continuous_box.comp
    (h.prodMk (continuous_const (y := (p : ℝ≥0) • ((Lev.frob K p).Q f)⁻¹ • c.z')))
  exact continuous_nrm_sq.comp box

theorem rhs_eq (f : ℕ) (c : Cells M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := by
  simp only [rhs, smul_smul]
  exact nrm_box_sq_of_keeps c.opp (fun v _ => CurveFiltration.keeps_curveFiltrationGradedFiber _ f _ c) _ s s'

section Mesh
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerLabel (y t) R) (e : ℕ)
include hy

theorem hInf_inv_smul (s : OnePoint K) : hInf p (allRationalNodes p K) (onRat p fun t => ((Lev.frob K p).Q e)⁻¹ • y t) s =
    ((Lev.frob K p).Q e)⁻¹ • hFin (allRationalNodes p K) (onRat p y) R (root p e s) := by
  have hQ : (Lev.frob K p).Q e = (p : ℝ≥0) ^ e := Nat.cast_pow p e
  have ne := ((Lev.frob K p).Q_pos e).ne'
  have fr := hInf_smul p (onRat p fun t => ((Lev.frob K p).Q e)⁻¹ • y t) s Finset.univ e
  simp only [← hQ, onRat, smul_inv_smul₀ ne] at fr
  rw [← hInf_int p _ (onRat p y) _ fun v _ => hy _, eq_inv_smul_iff₀ ne]
  exact fr.symm

theorem hC_inv_smul : hC p (allRationalNodes p K) (onRat p fun t => ((Lev.frob K p).Q e)⁻¹ • y t) =
    ((Lev.frob K p).Q e)⁻¹ • (ofNodes (allRationalNodes p K) (onRat p y) R).hn.toStrongCurve (Lev.frob K p) e :=
  CurveFiltration.ext_fib _ _ fun s => by rw [hC_fib, hInf_inv_smul hy, CurveFiltration.fib_smul]; rfl

theorem nrm_hC_inv_smul : nrm (hC p (allRationalNodes p K) (onRat p fun t => ((Lev.frob K p).Q e)⁻¹ • y t)) =
    ((Lev.frob K p).Q e)⁻¹ * nrm (hFin (allRationalNodes p K) (onRat p y) R OnePoint.infty) := by
  rw [nrm_hC p _ _ OnePoint.infty, hInf_inv_smul hy, nrm_smul]
  rfl
end Mesh

omit [Algebra (ZMod p) K] in
theorem gradedFiber_add {Λ : Lev K} (ξ : CurveFiltration Λ M) (f : ℕ) (s : OnePoint K) (c : Cells M) (i : ℕ) (c' : Cells M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.curveFiltrationGradedFiber (f + i) s c' = ξ.curveFiltrationGradedFiber f s c := by
  induction i generalizing c' with
  | zero => exact ξ.curveFiltrationGradedFiber_congr f s c c' 0 (by simpa [Lev.Q] using hz) (by simpa [Lev.Q] using hz')
  | succ i ih =>
    have step : ∀ x : M.F, Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • ((Λ.q ^ i : ℕ) : ℝ≥0) • x := fun x => by
      rw [smul_smul, Lev.Q, pow_succ', Nat.cast_mul]
    rw [← ih (c.smul (Λ.q ^ i)) rfl rfl, ← ξ.gradedFiber_succ (f + i)]
    refine ξ.curveFiltrationGradedFiber_congr _ s _ c' 0 ?_ ?_
    · simpa [Cells.smul, step] using hz
    · simpa [Cells.smul, step] using hz'

section Plane
variable {f i : ℕ} {c : Cells M} {P : Plane p M} (hz : P.c.z = (Lev.frob K p).Q i • c.z)
  (hz' : P.c.z' = (Lev.frob K p).Q i • c.z')

omit [Infinite K] [Algebra (ZMod p) K] in
private theorem Q_inv_smul (f i : ℕ) (x : M.F) :
    ((Lev.frob K p).Q f)⁻¹ • x = ((Lev.frob K p).Q (f + i))⁻¹ • (Lev.frob K p).Q i • x := by
  rw [smul_smul, show (Lev.frob K p).Q (f + i) = (Lev.frob K p).Q f * (Lev.frob K p).Q i by
    simp [Lev.Q, pow_add], mul_inv, inv_mul_cancel_right₀ ((Lev.frob K p).Q_pos i).ne']

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem pencilLabelsAtDirection_smul (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    pencilLabelsAtDirection (t • z₀) (fun j a => t • z j a) j = onRat p fun u => t • u.elim z₀ (z j) :=
  congrArg (onRat p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem pencilLabelsAtAffinePoint_smul (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    pencilLabelsAtAffinePoint (fun j a => t • z j a) a b = onRat p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) :=
  congrArg (onRat p) (funext fun u => by cases u <;> rfl)

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem intLab_star (P : Plane p M) (j t : OnePoint (ZMod p)) : IsIntegerLabel (t.elim P.c.z (P.z j)) P.c.R := by
  cases t
  exacts [P.c.int, P.int j _]

include hz in
theorem planeInequality_lhs_eq : lhs (((Lev.frob K p).Q f)⁻¹ • c.z) (fun j a => ((Lev.frob K p).Q (f + i))⁻¹ • P.z j a) =
    (((Lev.frob K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, nrm (P.hStar j) ^ 2 + ∑ a, ∑ b, nrm (P.hOff a b) ^ 2 -
      p * (nrm P.c.z ^ 2 + ∑ j, ∑ a, nrm (P.z j a) ^ 2)) := by
  have star := fun j => (congrArg (nrm <| hC p (allRationalNodes p K) ·) (pencilLabelsAtDirection_smul _ P.c.z P.z j)).trans
    (nrm_hC_inv_smul (intLab_star P j) (f + i))
  have off := fun a b => (congrArg (nrm <| hC p (allRationalNodes p K) ·) (pencilLabelsAtAffinePoint_smul _ P.z a b)).trans
    (nrm_hC_inv_smul (R := P.c.R) (fun t => by cases t <;> exact P.int _ _) (f + i))
  rw [Q_inv_smul f i, ← hz, lhs]
  simp only [star, off, nrm_smul, mul_pow, ← Finset.mul_sum, Plane.hStar, Plane.hOff]
  simp only [pencilLabelsAtDirection, pencilLabelsAtAffinePoint, NNReal.coe_inv]
  ring

include hz hz' in
theorem sH_plane (j : OnePoint (ZMod p)) : sH f c (fun j a => ((Lev.frob K p).Q (f + i))⁻¹ • P.z j a) j =
    ((Lev.frob K p).Q (f + i))⁻¹ • P.H j := by
  rw [sH, Q_inv_smul f i, ← hz, pencilLabelsAtDirection_smul, hC_inv_smul (intLab_star P j), CurveFiltration.gradedFiber_smul,
    ← gradedFiber_add _ f _ c i P.c hz hz', Curve.gradedFiber_toStrongCurve]
  rfl

include hz hz' in
theorem planeInequality_rhs_eq (hH : ∀ j, IsIntegerLabel (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((Lev.frob K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((Lev.frob K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * nrm P.Theta ^ 2 := by
  rw [rhs, funext (sH_plane hz hz'), hInf_inv_smul hH, Q_inv_smul f i, ← hz', smul_comm, ← smul_box, nrm_smul, mul_pow]
  rfl
end Plane

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendsto_intPart (f A : ℕ) (x : M.F) : Tendsto (fun i => ((Lev.frob K p).Q (f + i))⁻¹ •
    intPart (p ^ (f + i) * (A + i)) ((Lev.frob K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have clip : Tendsto (fun i : ℕ => dist x (x.clip (A + i : ℕ))) atTop (𝓝 0) :=
    (Fil.tendsto_dist_clip x).comp (tendsto_atTop_mono (Nat.le_add_left · A) tendsto_id)
  have mesh : Tendsto (fun i : ℕ => ((p : ℝ) ^ (f + i))⁻¹ * √M.mass) atTop (𝓝 0) := by
    have one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt one_lt).comp
      (tendsto_atTop_mono (Nat.le_add_left · f) tendsto_id)).inv_tendsto_atTop.mul_const √M.mass
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa only [add_zero] using mesh.add clip))
  have ne := ((Lev.frob K p).Q_pos (f + i)).ne'
  have round := Fil.dist_round (θ := 0) one_pos ((Lev.frob K p).Q (f + i) • x.clip (A + i : ℕ))
  refine (dist_triangle _ (x.clip (A + i : ℕ)) x).trans (add_le_add ?_ (dist_comm _ _).le)
  rw [intPart, Nat.cast_mul, show ((p ^ (f + i) : ℕ) : ℝ≥0) = (Lev.frob K p).Q (f + i) from rfl, Fil.smul_clip ne,
    ← inv_smul_smul₀ ne (x.clip (A + i : ℕ)), HCone.dist_smul, inv_smul_smul₀ ne, dist_comm]
  simp only [Lev.Q, Lev.frob, NNReal.coe_inv, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] at round ⊢
  exact mul_le_mul_of_nonneg_left (round.trans_eq (one_mul _)) (by positivity)

def approx (f : ℕ) (c : Cells M) (z : OnePoint (ZMod p) → ZMod p → M.F) (i : ℕ) : Plane p M where
  c := ⟨(c.smul (p ^ i)).z, (c.smul (p ^ i)).z', p ^ (f + i) * (c.R + i), (c.smul (p ^ i)).opp,
    (c.smul (p ^ i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a := intPart (p ^ (f + i) * (c.R + i)) ((Lev.frob K p).Q (f + i) • z j a)
  int _ _ := intLab_intPart _ _

theorem plane_inequality (count : ∀ P : Plane p M, ∑ j, nrm (P.hStar j) ^ 2 + ∑ a, ∑ b, nrm (P.hOff a b) ^ 2 -
      p * (nrm P.c.z ^ 2 + ∑ j, ∑ a, nrm (P.z j a) ^ 2) ≤ nrm P.Theta ^ 2)
    (hH : ∀ (P : Plane p M) j, IsIntegerLabel (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : Cells M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((Lev.frob K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have lim : Tendsto (fun i j a => ((Lev.frob K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendsto_intPart f c.R (z j a)
  rw [rhs_eq f c z s OnePoint.infty]
  refine le_of_tendsto_of_tendsto' (((continuous_planeInequality_lhs _).tendsto z).comp lim)
    (((continuous_planeInequality_rhs f c _).tendsto z).comp lim) fun i => ?_
  refine ((planeInequality_lhs_eq (P := approx f c z i) rfl).trans_le ?_).trans_eq (planeInequality_rhs_eq rfl rfl (hH _)).symm
  exact mul_le_mul_of_nonneg_left (count _) (sq_nonneg _)

end PlaneCount
end AbcFoundations.JetTheory
