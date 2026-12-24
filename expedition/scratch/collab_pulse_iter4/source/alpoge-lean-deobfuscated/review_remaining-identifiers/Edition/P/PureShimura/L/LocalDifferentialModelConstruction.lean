/- Reading edition
Proves complex-cast multiplicativity for real matrices and diagonal vanishing of the local
coordinate map, then constructs local differential ring models compatible with Wronskians
and point stabilizers.
-/

import P.PureShimura.A.AnalyticGermRingAtOrigin
import P.PureShimura.W.WronskianSlashAndTwistedAutomorphy
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.C.CayleyChartComplexProjectors
import P.PureShimura.E.ExponentialAdjointAutomorphisms

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.heightSubmodule.Q
open Matrix Complex Filter Topology PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.H PureShimura2.heightSubmodule.P
open PureShimura2.L (cayley_param_bijection lie_domain_chart_structure)
open PureShimura2.LinearGroup (chartJetDet)
variable {D : Datum2} {g g' : SquareMatrix D.n ℝ}

theorem map_ofReal_mul8 (g g' : SquareMatrix D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem map_ofReal_mul_eq_one2 (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← map_ofReal_mul8, e, Matrix.map_one _ ofReal_zero ofReal_one]
theorem isAdmissible_mul (h : hasFamilySizeWithAdvice D g) (h' : hasFamilySizeWithAdvice D g') : hasFamilySizeWithAdvice D (g * g') :=
  ⟨⟨by rw [det_mul]; exact h.1.1.mul h'.1.1, L.harm.mul h.1.2 h'.1.2⟩, fun y m => by
    rw [← mulVec_mulVec]; exact h.2 _ (h'.2 y m)⟩
theorem coord_mulVec (a : N.isAutomorphismMatrix D g) (x y : Vec2 D.n ℝ) : D.co (g *ᵥ x) (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have u := (automorphism_map_of_real a).1
  have p := automorphism_comm_projection a
  have c := L.complexify_mulVec2 g x
  generalize g.map ofReal = G at u p c
  have q : ∀ y, G * (1 - D.pm y) = (1 - D.pm (g *ᵥ y)) * G := fun y => by rw [mul_sub, sub_mul, p, mul_one, one_mul]
  have e : D.pm (g *ᵥ y) * D.pm (g *ᵥ x) + (1 - D.pm (g *ᵥ y)) * (1 - D.pm (g *ᵥ x)) =
      G * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) * G⁻¹ := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, p, q, mul_assoc _ G, mul_assoc _ G, p, q, ← mul_assoc, ← mul_assoc, ← add_mul,
      mul_nonsing_inv_cancel_right _ _ u]
  rw [Datum2.co, Datum2.co, e, c, mulVec_mulVec (permutationTags x), ← p, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ u,
    mulVec_smul]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
theorem co_self_eq_zero (x : Vec2 D.n ℝ) : D.co x x = 0 := by
  have : D.complexAdjoint x *ᵥ permutationTags x = 0 := L.ad_mulVec_self _
  rw [Datum2.co, show D.pm x *ᵥ permutationTags x = 0 by
    rw [Datum2.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this]; simp, mulVec_zero, smul_zero]

theorem exists_local_differential_model (cn : ProjectiveThetaImageInvariance) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) : ExistsLocalDifferentialModel := by
  intro D c y hy
  obtain ⟨-, -, -, -, hRest⟩ := hFinMod D c
  obtain ⟨h, h', a, a', u, rfl⟩ : ∃ h h', hasFamilySizeWithAdvice D h ∧ hasFamilySizeWithAdvice D h' ∧ h * h' = 1 ∧ y = h *ᵥ D.y₀ := by
    obtain ⟨Y, -, -, e⟩ := (cayley_param_bijection _ _ _ D.mem).2.2.2.2.2.1 y hy
    exact ⟨_, _, L.exp_ad_preserves_domain D Y, ((cn D).2.1 _ (L.exp_ad_preserves_domain D Y)).1, mul_nonsing_inv _ (L.exp_ad_preserves_domain D Y).1.1, e⟩
  have u' := mul_eq_one_comm.1 u
  obtain ⟨G, g1, g2⟩ := survives c cayley_param_bijection lie_domain_chart_structure base_point_mem_domain
  have pb := c.op.2.2.2.2
  rw [pb] at g1 g2
  obtain ⟨m0, p0, z⟩ := c.bij.2 _ base_point_mem_domain
  rw [c.op.2.2.2.1 (z.trans ((co_self_eq_zero _).trans (mulVec_zero _).symm))] at m0 p0
  have nb := (c.op.1.eventually_mem m0).mono c.bij.1
  have hAnalytic : ∀ f : relMatrix D, AnalyticOnNhd ℂ (fun v => f.1 (h *ᵥ c.pt v)) c.Ω := fun f =>
    (hRest _).1 (growth_function_comp_automorphism c cayley_param_bijection lie_domain_chart_structure a f.2).1
  obtain ⟨t, ht⟩ : ∃ t : relMatrix D →ₐ[ℂ] analyticAtOrigin c.N, ∀ f v, (t f).1 v = f.1 (h *ᵥ c.pt v) :=
    ⟨⟨⟨⟨⟨fun f => ⟨_, hAnalytic f 0 m0⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : relMatrix D, E.1 = D.idx5 (h'.map ofReal) := ⟨⟨_, matrixPointMap_mem_polyGrowth cn _⟩, rfl⟩
  have e1 : ∀ x ∈ D.X, E.1 (h *ᵥ x) * D.idx5 (h.map ofReal) x = 1 := fun x m => by
    rw [hE, ← (spliceComm cn a m).2, map_ofReal_mul_eq_one2 u', matrixPointMap_one cn m]
  obtain ⟨A, _, _, R, π, hPiSpec, lo, eq, r, sub⟩ := exists_local_germ_model c.N
  have hCompPow : ∀ k f, π.comp t E ^ k * π.comp t f = π (t (E ^ k * f)) := fun k f => by
    rw [← map_pow, ← map_mul]; rfl
  have hEvalComp : ∀ f, R.ev (π.comp t f) = f.1 (h *ᵥ D.y₀) := fun f => (r _).1.trans ((ht f 0).trans (by rw [p0]))
  refine ⟨A, _, _, R, π.comp t, π.comp t E, h.map ofReal * c.B, G * h'.map ofReal, hPiSpec, lo, ?_, ?_,
    (hEvalComp E).trans_ne (left_ne_zero_of_mul_eq_one (e1 _ base_point_mem_domain)), fun f => ⟨hEvalComp f, ?_⟩, fun k f w hw => ?_, fun g i e => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ c.B, map_ofReal_mul_eq_one2 u', Matrix.one_mul, g1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc c.B, g2, ← mul_assoc, automorphism_comm_projection a.1, mul_assoc, map_ofReal_mul_eq_one2 u, mul_one]
  · rw [← map_zero π]
    refine (eq _ _).trans ⟨fun s x m => ?_, fun s => nb.mono fun v m => (ht f v).trans (s _ (a.2 _ m.1))⟩
    have := (hAnalytic f).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected m0
      (s.mono fun v e => (ht f v).symm.trans e) (c.bij.2 _ (a'.2 x m)).1
    beta_reduce at this
    rwa [(c.bij.2 _ (a'.2 x m)).2.1, mulVec_mulVec, u, one_mulVec] at this
  · simp only [hCompPow]
    rw [show (R.cVar fun i => π (t (E ^ k * f i))) = π.mapMatrix (of fun i => Fin.cons (t (E ^ k * f i))
      fun p => partialDeriv2 p (t (E ^ k * f i))) from Matrix.ext fun i j => Fin.cases rfl (fun p => (r _).2 p) j, ← AlgHom.map_det]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ ((ev v).map_det _).symm))
    have s := wronskian_mul_comp_eq c cayley_param_bijection lie_domain_chart_structure a m.1 (growth_function_comp_automorphism c cayley_param_bijection lie_domain_chart_structure a (E ^ k).2).1 fun i => (f i).2.1
    have s' : chartJetDet c (fun i x => (E ^ k).1 (h *ᵥ x) * (f i).1 (h *ᵥ x)) (c.pt v) = ((ev v).mapMatrix (of fun i =>
        Fin.cons (t (E ^ k * f i)) fun p => partialDeriv2 p (t (E ^ k * f i)))).det := congrArg det (Matrix.ext fun i j =>
      Fin.cases (ht (E ^ k * f i) v).symm (fun p => congrArg₂ (fun F w => fderiv ℂ F w (Pi.single p 1))
        (funext (ht (E ^ k * f i))).symm m.2) j)
    rw [← s']
    rw [← hw] at s
    change _ = (E.1 (h *ᵥ c.pt v) ^ k) ^ (c.N + 1) * _ at s
    change E.1 (h *ᵥ c.pt v) ^ ((c.N + 1) * k + 1) * w.1 (h *ᵥ c.pt v) = _
    rw [pow_succ, mul_comm _ k, pow_mul, mul_right_comm, ← s, mul_assoc, mul_comm (D.idx5 _ _), e1 _ m.1, mul_one]
  · have b := isAdmissible_mul (isAdmissible_mul a' (hZero5 i)) a
    have hg : ∀ x, h *ᵥ (h' * realMatrix g * h) *ᵥ x = modularAction D g (h *ᵥ x) := fun x => by
      rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; rfl
    have hFixY0 : (h' * realMatrix g * h) *ᵥ D.y₀ = D.y₀ := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show realMatrix g *ᵥ h *ᵥ D.y₀ = _ from e, mulVec_mulVec, u', one_mulVec]
    have hAction : ∀ x ∈ D.X, D.idx5 ((h' * realMatrix g * h).map ofReal) x =
        E.1 (modularAction D g (h *ᵥ x)) * D.idx5 (ratMatrixToComplex g) (h *ᵥ x) * D.idx5 (h.map ofReal) x := fun x m => by
      rw [map_ofReal_mul8, map_ofReal_mul8, (spliceComm cn a m).2, (spliceComm cn (hZero5 i) (a.2 x m)).2, hE, realMatrix_map_ofReal2]; rfl
    rw [show G * h'.map ofReal * ratMatrixToComplex g * (h.map ofReal * c.B) = G * ((h' * realMatrix g * h).map ofReal * c.B) by
      simp only [map_ofReal_mul8, realMatrix_map_ofReal2, Matrix.mul_assoc]]
    generalize h' * realMatrix g * h = s at b hg hFixY0 hAction
    have hBMul : c.B * (G * (s.map ofReal * c.B)) = s.map ofReal * c.B := by
      have := automorphism_comm_projection b.1 D.y₀
      rw [hFixY0] at this
      rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← this, Matrix.mul_assoc, pb]
    generalize G * (s.map ofReal * c.B) = T at hBMul
    obtain ⟨ψ, s1, s2⟩ := sub T
    refine ⟨ψ, s1, fun k f f' hff => ?_⟩
    rw [hCompPow, hCompPow, s2, ← map_smul]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ (congrArg (T.det ^ k * ·) (ht _ (T *ᵥ v))).symm))
    obtain ⟨-, hbMem, hbEq⟩ := c.bij.2 _ (b.2 _ m.1)
    have hDistLe := coord_mulVec b.1 D.y₀ (c.pt v)
    rw [hFixY0, ← hbEq, ← (c.bij.2 _ m.1).2.2, m.2, mulVec_mulVec, ← hBMul, ← mulVec_mulVec] at hDistLe
    have hRes := base_scale_input c cayley_param_bijection lie_domain_chart_structure b m.1 (A := T) (by
      rw [Matrix.mul_assoc, hBMul, ← Matrix.mul_assoc, ← automorphism_comm_projection b.1, Matrix.mul_assoc])
    rw [hAction _ m.1] at hRes
    rw [← c.op.2.2.2.1 hDistLe, hbMem, hg]
    change E.1 (h *ᵥ c.pt v) ^ k * f'.1 (h *ᵥ c.pt v) = T.det ^ k * (E.1 (modularAction D g (h *ᵥ c.pt v)) ^ k * f.1 (modularAction D g (h *ᵥ c.pt v)))
    rw [hff, heightSubmodule.exists_lattice_matrix_factorization, mul_div_assoc', div_eq_iff (pow_ne_zero _ (det_ne_zero_of_equivariant cn i (a.2 _ m.1))),
      show E.1 (h *ᵥ c.pt v) = T.det * E.1 (modularAction D g (h *ᵥ c.pt v)) * D.idx5 (ratMatrixToComplex g) (h *ᵥ c.pt v) by
        linear_combination T.det * E.1 (modularAction D g (h *ᵥ c.pt v)) * D.idx5 (ratMatrixToComplex g) (h *ᵥ c.pt v) * e1 _ m.1 - E.1 (h *ᵥ c.pt v) * hRes]
    ring

end PureShimura2.heightSubmodule.Q
