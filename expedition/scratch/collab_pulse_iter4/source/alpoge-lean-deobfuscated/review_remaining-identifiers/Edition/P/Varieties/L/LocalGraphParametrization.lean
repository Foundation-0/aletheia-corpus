/- Reading edition
Shows that near each point of a smooth fiber of a polynomial family there is a local graph
parametrization over a linear projection, with normalized linear form equal to one.
-/

import P.Varieties.H.HolomorphicParametricImplicitFunction
import P.Varieties.H.HomogeneousPolynomialDerivativesPart2
set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel
open Filter Topology Set MvPolynomial SmoothHypersurfaces2 modelExists2
open scoped ContDiff

theorem local_graph_param_exists : localGraphParamExists := by
  intro n N k d a b J _ U G hf s hs x hx
  obtain ⟨ι, κ, hDetNeZero, ev⟩ := hf.smooth s hs x hx
  have hN : N - (n + 1) + (n + 1) = N := by
    obtain ⟨e, γ, -, h⟩ := hf.canonical
    obtain ⟨w, -, li, -⟩ := (h s hs).2 ℂ (RingHom.id ℂ) x hx.1 fun f m =>
      (Ideal.span_le (I := RingHom.ker (eval x))).2 (by rintro _ ⟨j, rfl⟩; exact hx.2 j) m
    have := li.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨l, L, T, lx, hT⟩ := exists_splitting_equiv hN (Matrix.of fun i j => eval x (pderiv j (G s (ι i)))) κ
    (by rw [jacobianMinor, RingHom.map_det] at hDetNeZero; exact hDetNeZero) hx.1 (funext fun i => euler_sum_eq_zero_of_eval_eq_zero (hf.form s hs _) (hx.2 _))
  let g : E N × E k → E (N - (n + 1)) × ℂ × E n := fun q => (fun i => eval q.1 (G q.2 (ι i)), gramCLM l q.1, L q.1)
  let f : E N × E k → E N × E k := fun q => (T.symm (g q), q.2)
  have hGAnalytic : ∀ q : E N × E k, q.2 ∈ U → AnalyticAt ℂ g q := fun q m =>
    (analyticAt_pi_iff.2 fun i => hAnalytic2 hf.isOpen (hf.holo _) (fun y h => hf.form y h _) q m).prod
      ((((gramCLM l).analyticAt _).comp analyticAt_fst).prod ((L.analyticAt _).comp analyticAt_fst))
  have hFAnalytic : ∀ q : E N × E k, q.2 ∈ U → AnalyticAt ℂ f q := fun q m =>
    ((T.symm.toContinuousLinearMap.analyticAt _).comp (hGAnalytic q m)).prod analyticAt_snd
  have hFDeriv : ∀ q : E N × E k, q.2 ∈ U → ∀ w, fderiv ℂ f q (w, 0) = (T.symm (fun i => dirDerivAt (G q.2) q.1 w (ι i), pairing2 l w, L w), 0) := by
    intro q m w
    have h1 := HasFDerivAt.comp (f := fun z => (z, q.2)) q.1 (hFAnalytic q m).differentiableAt.hasFDerivAt (hasFDerivAt_prodMk_left q.1 q.2)
    have h2 := (T.symm.hasFDerivAt.comp q.1 ((hasFDerivAt_pi.2 fun i => (differentiableAt_eval_and_fderiv (G q.2 (ι i)) q.1).1.hasFDerivAt).prodMk
      ((gramCLM l).hasFDerivAt.prodMk L.hasFDerivAt))).prodMk (hasFDerivAt_const q.2 q.1)
    refine (DFunLike.congr_fun (h1.unique h2) w).trans (Prod.ext (congrArg T.symm (Prod.ext (funext fun i => ?_) rfl)) rfl)
    exact (differentiableAt_eval_and_fderiv _ _).2 w
  have hUEventually : ∀ᶠ q : E N × E k in 𝓝 (x, s), q.2 ∈ U := (continuous_snd.tendsto _).eventually (hf.isOpen.mem_nhds hs)
  obtain ⟨ijMap, e, heApply, hSourceMem, hEventuallyEq⟩ := HolomorphicImplicitFunction.exists_local_inverse_of_injective (𝕜 := ℂ) (m := ω) le_top (f := f) (x := (x, s)) (hUEventually.mono fun q m => (hFAnalytic q m).contDiffAt) (by
    refine (injective_iff_map_eq_zero _).2 fun ⟨w, v⟩ z => ?_
    have h1 := (hasFDerivAt_snd.comp (x, s) (hFAnalytic (x, s) hs).differentiableAt.hasFDerivAt).unique hasFDerivAt_snd
    obtain rfl : v = 0 := (DFunLike.congr_fun h1 (w, v)).symm.trans (congrArg Prod.snd z)
    rw [hFDeriv _ hs] at z
    have : w = 0 := T.map_eq_zero_iff.1 ((hT w).trans (T.symm.map_eq_zero_iff.1 (congrArg Prod.fst z)))
    rw [this]; rfl)
  obtain ⟨W, paramNbhd, hWOpen, hxW, hVOpen, hsV, sub⟩ := mem_nhds_prod_iff'.1 (Eventually.and (e.open_source.mem_nhds hSourceMem)
    (hUEventually.and (ijMap.and ((continuous_swap.tendsto (x, s)).eventually ev))))
  let j : E n × E k → E N × E k := fun q => (T.symm (0, 1, q.1), q.2)
  have hJAnalytic : ∀ q, AnalyticAt ℂ j q := fun q => ((T.symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_const.prod (analyticAt_const.prod analyticAt_fst))).prod analyticAt_snd
  have hFEqJ : ∀ t z, z ∈ vanishingLocus2 (G t) → pairing2 l z = 1 → f (z, t) = j (L z, t) := fun t z m h =>
    Prod.ext (congrArg T.symm (Prod.ext (funext fun i => m.2 _) (Prod.ext h rfl))) rfl
  have hJTendsto : Tendsto j (𝓝 (L x, s)) (𝓝 (f (x, s))) := hFEqJ s x hx lx ▸ (hJAnalytic _).continuousAt.tendsto
  have hSymmTendsto : Tendsto e.symm (𝓝 (f (x, s))) (𝓝 (x, s)) := heApply ▸ e.tendsto_symm hSourceMem
  obtain ⟨D, O, hDOpen, hLxMem, hOpenO, hOMem, sub'⟩ := mem_nhds_prod_iff'.1 (hJTendsto.eventually (hEventuallyEq.and (Eventually.and
    (e.open_target.mem_nhds (heApply ▸ e.map_source hSourceMem)) (hSymmTendsto.eventually ((hWOpen.prod hVOpen).mem_nhds (mk_mem_prod hxW hsV))))))
  let P : E n × E k → E N := fun q => (e.symm (j q)).1
  have hPAnalytic : AnalyticOnNhd ℂ P (D ×ˢ O) := fun q m => analyticAt_fst.comp ((sub' m).1.analyticAt.comp (hJAnalytic q))
  have hPProp : ∀ y ∈ D, ∀ t ∈ O, (P (y, t), t) ∈ W ×ˢ paramNbhd ∧ P (y, t) ∈ vanishingLocus2 (G t) ∧ pairing2 l (P (y, t)) = 1 ∧ L (P (y, t)) = y := by
    intro y my t mt
    obtain ⟨-, h1, h2⟩ := sub' (mk_mem_prod my mt)
    have r := e.right_inv h1
    rw [heApply] at r
    have hSnd := congrArg Prod.snd r
    have r2 : e.symm (j (y, t)) = (P (y, t), t) := Prod.ext rfl hSnd
    rw [r2] at r
    have r1 : g (P (y, t), t) = (0, 1, y) := T.symm.injective (congrArg Prod.fst r)
    have h3 : (P (y, t), t) ∈ W ×ˢ paramNbhd := r2 ▸ h2
    have l1 : pairing2 l (P (y, t)) = 1 := congrArg (·.2.1) r1
    refine ⟨h3, ⟨fun z => ?_, (sub h3).2.2.2 (congrFun (congrArg Prod.fst r1))⟩, l1, congrArg (·.2.2) r1⟩
    rw [z, pairing2, dotProduct_zero] at l1
    exact zero_ne_one l1
  have hOSub : ∀ t ∈ O, t ∈ paramNbhd := fun t m => (hPProp _ hLxMem t m).1.2
  refine ⟨W ∩ L ⁻¹' D, D, O, l, L, P, ⟨⟨hWOpen.inter (hDOpen.preimage L.continuous), hDOpen, hOpenO⟩, hPAnalytic, fun y my t mt => ?_,
    fun t mt z m h => ⟨m.2.2, ?_⟩⟩, ⟨hxW, hLxMem⟩, hOMem, fun t m => (sub (mk_mem_prod hxW (hOSub t m))).2.1, lx⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hPProp y my t mt
    refine ⟨⟨h1, h0.1, by rw [mem_preimage, h3]; exact my⟩, h2, h3, fun w => ?_⟩
    have htU : t ∈ U := (sub h0).2.1
    have dp : DifferentiableAt ℂ (fun y' => P (y', t)) y :=
      DifferentiableAt.comp (g := P) (f := fun y' => (y', t)) y (hPAnalytic _ (mk_mem_prod my mt)).differentiableAt (by fun_prop)
    have nb : ∀ᶠ y' in 𝓝 y, y' ∈ D := hDOpen.mem_nhds my
    set A := fderiv ℂ (fun y' => P (y', t)) y
    have a1 : ∀ u, gramCLM l (A u) = 0 := fun u => DFunLike.congr_fun (((gramCLM l).hasFDerivAt.comp y dp.hasFDerivAt).unique
      ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (nb.mono fun y' m => (hPProp y' m t mt).2.2.1))) u
    have a2 : ∀ u, L (A u) = u := fun u => DFunLike.congr_fun ((L.hasFDerivAt.comp y dp.hasFDerivAt).unique
      ((hasFDerivAt_id y).congr_of_eventuallyEq (nb.mono fun y' m => (hPProp y' m t mt).2.2.2))) u
    have a3 : ∀ (c : ℂ) u i, fderiv ℂ (fun z : E N => eval z (G t i)) (P (y, t)) (c • P (y, t) + A u) = 0 := fun c u i => by
      have z : fderiv ℂ (fun z : E N => eval z (G t i)) (P (y, t)) (A u) = 0 := DFunLike.congr_fun
        ((HasFDerivAt.comp (f := fun y' => P (y', t)) y (differentiableAt_eval_and_fderiv (G t i) _).1.hasFDerivAt dp.hasFDerivAt).unique
          ((hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq (nb.mono fun y' m => (hPProp y' m t mt).2.1.2 i))) u
      rw [map_add, map_smul, z, (differentiableAt_eval_and_fderiv _ _).2, euler_sum_eq_zero_of_eval_eq_zero (hf.form t htU i) (h1.2 i), smul_zero, add_zero]
    refine ⟨fun z => ⟨pairing2 l w, L w - pairing2 l w • y, sub_eq_zero.1 ?_⟩, ?_⟩
    · refine congrArg Prod.fst ((injective_iff_map_eq_zero _).1 (sub h0).2.2.1 (_, 0) ?_)
      rw [hFDeriv _ htU]
      refine Prod.ext (T.symm.map_eq_zero_iff.2 (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_))) rfl
      · refine ((differentiableAt_eval_and_fderiv _ _).2 _).symm.trans ?_
        rw [map_sub, a3, (differentiableAt_eval_and_fderiv _ _).2, sub_zero]
        exact congrFun z _
      · change gramCLM l _ = 0
        rw [map_sub, map_add, map_smul, a1, show gramCLM l (P (y, t)) = 1 from h2, smul_eq_mul, mul_one, add_zero]
        exact sub_self _
      · change L _ = 0
        rw [map_sub, map_add, map_smul, a2, h3]
        abel
    · rintro ⟨c, u, rfl⟩
      exact funext fun i => ((differentiableAt_eval_and_fderiv _ _).2 _).symm.trans (a3 c u i)
  · have := e.left_inv (sub (mk_mem_prod m.2.1 (hOSub t mt))).1
    rw [heApply, hFEqJ t z m.1 h] at this
    exact congrArg Prod.fst this

end ProjectiveVarieties2.OperatorModel
