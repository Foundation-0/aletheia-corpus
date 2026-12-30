import PCurvature.Monodromy.TranscendenceCriterion
import PCurvature.Monodromy.UniversalBoxes
import PCurvature.Monodromy.Digits
import PCurvature.Monodromy.Pullback
import PCurvature.Basic.Main
import PCurvature.ZeroEstimate.Main
import PCurvature.DifferentialEquations.Main
import PCurvature.TameSystems.Main

namespace PCurvatureTheory.Monodromy
open Hull Filter Real MvPolynomial Module NumberField
variable {F r : Type} [Field F] [NumberField F] [Fintype r] [DecidableEq r] {ι : F →+* ℂ}

theorem dense_of_not_isReal (h : ¬ComplexEmbedding.IsReal ι) : DenseRange ι := by
  obtain e | e := Complex.subfield_eq_of_closed ι.fieldRange.isClosed_topologicalClosure
  · refine (h (RingHom.ext fun x => ?_)).elim
    obtain ⟨t, ht⟩ := e ▸ ι.fieldRange.le_topologicalClosure (ι.mem_fieldRange_self x)
    exact Complex.conj_eq_iff_real.2 ⟨t, ht.symm⟩
  exact fun x => (e ▸ Subfield.mem_top x : x ∈ ι.fieldRange.topologicalClosure)

theorem algebraic_map [IsGalois ℚ F] (K : TheoremK) (hι : ¬ComplexEmbedding.IsReal ι) {S : Sys F r} (flat : S.Flat) (irred : S.Irred) (tame : S.Tame) :
    (S.map ι).AlgebraicMonodromy := by
  have tame' := (Sys.tame_map ι tame.1).2 tame
  obtain ⟨P, hP⟩ : ∃ P : Finset ℂ, ∀ z, (S.map ι).q.eval z = 0 ↔ z ∈ P := ⟨(S.map ι).q.roots.toFinset, by simp [Sys.q_ne_zero]⟩
  obtain ⟨m, τ, _, B, z, eff, mon, versal⟩ := exists_versal ι (dense_of_not_isReal hι) S tame' hP
  refine mon.algebraicMonodromy (fun z => (hP z).2) fun i j _ a b => by_contra fun hz => ?_
  obtain ⟨e, he, rep⟩ := mon.exists_isRep tame'
  let O : Orbifold := ⟨_, P, e, hP, by simpa [← hP, ← Polynomial.coeff_zero_eq_eval_zero] using (S.map ι).unit.ne_zero, he⟩
  obtain ⟨rel, hrel⟩ := exists_relations F r P e
  have vanish := (hrel (eval₂Hom ι z)).1 (by simpa using rep)
  obtain ⟨ν, inside⟩ := inside (r := r) ι O 1
  obtain ⟨β, hβ, short⟩ := exists_short flat.isG ν
  let Y N := PowerSeries.map ι ⁻¹' O.solutions (S.map ι) (ν * N)
  have hq : (O.q.map (algebraMap ℂ ℂ) : PowerSeries ℂ) = PowerSeries.map ι S.q := by simp [O, Sys.map]
  have hY N : PowerSeries.map ι '' Y N = O.solutions (S.map ι) (ν * N) := Set.image_preimage_eq_of_subset fun y ⟨j, _, a, b, h⟩ => by
    obtain ⟨u, hu⟩ := (S.isUnit_coe_q.pow (ν * N)).dvd (a := .X ^ j * S.fund a b)
    exact ⟨u, ((S.isUnit_coe_q.map (PowerSeries.map ι)).pow (ν * N)).mul_left_cancel (by
      rw [hq] at h; rw [h, ← map_pow, ← map_mul, ← hu]; simp [Sys.fund_map])⟩
  obtain ⟨n, d, _, hd, criterion⟩ := criterion K hι (z := z) ⟨_, hz⟩ vanish (Y := Y) hβ
    (fun w hw => .of_forall fun N y ⟨j, _, a, b, h⟩ => short w N hw y j a b (PowerSeries.map_injective ι ι.injective (by rw [hq] at h; simpa [Sys.fund_map] using h)))
    fun n _ d μ B le G ε hε => (thin ι O ν (fun θ => (hrel θ).2) n d μ B le G hε).mono fun w h => (bounded r ι O ν w).imp fun C hC => h.mono fun L h =>
      ⟨_, hC L, by simpa only [hY] using reaches ι O ν w L (aeval z) (by simpa using mon) (by simpa using rep), h⟩
  have fund : (raise S m).fund = S.fund := S.fund_scale ..
  obtain ⟨c, hc, zero⟩ := Zero.estimate (S := raise S m) ι (Sys.flat_iff.2 ⟨Sys.arithmetic _, fund ▸ (Sys.flat_iff.1 flat).2⟩) (by rwa [Sys.Irred, fund])
    (tame.scale (tame.1.pow m) _) eff (NeZero.pos n)
  obtain ⟨w, hw, ⟨H, criterion⟩, k₀, zero⟩ := ((eventually_gt_atTop 0).and ((criterion (c / 6) (by positivity)).and zero)).exists
  obtain ⟨T, zero⟩ := zero H
  obtain ⟨R, _, _, _, θ, ϖ, surj, surj', ker, max, mon'⟩ := versal k₀
  let _ : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  have rep' : IsRep e (cochain fun x => θ (X x)) := by
    simpa using (hrel (θ.toRingHom.comp (map ι))).2 fun h mem => ker.ge (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (vanish h mem)))
  obtain ⟨β', combo⟩ := combo_solutions (r := r) O
  choose κ pull using exists_pullback ϖ surj'
  obtain ⟨N, ⟨Φ, low, rank, jets⟩, zero, hN, hκ⟩ := ((criterion k₀ R θ surj ker.le _ ((bounded r ι O 1 w).imp fun C hC L =>
    ⟨_, hC L, by simpa only [hY] using inside w L tame' mon rep, reaches ι O 1 w L θ mon' rep'⟩) (T + 1 + n * β')).and_eventually
    (zero.and ((eventually_gt_atTop 0).and ((Set.finite_le_nat k₀).eventually_all.2 fun k _ => const_le (κ k))))).exists
  let u := LinearEquiv.funCongrLeft F F (Equiv.punitProd.{0, 0} (Fin n → Fin (w * N))).symm
  have := zero (u '' Φ) (by rintro _ ⟨ℓ, h, rfl⟩ k; exact low ℓ h _) fun k hk => ?_
  · rw [Submodule.span_image_linearEquiv, u.finrank_map_eq] at this
    linarith [show 0 < c * (w * N) ^ n by positivity]
  obtain ⟨I, mem, rank, close⟩ := jets k hk
  obtain ⟨J, hJ, pull⟩ := pull k I fun f hf => by
    have := Ideal.mem_map_of_mem ϖ hf
    rw [Ideal.map_pow, ← max, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ surj] at this
    obtain ⟨g, hg, e⟩ := this; exact e ▸ mem g hg
  refine ⟨J, by have := card_mon_le (show 2 * n - 1 ≤ d by omega) k; omega, ?_⟩
  rintro v ⟨_, ⟨ℓ, hℓ, rfl⟩, j, a, b, hj, hv⟩ γ
  obtain ⟨x, hx, le⟩ := pull (map ι v) (exp (-(T + 1) * N)) (fun o ho => by
    let cuts : PowerSeries R →ₗ[ℂ] Fin (w * N) → R := .pi fun k => (PowerSeries.coeff k).restrictScalars ℂ
    have := (Close.combo (I := I) (o • ∑ k, ι (ℓ k) • LinearMap.proj k) (combo_multilinear ((tensMap (Fin n) R _).compLinearMap fun _ => cuts)
      (S' := {x : Jet Unit (Fin n) (w * N) R | Close (I : Set R) (exp (-(T + 1 + n * β') * N)) (o * ∑ k, ι (ℓ k) • x k)}) (exp_nonneg _) (fun y hy => close ℓ hℓ y hy o ho)
      fun s => combo _ N _ (hj s) (a s) (b s)) (exp_nonneg (-(T + 1 + n * β') * N)) fun x h => by simpa using h).mono
      (mul_le_exp (c := -(T + 1)) (pow_le_exp le_rfl _) le_rfl (by simp))
    convert this using 1
    simp [hv, Zero.value, u, tensMap, cuts, Fintype.sum_prod_type, Sys.fund_map, smul_eq_C_mul, PowerSeries.coeff_X_pow_mul', Algebra.smul_def,
      apply_ite (MvPolynomial.map ι), apply_ite ϖ]) γ
  exact ⟨x, hx, fun α => le_of_eq_of_le (by rw [← coeff_map]; simp) ((le α).trans (mul_le_exp (hκ k hk) le_rfl))⟩

theorem algebraic (K : TheoremK) {S : Sys ℂ r} (flat : S.Flat) (irred : S.Irred) (tame : S.Tame) : S.AlgebraicMonodromy := by
  obtain ⟨F, _, _, mem, T, rfl, split⟩ := flat.1.exists_field {Complex.I} (by simpa using (Complex.isIntegral_I ℚ).isAlgebraic)
  refine algebraic_map K (fun h => ?_) ((Sys.flat_map _).1 flat) ((Sys.irred_map _).1 irred) ((Sys.tame_map _ split).1 tame)
  have := congr(($(ComplexEmbedding.isReal_iff.1 h) ⟨_, mem _ (Finset.mem_singleton_self _)⟩).im)
  norm_num at this

end PCurvatureTheory.Monodromy
