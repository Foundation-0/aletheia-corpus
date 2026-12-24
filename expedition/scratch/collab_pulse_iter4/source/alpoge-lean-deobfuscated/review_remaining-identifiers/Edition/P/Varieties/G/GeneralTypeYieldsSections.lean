/- Reading edition
Uses a computable monotone majorant of the generation degree bound to choose a uniform level. A
frame witness and a valuative homogeneous lift then give sections for a system of general type.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.R.ReindexingAndGenericPointBounds
import P.Varieties.H.HomogeneousScalingDeterminants
import P.Varieties.W.WronskianJetNondegeneracy
set_option autoImplicit false

namespace ProjectiveVarieties2.C
open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.B FirstJetWronskian

theorem sections_of_general_type : CoreFoundations → HasFrameWitness → ValuativeHomogeneousLift → GeneralTypeYieldsSections := by
  intro o ga sl
  obtain ⟨B, hRelBound, hLevelSpec⟩ := o.level
  obtain ⟨B', hComputable, hWeighted, le⟩ := o.valuationInput B hRelBound
  refine ⟨fun σ => B' σ + 1, Computable.succ.comp hComputable, fun σ => ⟨Nat.succ_pos _, ?_⟩⟩
  intro N n d k R J _ _ _ _ _ _ G x y D hBlocks ge fr hAux hAuxTwo gt e he
  have top := hLevelSpec n (B' σ + 1) (((le n).trans (hWeighted hAux)).trans (Nat.le_succ _)) k R y D (fun a h => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) gt fr.tb (Matrix.ext fr.dual)
  beta_reduce
  generalize B' σ + 1 = m at top ⊢
  obtain ⟨ρ, r1, ⟨ι₀, r2⟩, hSpec⟩ := ga N n d k R J G x y D hBlocks ge fr
  have on := GenericPointBounds.on hBlocks.1 ge.1
  obtain ⟨l₀, hxlZeroNe⟩ := Function.ne_iff.1 on.1
  have t0 : x l₀ ^ e * (x l₀ ^ (n + 1) * ρ ι₀) ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ hxlZeroNe) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hxlZeroNe) r2))
  obtain ⟨S, hS⟩ := spanningFamily (f := fun g : {g // GT.Regular2 D m g} => x l₀ ^ e * (x l₀ ^ (n + 1) * ρ ι₀) ^ m * g.1) (fun z => by
      have := isEmpty_fin_of_adjoin_zero_top (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w ⟨g, g', p, _, q⟩ =>
        q.trans (by rw [show g = 0 from (mul_eq_zero.1 (congrFun z ⟨g, p⟩)).resolve_left t0, zero_div])))) fr.dual
      exact mul_ne_zero t0 one_ne_zero (congrFun z ⟨1, fun O _ _ => ⟨1, isEmptyElim, by simp⟩⟩))
    (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w ⟨g, g', p, p', q⟩ => ⟨⟨g, p⟩, ⟨g', p'⟩, q.trans (mul_div_mul_left _ _ t0).symm⟩))) fr.dual
  have hChart : ∀ i (u : Fin N × (Fin (N - (n + 1)) → J)) (O : ValuationSubring R) l, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) →
      (x u.1 ^ (n + 1) * ρ u.2) ^ m * (S i).1 / x l ^ (m * ((N - (n + 1)) * (d - 1))) ∈ O := fun i u O l hOverK n0 h => by
    have := mul_mem (pow_mem (pow_mem (h u.1) (n + 1)) m) ((hSpec m (S i).1).1 (fun O' q => by
      obtain ⟨a, v, w⟩ := (S i).2 O' q.1 q.2
      refine ⟨fun j => v j, fun j => (v j).2, ?_⟩
      rw [w, map_mul, map_pow]
      exact mul_le_mul' (O'.valuation_le_one a) le_rfl) O l u.2 hOverK n0 h)
    rwa [mul_left_comm, ← mul_pow, div_pow, mul_div_assoc', mul_left_comm, div_mul_cancel₀ _ (pow_ne_zero _ n0), div_pow, ← pow_mul', mul_comm (ρ _), ← mul_div_assoc,
      mul_comm (S i).1] at this
  choose h h1 h2 using fun i (u : Fin N × (Fin (N - (n + 1)) → J)) => sl N n d k R J G x y D hBlocks ge fr hAuxTwo e (m * ((N - (n + 1)) * (d - 1)))
    ((x u.1 ^ (n + 1) * ρ u.2) ^ m * (S i).1) he (fun O l hOverK h => by
      by_cases n0 : x l = 0
      · obtain ⟨l', a, b⟩ := HomogeneousMatrixScaling.hundred_le_lam O on.1
        have := hChart i u O l' hOverK a b
        generalize m * ((N - (n + 1)) * (d - 1)) = s at this ⊢
        rcases s with _ | s
        · rwa [pow_zero] at this ⊢
        · rw [n0, zero_pow s.succ_ne_zero, div_zero]
          exact zero_mem O
      · exact hChart i u O l hOverK n0 h) u.1
  obtain ⟨p, w, q⟩ := point2 (fun a => HomogeneousMatrixScaling.chain_of_normal (D a) x) (fun j => on.2 _ (Ideal.subset_span ⟨j, rfl⟩)) hxlZeroNe (h := fun i => h i (l₀, ι₀)) (by
    simpa only [h2, mul_assoc] using hS)
  refine ⟨h, fun i u => ⟨h1 i u, fun u' κ z hz => ?_⟩, p, (l₀, ι₀), w, q⟩
  have hHomog : ∀ ι, (jacobianMinor G ι κ).IsHomogeneous ((N - (n + 1)) * (d - 1)) := fun ι => det_isHomogeneous_of_entries2 fun i j => (hBlocks.1 (ι i)).pderiv
  obtain ⟨l, n0⟩ := Function.ne_iff.1 hz.1
  obtain ⟨s, t⟩ := (ge.1.2 (crossMinorDifference n m e G (h i) u u' κ) _ ((((isHomogeneous_X_pow _ _).mul (h1 i u)).mul ((hHomog _).pow _)).sub
    (((isHomogeneous_X_pow _ _).mul (h1 i u')).mul ((hHomog _).pow _)))).2 (by
      have := congrArg (· ^ m) (r1 u.2 u'.2 κ)
      simp only [crossMinorDifference, map_sub, map_mul, map_pow, aeval_X, h2, mul_pow] at this ⊢
      linear_combination x u.1 ^ (e + m * (n + 1)) * x u'.1 ^ (e + m * (n + 1)) * (S i).1 * this) l
  have := (Ideal.span_le (I := RingHom.ker (eval z))).2 (Set.range_subset_iff.2 hz.2) t
  rw [RingHom.mem_ker, map_mul, map_pow, eval_X] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ n0)

end ProjectiveVarieties2.C
