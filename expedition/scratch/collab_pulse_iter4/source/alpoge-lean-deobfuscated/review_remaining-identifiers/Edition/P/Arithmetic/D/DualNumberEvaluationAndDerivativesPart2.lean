/- Reading edition
Computes both components of polynomial evaluation in a trivial square-zero extension and
uses the resulting derivative formulas to analyze scaled embedding coordinates.
-/

import P.Arithmetic.R.RationalTangentSystemRegularityPart2
import P.Vojta.G.GenericRootSpecializationPart2
import P.Vojta.L.LiftedRegularSystemsPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial NumberField ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.RationalTangentConditions
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt)
open TrivSqZeroExt

private theorem eval_fst_eq_eval_fst {F κ : Type} [Field F] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).fst = eval₂ (Int.castRingHom F) (fun k => (y k).fst) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

private theorem eval_snd_eq_sum_pderiv {F κ : Type} [Field F] [Fintype κ] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).snd =
      ∑ k, (y k).snd * eval₂ (Int.castRingHom F) (fun k => (y k).fst) (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X, snd_mul, smul_eq_mul, op_smul_eq_mul, hp, eval_fst_eq_eval_fst, pderiv_mul,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp only [eval₂_add, eval₂_mul, eval₂_X, apply_ite (eval₂ _ _), eval₂_zero, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

private theorem univariate_eval_fst {F γ ι : Type} [Field F] (c : γ → TrivSqZeroExt F F) (t : ι → TrivSqZeroExt F F)
    (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (evalCoeffPoly c t θ P).fst = evalCoeffPoly (fun k => (c k).fst) (fun k => (t k).fst) θ.fst P :=
  GenericSpecialization.map_evalCoeffPoly5 (fstHom F F F).toRingHom c t θ P

private theorem coeff_pderiv_add {κ : Type} (k : κ) (p q : Polynomial (MvPolynomial κ ℤ)) :
    ((p + q).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      (p.sum fun n b => Polynomial.monomial n (pderiv k b)) + q.sum fun n b => Polynomial.monomial n (pderiv k b) :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

private theorem coeff_pderiv_monomial {κ : Type} (k : κ) (n : ℕ) (a : MvPolynomial κ ℤ) :
    ((Polynomial.monomial n a).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      Polynomial.monomial n (pderiv k a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private theorem univariate_eval_snd_chain_rule {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → TrivSqZeroExt F F)
    (t : ι → TrivSqZeroExt F F) (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (evalCoeffPoly c t θ P).snd = ∑ k, (Sum.elim c t k).snd * evalCoeffPoly (fun k => (c k).fst) (fun k => (t k).fst) θ.fst
      (P.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      evalCoeffPoly (fun k => (c k).fst) (fun k => (t k).fst) θ.fst (Polynomial.derivative P) * θ.snd := by
  have hfst : (fun k => (Sum.elim c t k).fst) = Sum.elim (fun k => (c k).fst) (fun k => (t k).fst) := by
    funext k; cases k <;> rfl
  have hA : ∀ a, (evaluationHom2 c t a).fst = evaluationHom2 (fun k => (c k).fst) (fun k => (t k).fst) a := fun a => by
    rw [evaluationHom2, coe_eval₂Hom, eval_fst_eq_eval_fst, hfst]; rfl
  have hB : ∀ a, (evaluationHom2 c t a).snd =
      ∑ k, (Sum.elim c t k).snd * evaluationHom2 (fun k => (c k).fst) (fun k => (t k).fst) (pderiv k a) := fun a => by
    rw [evaluationHom2, coe_eval₂Hom, eval_snd_eq_sum_pderiv, hfst]; rfl
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalCoeffPoly, coeff_pderiv_add, Polynomial.eval₂_add, snd_add, Polynomial.derivative_add] at *
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n a =>
    simp only [evalCoeffPoly, coeff_pderiv_monomial, Polynomial.eval₂_monomial, snd_mul, fst_pow, snd_pow, smul_eq_mul,
      op_smul_eq_mul, hA, hB, Polynomial.derivative_monomial, map_mul, map_natCast, nsmul_eq_mul, Finset.sum_mul,
      Nat.pred_eq_sub_one]
    simp only [mul_assoc]
    ring

private theorem eval_split_eq_aeval_subst {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : evaluationHom2 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evaluationHom2, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [evaluationHom2, subst] at hp ⊢ <;> rw [hp]

private theorem eval_snd_eq_sum_subst_pderiv {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → F) (x u : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (evaluationHom2 (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) P).snd =
      ∑ m, u m * aeval x (pderiv m (subst c P)) := by
  have h : (fun k => (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) k).fst) =
      Sum.elim c x := by
    funext k; cases k <;> simp [algebraMap_eq_inl]
  rw [evaluationHom2, coe_eval₂Hom, eval_snd_eq_sum_pderiv, h, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, algebraMap_eq_inl, snd_inl, zero_mul,
    Finset.sum_const_zero, zero_add, snd_add, snd_inr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← GenericSpecialization.subst_pderiv_inr, ← eval_split_eq_aeval_subst]
  simp [evaluationHom2]

private theorem aeval_pderiv_subst {F γ ι : Type} [Field F] (c : γ → F) (y : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (m : ι) : aeval y (pderiv m (subst c P)) = evaluationHom2 c y (pderiv (.inr m) P) := by
  rw [← GenericSpecialization.subst_pderiv_inr, ← eval_split_eq_aeval_subst]
  rfl

theorem coordinate_derivative_of_approx : DerivativeCoordinatesOfRegularity := by
  intro hBound F _ _ σ _ _ r 𝓛 c₀ x V A γ _ 𝒮 c j ϑ hcj hNonsing hreg hRegAux hyp i l
  classical
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  set z : γ ⊕ Fin 𝓛.s → F := Sum.elim 0 (Pi.single i 1)
  obtain ⟨hW2, hW', hANonzero⟩ := hreg
  set δ := -(∑ k, z k * evalCoeffPoly c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
    evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W)
  set initialExponent : Fin 𝓛.s → TrivSqZeroExt F F := fun k => inl (t k) + inr (Pi.single i 1 k)
  set θ : TrivSqZeroExt F F := inl ϑ + inr δ
  have e1 : (fun k => ((algebraMap F (TrivSqZeroExt F F) ∘ c) k).fst) = c := by
    funext k; simp [algebraMap_eq_inl]
  have e2 : (fun k => (initialExponent k).fst) = t := by funext k; simp [initialExponent]
  have hThetaFst : θ.fst = ϑ := by simp [θ]
  have hfst : ∀ P, (evalCoeffPoly (algebraMap F _ ∘ c) initialExponent θ P).fst = evalCoeffPoly c t ϑ P := fun P => by
    rw [univariate_eval_fst, e1, e2, hThetaFst]
  have hsnd : ∀ P, (evalCoeffPoly (algebraMap F _ ∘ c) initialExponent θ P).snd = 𝒮.residueRatio c t ϑ z P := fun P => by
    have hSnd : ∀ k, (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) initialExponent k).snd = z k := by
      rintro (k | k)
      · simp [algebraMap_eq_inl, z]
      · simp only [Sum.elim_inr, initialExponent, z, snd_add, snd_inl, snd_inr, zero_add]
    rw [univariate_eval_snd_chain_rule, e1, e2, hThetaFst]
    simp only [hSnd, ScaledEmbedding.residueRatio, θ, snd_add, snd_inl, snd_inr, zero_add, δ]
    ring
  have hB0 : evalCoeffPoly c t ϑ 𝒮.B ≠ 0 := fun h => hANonzero l (by simp [ScaledEmbedding.coord2, h])
  have hEvalANe : evalCoeffPoly c t ϑ (𝒮.A l) ≠ 0 := fun h => hANonzero l (by simp [ScaledEmbedding.coord2, h])
  have hW : evalCoeffPoly (algebraMap F _ ∘ c) initialExponent θ 𝒮.W = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [hfst]; exact hW2
    · rw [hsnd]; simp only [ScaledEmbedding.residueRatio, snd_zero]; field_simp; ring
  have hUnitB : IsUnit (evalCoeffPoly (algebraMap F _ ∘ c) initialExponent θ 𝒮.B) :=
    isUnit_iff_isUnit_fst.2 (by rw [hfst]; exact hB0.isUnit)
  obtain ⟨hSolution, hSolEq⟩ := hyp _ initialExponent θ hW hUnitB
  set Y : σ ⊕ Fin r → TrivSqZeroExt F F := fun m => evalCoeffPoly (algebraMap F _ ∘ c) initialExponent θ (𝒮.A m) *
    Ring.inverse (evalCoeffPoly (algebraMap F _ ∘ c) initialExponent θ 𝒮.B)
  have hYMul : ∀ m, Y m * evalCoeffPoly (algebraMap F _ ∘ c) initialExponent θ 𝒮.B = evalCoeffPoly (algebraMap F _ ∘ c) initialExponent θ (𝒮.A m) :=
    fun m => Ring.inverse_mul_cancel_right _ _ hUnitB
  have hYFst : ∀ m, (Y m).fst = x m := fun m => by
    have h := congrArg TrivSqZeroExt.fst (hYMul m)
    rw [fst_mul, hfst, hfst] at h
    rw [eq_div_of_mul_eq hB0 h, ← hRegAux]
    rfl
  set u : σ ⊕ Fin r → F := fun m => (Y m).snd
  have hLinEq : ∀ m, x m * 𝒮.residueRatio c t ϑ z 𝒮.B + u m * evalCoeffPoly c t ϑ 𝒮.B = 𝒮.residueRatio c t ϑ z (𝒮.A m) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (hYMul m)
    rw [snd_mul, smul_eq_mul, op_smul_eq_mul, hfst, hsnd, hsnd, hYFst] at h
    exact h
  have hYEq : Y = fun m => inl (x m) + inr (u m) :=
    funext fun m => TrivSqZeroExt.ext (by simp [hYFst]) (by simp [u])
  have hUVanish : ∀ i' ∉ Finset.univ.map (leftIndexEmbedding 𝓛), ∑ m, u m * aeval x (pderiv m (subst c₀ (jacobianMatrix 𝓛 i'))) = 0 := by
    intro i' hi'
    have h := (hSolution i').resolve_right fun ⟨a, ha⟩ => hi' (ha ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a))
    change evaluationHom2 _ Y _ = 0 at h
    rw [hYEq] at h
    have h2 : evaluationHom2 (algebraMap F (TrivSqZeroExt F F) ∘ c₀) (fun m => inl (x m) + inr (u m)) (jacobianMatrix 𝓛 i') = 0 := by
      rw [← h]
      simp only [evaluationHom2, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_map, ← hcj]
      rfl
    rw [← eval_snd_eq_sum_subst_pderiv, h2, snd_zero]
  have hAVanish : ∀ i' ∉ Finset.univ.map (leftIndexEmbedding 𝓛), ∑ m, A i m * aeval x (pderiv m (subst c₀ (jacobianMatrix 𝓛 i'))) = 0 := by
    rintro (a | k) hi'
    · have ha : a ∉ Finset.univ.map 𝓛.e := fun h => hi' (by simpa [leftIndexEmbedding] using h)
      rw [show jacobianMatrix 𝓛 (.inl a) = rename (Sum.map id Sum.inl) (𝓛.R a) from rfl,
        LiftedRegularity.subst_rename_sum_map, Fintype.sum_sum_type]
      have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R a)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
        fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
          exact Sum.inl_ne_inr hb
      simp only [h0, map_zero, mul_zero, Finset.sum_const_zero, add_zero, pderiv_rename Sum.inl_injective,
        aeval_rename, aeval_pderiv_subst]
      rw [← (hNonsing.hSolutions2 i).2 a ha]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [show jacobianMatrix 𝓛 (.inr k) = 𝓛.ρ k from rfl, aeval_pderiv_subst]
      rw [← (hNonsing.hSolutions2 i).1 k]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hE := (hBound F σ r 𝓛 c₀ x V A hNonsing).2 (u - A i) (fun m hm => by
      obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hm
      have h := hSolEq i'
      change Y _ = initialExponent i' at h
      simp only [Pi.sub_apply, u, h, initialExponent, snd_add, snd_inl, snd_inr, zero_add]
      simp [leftIndexEmbedding, hNonsing.A_inl, Pi.single_apply, eq_comm])
    (fun i' hi' => by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hUVanish i' hi', hAVanish i' hi', sub_zero])
  have hul : u l = A i l := sub_eq_zero.1 (congrFun hE l)
  have hxl : x l = evalCoeffPoly c t ϑ (𝒮.A l) / evalCoeffPoly c t ϑ 𝒮.B := by rw [← hRegAux]; rfl
  have h2 := hLinEq l
  rw [← hul, hxl] at *
  simp only [ScaledEmbedding.logDeriv4]
  field_simp at h2 ⊢
  linear_combination -h2

end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
