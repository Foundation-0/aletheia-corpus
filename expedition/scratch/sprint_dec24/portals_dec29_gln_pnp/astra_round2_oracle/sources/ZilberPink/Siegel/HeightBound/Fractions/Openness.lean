import ZilberPink.Siegel.HeightBound.GenericPoint.IntegralClosureSpecialisation

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.HeightFractionEquations
open SiegelZilberPink.ScaleAuxiliaryFunction MvPolynomial Filter Topology
open SiegelZilberPink.SiegelHeightBound.IntegralClosureSpecialisation

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem isFractionField_ratEval_of_algebraicIndependent (h : AlgebraicIndependent ℚ T) : ScaleAuxiliaryFunction.Frac (K0 T) (jQ T) :=
  frac_of h (ratEval_mem_subring _ (T_K0 T) fun q => SubfieldClass.ratCast_mem _ q)
    fun i => Subfield.subset_closure ⟨X i, jQ_apply_X i⟩
theorem val_rat {F : Type} [Field F] [CharZero F] (φ : IntegralClosureRat T →+* F) (q : ℚ) : val φ (q : L) = q := by
  have := val_ratEval φ (C q)
  rwa [jQ_apply_C, jQ_apply_C] at this
def tw {F : Type} [Field F] (φ : IntegralClosureRat T →+* F) (g : L ≃ₐ[K0 T] L) : IntegralClosureRat T →+* F :=
  φ.comp ((g : L →+* L).restrict (IntegralClosureRat T) (IntegralClosureRat T) fun _ hx => map_mem_integralClosureRat _ (aut_T g) hx)
theorem val_tw {F : Type} [Field F] (φ : IntegralClosureRat T →+* F) (g : L ≃ₐ[K0 T] L) {a : L} (h : a ∈ IntegralClosureRat T) :
    val (tw φ g) a = val φ (g a) := by
  rw [val_of _ h, val_of _ (show g a ∈ IntegralClosureRat T from map_mem_integralClosureRat (g : L →+* L) (aut_T g) h)]; rfl

theorem exists_conj_of_same_base_point (h0 : ScaleAuxiliaryFunction.H0) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {κ : Type} [Fintype κ]
    {ξ : κ → L} (hξ : ∀ k, ξ k ∈ IntegralClosureRat T) (φ₀ φ₁ : IntegralClosureRat T →+* ℂ) (h : ∀ i, val φ₁ (T i) = val φ₀ (T i)) :
    ∃ g : L ≃ₐ[K0 T] L, ∀ k, val φ₁ (g (ξ k)) = val φ₀ (ξ k) := by
  classical
  have := hT.isAlgebraic_field
  have := normalL (K := K0 T) (L := L)
  let E := IntermediateField.adjoin (K0 T) (Set.range ξ)
  have : FiniteDimensional (K0 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let x : κ → E := fun k => ⟨ξ k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
  let p : (E →ₐ[K0 T] L) → Subspace ℚ (κ → ℚ) := fun ι =>
    LinearMap.ker (Fintype.linearCombination ℚ fun k => val φ₁ (ι (x k)) - val φ₀ (ξ k))
  have vs : ∀ (φ : IntegralClosureRat T →+* ℂ) (c : κ → ℚ) (y : κ → L), (∀ k, y k ∈ IntegralClosureRat T) →
      val φ (∑ k, (c k : L) * y k) = ∑ k, c k • val φ (y k) := fun φ c y hy => by
    rw [val_sum φ _ fun k _ => mul_mem (ratCast_mem_integralClosureRat T _) (hy k)]
    exact Finset.sum_congr rfl fun k _ => by rw [val_mul φ (ratCast_mem_integralClosureRat T _) (hy k), val_rat, Rat.smul_def]
  obtain ⟨ι, hι⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p) (Set.eq_univ_of_forall fun c => by
    set u := ∑ k, (c k : L) * ξ k with hu
    have uA : u ∈ IntegralClosureRat T := sum_mem fun k _ => mul_mem (ratCast_mem_integralClosureRat T _) (hξ k)
    let P := (minpoly (K0 T) u).map (algebraMap (K0 T) L)
    have cA : ∀ i, P.coeff i ∈ IntegralClosureRat T := fun i => by
      rw [Polynomial.coeff_map]; exact coeff_mem (IntegralClosureRat T) (fun g => map_mem_integralClosureRat (g : L →+* L) (aut_T g) uA) i
    have cE : ∀ i, val φ₁ (P.coeff i) = val φ₀ (P.coeff i) := fun i => by
      have := cA i
      rw [Polynomial.coeff_map] at this ⊢
      obtain ⟨f, hf⟩ := (isFractionField_ratEval_of_algebraicIndependent hT.1).mem_of_int (mem_ratIntegralClosure_iff.1 this)
      rw [← hf, val_ratEval, val_ratEval, funext h]
    obtain ⟨a, -, ra, va⟩ := (h0 σ L T hT ℂ).2 φ₁ P (val φ₀ u)
      ((minpoly.monic (Algebra.IsIntegral.isIntegral u)).map _) cA (by
        have e : P.eval u = 0 := by rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
        have := congrArg (val φ₀) e
        rw [Polynomial.eval_eq_sum_range, val_sum φ₀ _ fun i _ => mul_mem (cA i) (pow_mem uA i), val_zero] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by rw [cE, val_mul φ₀ (cA i) (pow_mem uA i), val_pow φ₀ uA])
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := K0 T) u)
      (x := a) (by rwa [Polynomial.eval_map_algebraMap] at ra)
    refine Set.mem_iUnion.2 ⟨ScaleAuxiliaryFunction.rs E g, ?_⟩
    have e : g u = ∑ k, (c k : L) * g (ξ k) := by simp [hu]
    rw [e, vs φ₁ c (fun k => g (ξ k)) fun k => map_mem_integralClosureRat (g : L →+* L) (aut_T g) (hξ k), hu, vs φ₀ c _ hξ, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at va
    simp only [← smul_sub] at va
    exact va)
  obtain ⟨g, hg⟩ := lift_aut E ι
  refine ⟨g, fun k => ?_⟩
  have : (Pi.single k 1 : κ → ℚ) ∈ p ι := hι ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply_single, one_smul, sub_eq_zero, ← hg] at this
  exact this

theorem continuous_ratEval (f : MvPolynomial σ ℚ) : Continuous fun w : σ → ℂ => jQ w f := by
  induction f using MvPolynomial.induction_on with
  | C q => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, jQ_apply_X]; exact hp.mul (continuous_apply i)
theorem root_bd {p : Polynomial ℂ} (hp : p.Monic) {x : ℂ} (h : p.IsRoot x) :
    ‖x‖ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ + 1 := by
  have := (h.norm_lt_cauchyBound hp.ne_zero).le
  rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one] at this
  have b : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => zero_le) hi
  simpa using NNReal.coe_le_coe.2 (this.trans (add_le_add_left b 1))

theorem opn (h0 : ScaleAuxiliaryFunction.H0) : ModelPointsNearby := by
  intro σ κ _ _ L _ _ _ T hT ξ φ₀ hξ W hW
  choose φ hφ using (h0 σ L T hT ℂ).1
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have bd : ∀ a : IntegralClosureRat T, ∃ x, Tendsto (fun w => φ w a) 𝒰 (𝓝 x) := fun a => by
    obtain ⟨p, hp, e⟩ := mem_ratIntegralClosure_iff.1 a.2
    have c : Continuous fun w : σ → ℂ => ∑ i ∈ Finset.range p.natDegree, ‖jQ w (p.coeff i)‖ + 1 :=
      (continuous_finsetSum _ fun i _ => (continuous_ratEval _).norm).add continuous_const
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) (∑ i ∈ Finset.range p.natDegree,
      ‖jQ (fun i => val φ₀ (T i)) (p.coeff i)‖ + 1 + 1)).ultrafilter_le_nhds (𝒰.map fun w => φ w a)
      (le_principal_iff.2 ((((c.tendsto _).eventually_lt_const (lt_add_one _)).filter_mono h𝒰).mono fun w hw => by
        have r := root_val (φ w) a.2 e
        rw [funext (hφ w), val_coe, ← Polynomial.eval_map] at r
        have := root_bd (hp.map _) r
        simp only [hp.natDegree_map, Polynomial.coeff_map] at this
        exact mem_closedBall_zero_iff.2 (this.trans hw.le)))
    exact ⟨x, hx⟩
  choose f hf using bd
  let φ₁ : IntegralClosureRat T →+* ℂ :=
    { toFun := f
      map_one' := tendsto_nhds_unique (hf 1) (by simpa using tendsto_const_nhds)
      map_zero' := tendsto_nhds_unique (hf 0) (by simpa using tendsto_const_nhds)
      map_mul' := fun a b => tendsto_nhds_unique (hf (a * b)) (by simpa using (hf a).mul (hf b))
      map_add' := fun a b => tendsto_nhds_unique (hf (a + b)) (by simpa using (hf a).add (hf b)) }
  have lim : ∀ a ∈ IntegralClosureRat T, Tendsto (fun w => val (φ w) a) 𝒰 (𝓝 (val φ₁ a)) := fun a ha => by
    simp only [val_of _ ha]; exact hf _
  obtain ⟨g, hg⟩ := exists_conj_of_same_base_point h0 hT hξ φ₀ φ₁ fun i => tendsto_nhds_unique (lim _ (apply_mem_integralClosureRat T i)) (by
    simp only [hφ]; exact ((continuous_apply i).tendsto _).mono_left h𝒰)
  have : Tendsto (fun w k => val (tw (φ w) g) (ξ k)) 𝒰 (𝓝 fun k => val φ₀ (ξ k)) := tendsto_pi_nhds.2 fun k => by
    simp only [val_tw _ g (hξ k), ← hg]
    exact lim _ (map_mem_integralClosureRat (g : L →+* L) (aut_T g) (hξ k))
  exact mem_of_superset (this hW) fun w hw => ⟨_, fun i => by rw [val_tw _ g (apply_mem_integralClosureRat T i), aut_T, hφ], hw⟩

end SiegelZilberPink.SiegelHeightBound.HeightFractionEquations
