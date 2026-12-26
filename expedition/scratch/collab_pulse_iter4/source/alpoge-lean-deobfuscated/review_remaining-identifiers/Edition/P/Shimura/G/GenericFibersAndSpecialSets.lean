/- Reading edition
Characterizes spans over rational subspaces by rational functionals and finds minimal
generic fibres containing points. It shows these fibres are permuted by the action and
identifies special sets with orbits of generic fibres.
-/

import P.Shimura.S.SaturatedProductsAndGenericFibers
import P.Shimura.L.LocalExpansionAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.HasLocalProductExpansion
section
open Matrix Complex PureShimura2 PureShimura2.L Set Module
open Siegel4.FiniteIndexZilberPink (closed_iff2 PeriodRepresentation)
open Siegel2.F (hom_isSaturated)
theorem mem_span_iff_rational_functionals {ι R : Type} [Fintype ι] [Field R] [CharZero R] {U : Submodule ℚ (ι → ℚ)} {y : ι → R} :
    y ∈ MixedShimura2.spanOver2 R (U : Set (ι → ℚ)) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  unfold MixedShimura2.spanOver2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ a x : Vec2 n ℂ} {Γ : Subgroup (IntGL n)} {γ : IntGL n} {G : Submodule ℚ (Fin n ⊕ Fin n → ℚ)}
theorem countable_rational_submodules : Countable (Submodule ℚ (Fin n ⊕ Fin n → ℚ)) := Function.Surjective.countable
  (f := fun s : Finset (Fin n ⊕ Fin n → ℚ) => Submodule.span ℚ (s : Set (Fin n ⊕ Fin n → ℚ))) fun U => IsNoetherian.noetherian U
theorem exists_minimal_generic_fiber (u : x ∈ hermitianDomain2 D μ₀) :
    ∃ G, IsLieClosed2 D G ∧ x ∈ eval2 D μ₀ a G ∧ ∀ G', IsLieClosed2 D G' → x ∈ eval2 D μ₀ a G' → eval2 D μ₀ a G ⊆ eval2 D μ₀ a G' :=
  ⟨sInf {G | IsLieClosed2 D G ∧ x ∈ eval2 D μ₀ a G}, ⟨fun y v z w => Submodule.mem_sInf.2 fun _ h => h.1.1 y (sInf_le h v) z (sInf_le h w),
    fun s m => ⟨Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).1, Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).2⟩⟩,
    ⟨u, mem_span_iff_rational_functionals.2 fun φ => Submodule.mem_sInf.2 fun _ h => mem_span_iff_rational_functionals.1 h.2.2 φ⟩,
    fun G' t m _ h => ⟨h.1, mem_span_iff_rational_functionals.2 fun φ => Submodule.mem_sInf.1 (mem_span_iff_rational_functionals.1 h.2 φ) G' ⟨t, m⟩⟩⟩
theorem action_maps_fiber (h : IsIntegralAutomorph D μ₀ γ⁻¹) (u : IsLieClosed2 D G) : ∃ G', IsLieClosed2 D G' ∧ ac γ '' eval2 D μ₀ a G = eval2 D μ₀ a G' := by
  let L := (fromBlocks (1 : SquareMatrix n ℚ) 0 0 (hgZero2 ℚ γ⁻¹)).mulVecLin
  have e : ∀ y, L y = Sum.elim (y ∘ .inl) (hgZero2 ℚ γ⁻¹ *ᵥ y ∘ .inr) := fun y => by simp [L, fromBlocks_mulVec]
  have k : ∀ μ, μ ∈ eval2 D μ₀ a (G.comap L) ↔ ac γ⁻¹ μ ∈ eval2 D μ₀ a G := fun μ =>
    and_congr ⟨h.mem_hom_iff_intertwines, fun v => act_inv_act γ⁻¹ μ ▸ h.mem' v⟩ (mem_span_iff_rational_functionals.trans (.trans (forall_congr' fun φ => iff_of_eq (congrArg (· ∈ G)
      ((e _).trans (funext fun o => by
        cases o <;> simp [ac, mulVec, dotProduct, ← zsmul_eq_mul])))) mem_span_iff_rational_functionals.symm))
  refine ⟨G.comap L, ⟨fun y v z w => ?_, fun s m => ⟨?_, ?_⟩⟩, Subset.antisymm (forall_mem_image.2 fun μ m =>
    (k _).2 ((act_inv_act γ μ).symm ▸ m)) fun μ m => ⟨_, (k μ).1 m, act_inv_act γ⁻¹ μ⟩⟩ <;> rw [Submodule.mem_comap, e]
  · simpa only [e, Sum.elim_comp_inl, Sum.elim_comp_inr, (h.preserves_lie_cast ℚ).monoElt] using u.1 _ v _ w
  · exact (congrArg (Sum.elim s · ∈ G) (mulVec_zero _)).mpr (u.2 s m).1
  · exact (congrArg (Sum.elim (fun _ => 0) · ∈ G) (funext fun i => Rat.cast_injective (α := ℂ) (congrFun
      ((intMatrix_mulVec_ratCast s).symm.trans (h.perm_apply_eq_of_fixes_torsion (mem_weightTwo_of_mem_span (Submodule.subset_span ⟨s, m, rfl⟩)))) i))).mpr (u.2 s m).2
variable (aut : domainAutomorphismProperties) (hOrderAux : formClosureAndSeparation) (p : μ₀ ∈ periodPoints2 D)
include aut p
theorem generic_fiber_closure_property (u : IsLieClosed2 D G) : IsStableUnderUnipotentAction D (eval2 D μ₀ a G) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (mem_weightTwo_of_mem_span c), by
  let j := (fromRows (0 : SquareMatrix n ℂ) (1 : SquareMatrix n ℂ)).mulVecLin
  have e : ∀ y, j y = Sum.elim (0 : Vec2 n ℂ) y := fun y => by simp [j, fromRows_mulVec]
  rw [show Sum.elim a ((1 + ad D.L ℂ s) *ᵥ x) = Sum.elim a x + j (ad D.L ℂ s *ᵥ x) by
    rw [e, add_mulVec, one_mulVec]; ext o; cases o <;> simp]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (j ∘ₗ toLin' (ad D.L ℂ s) ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)
    (MixedShimura2.spanOver2 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap (j ∘ₗ (mulVecBilin ℂ ℂ).flip (splitting_map ℂ (y ∘ .inr)) ∘ₗ adLinear D.L ℂ)
    (MixedShimura2.spanOver2 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  refine Submodule.subset_span ⟨_, u.1 _ (u.2 z d).2 y b, (((congrArg j (ad_ratCast_mulVec z _)).trans (e _)).trans (funext fun o => ?_)).symm⟩
  cases o
  · exact ((congrArg (fun A => ((A *ᵥ _) _ : ℚ) : SquareMatrix n ℚ → ℂ) ad_zero).trans (by simp)).symm
  · rfl⟩
theorem special_iff_generic_fiber {S} : isGraphSpecial D μ₀ Γ a S ↔ ∃ G, IsLieClosed2 D G ∧ (eval2 D μ₀ a G).Nonempty ∧ S = hom_isSaturated ac Γ (eval2 D μ₀ a G) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by
    rw [← hull_eq_orbit_of_stable (generic_fiber_closure_property aut p u)]
    exact and_congr_left fun e => e ▸ ⟨fun ⟨_, x, m, _⟩ => ⟨x, m⟩, fun ⟨x, m⟩ => ⟨x, x, m, equiv_refl x⟩⟩)
include hOrderAux
theorem zilber_pink_of_arithmetic_subgroup (n1 : Siegel2.F.hNPos4) (hNormBound35 : Siegel2.F.ApproximateQuadraticFormPrinciple) (hTransfer50 : Siegel2.F.QuotientByGroupTransfer) {a₁ : Vec2 n ℂ}
    (sp : ∀ Λ S, IsArithmeticSubgroup D μ₀ Λ → isGraphSpecial D μ₀ Λ a₁ S → Siegel2.F.Subvariety2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Λ) S) {Γ₀ N} (a₀ : IsArithmeticSubgroup D μ₀ Γ₀) (a : IsArithmeticSubgroup D μ₀ Γ)
    (n0 : Siegel2.F.NoetherianClosedSystem (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ₀)) (hStepAux5 : Siegel4.FiniteIndexZilberPink.GeneralPosition2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ₀))
    (o : Siegel2.F.OptFinite2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ₀) (isGraphSpecial D μ₀ Γ₀ a₁))
    (d : IsGreatest (Siegel2.F.chains2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ₀) (hermitianDomain2 D μ₀)) N) :
    MixedShimura2.ZilberPinkHolds2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) (isGraphSpecial D μ₀ Γ a₁) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := period_representation_of_normal_subgroup aut hOrderAux p a₀ b (l.trans inf_le_right) nm
  have c' := period_representation_of_normal_subgroup aut hOrderAux p a b (l.trans inf_le_left) nm
  have no := c.closed_set_dimension_axioms n0.wf n0.bdd
  have mv : ∀ {G}, IsArithmeticSubgroup D μ₀ G → ∀ S, isGraphSpecial D μ₀ Λ a₁ S → ∀ γ ∈ (⊤ : Subgroup G), isGraphSpecial D μ₀ Λ a₁ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (special_iff_generic_fiber aut p).1 h
    obtain ⟨U', u', e⟩ := action_maps_fiber (a := a₁) (g.1 _ γ⁻¹.2) u
    refine (special_iff_generic_fiber aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [act_mul2, act_inv_act, act_mul2]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← act_mul2]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', isGraphSpecial D μ₀ G a₁ S' ↔ ∃ S, isGraphSpecial D μ₀ Λ a₁ S ∧ S' = hom_isSaturated (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [special_iff_generic_fiber aut p, outSlot]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (orbit_orbit_of_le l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, orbit_orbit_of_le l]⟩⟩
  have := countable_rational_submodules (n := n)
  have hCountableRangeSpec := Siegel4.FiniteIndexZilberPink.exists_local_minimal_denominator (c.gen n1 no hStepAux5) ((countable_range fun U => MixedShimura2.hull2 (Eqv D Λ) (eval2 D μ₀ a₁ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp Λ S b) fun x u => by
    obtain ⟨U₀, u₀, m, lt⟩ := exists_minimal_generic_fiber (a := a₁) u
    refine ⟨_, ⟨(special_iff_generic_fiber aut p).2 ⟨U₀, u₀, ⟨x, m⟩, rfl⟩, subset_orbit m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (special_iff_generic_fiber aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := action_maps_fiber (a := a₁) (b.1 _ (inv_mem v)) a
    obtain ⟨z, w, rfl⟩ := e'.ge (lt U' a' (e'.le ⟨y, t, e.symm⟩) t')
    exact ⟨δ * γ, mul_mem v' v, z, w, (act_mul2 _ _ z).symm⟩
  obtain ⟨hBound47, -, hDeg17, hSpec44, hActionConclusion⟩ := hTransfer50 _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (isGraphSpecial D μ₀ Γ a₁) no c'.act c'.finite_top c'.cl (mv a)
    (up (l.trans inf_le_left)) hCountableRangeSpec
  have op := hActionConclusion (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) hCountableRangeSpec o)
  have hl := fun W h => (((hOrderAux _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) Y → x ∈ Y → MixedShimura2.hull2 (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [Siegel4.FiniteIndexZilberPink.chains_eq_of_saturated c.cl n1 no c.act c.finite_top (Siegel4.FiniteIndexZilberPink.saturate_subset c.act subset_rfl), ← hDeg17] at d
  refine ⟨⟨fun x u => ⟨closed_iff2.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, eqv_action (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, equiv_refl x⟩).imp (k y) (k z)⟩, hl, hSpec44.1, d, hSpec44.2⟩, op, hNormBound35 _ _ _ _ hBound47 hSpec44 op⟩
  obtain ⟨F, f1, f2, hFSpec⟩ := (hOrderAux _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ hFSpec x rfl⟩ m).2 F rfl⟩

end
open Matrix PureShimura2 Set MixedShimura2.ProjectiveTransfer
open MixedDatum hiding up
open Siegel2.F (coordForm)
theorem main_statement_of_inputs3 (A : OptimalSubvarietyInputs) (lv : F.CanonicalHeights2) (pd : LinearGroup.ProductDatumExists) : GenericFiberAssembly := by
  rintro hInitialInput l1 w0 emb hDim aut hOrderAux grp coordinate_closed_implies_growth_closed hPrimeCase ta hDegreeBound exists_partner_of_degree_closure hLambdaCriterion mod alg ⟨S, zp⟩ n D μ₀ Γ p a a₁ ha
  obtain ⟨n1, hNormBound35, hTransfer50, hFourthProperty, tr, mu⟩ : Siegel2.F.hNPos4 ∧ Siegel2.F.ApproximateQuadraticFormPrinciple ∧ Siegel2.F.QuotientByGroupTransfer ∧ Siegel2.F.ModelDimensionFormula ∧ MixedShimura2.ProjectedTransportBound ∧ MixedShimura2.ThetaModelExistence :=
    ⟨A.G.f.hNSucc, A.G.f.hApproxQuadForm, A.G.f.hFieldStep2, A.G.f.hFieldInput, A.k.projTransport, A.b.stabilizer2⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := level2 (level2 (level2 (w0 g) (grp n D μ₀ p g r B 𝔲 e)) (level2 (coordinate_closed_implies_growth_closed g) (hPrimeCase g)))
    (level2 (level2 (mod g) (level2 (alg g) (zp g))) (mu g))
  have hThreeDvdThreeMul := dvd_mul_right 3 M
  obtain ⟨⟨⟨w0, Γ₀, gp⟩, coordinate_closed_implies_growth_closed, hPrimeCase⟩, ⟨mod, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.hyPolar.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) hThreeDvdThreeMul).1
  have gen := (w0 r 𝔲 𝒟 hThreeDvdThreeMul B _ _ _ bs).2
  replace coordinate_closed_implies_growth_closed := coordinate_closed_implies_growth_closed r 𝔲 𝒟 hThreeDvdThreeMul B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace hPrimeCase := hPrimeCase r 𝔲 𝒟 hThreeDvdThreeMul B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨⟨𝒯, hFamilySpec⟩, par⟩ := mod r 𝔲 𝒟 hThreeDvdThreeMul B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 hThreeDvdThreeMul B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 hThreeDvdThreeMul B
  beta_reduce at coordinate_closed_implies_growth_closed hPrimeCase alg zp
  generalize stateAt 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen coordinate_closed_implies_growth_closed hPrimeCase hFamilySpec par alg zp
  clear w0 mod mu bs h
  obtain ⟨l1, hLocalAux⟩ := l1 g r B
  replace l1 := l1 𝔲 e.hyPolar.1
  obtain ⟨d1, d2, d3, -⟩ := hDim n D μ₀ p g r B 𝔲 e
  have no := (hFourthProperty _ _ _ _ _ hFamilySpec).1
  have m : ∀ μ ∈ hermitianDomain2 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have hThetaEqvIff : ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, Siegel2.NonzeroScalarProportional (θ (e.σ μ)) (θ (e.σ μ')) ↔ Eqv D Γ₀ μ μ' := fun μ u μ' v =>
    (par _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).2
  have hDomainSpec : ∀ 𝓕, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) 𝓕 (hermitianDomain2 D μ₀) := fun _ => ⟨∅, empty_subset _, by simp⟩
  have hl := fun W h => (((hOrderAux _ D μ₀ p Γ₀ gp.1).1 W).1 h).2
  have cl : ∀ W, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (coordForm fun μ => θ (e.σ μ)) W → Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ₀) W := fun W c =>
    ((hOrderAux _ D μ₀ p Γ₀ gp.1).1 W).2 ⟨coordinate_closed_implies_growth_closed W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := (hl _ (hDomainSpec _)).le ⟨x, closed_subset_ambient c u, q⟩
      (mem_closed_of_proportional c (closed_subset_ambient c u) v ((hThetaEqvIff _ (closed_subset_ambient c u) _ v).2 q)).2 u) fun x u => ⟨x, u, equiv_refl x⟩⟩
  have ul : ∀ {W Z}, W ⊆ hermitianDomain2 D μ₀ → Siegel2.F.Closed2 (B.X r) (coordForm θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → up (B.X r) θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (mem_closed_of_proportional c (m x (s u)) t q).2 (h x u)
  have hUpMono : ∀ {W W'}, W ⊆ W' → up (B.X r) θ e.σ W ⊆ up (B.X r) θ e.σ W' := fun s T ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩
  obtain ⟨E₂, e₂, pr⟩ := pd B.E B.E
  obtain ⟨outSlot, zp⟩ := zp _ (m a₁ ha)
  have uo : ∀ W ⊆ hermitianDomain2 D μ₀, Siegel2.F.Closed2 (B.X r) (coordForm θ) (levelOrbit (3 * M) (e.σ '' W)) → up (B.X r) θ e.σ W = levelOrbit (3 * M) (e.σ '' W) := fun W s c =>
    Subset.antisymm (ul s c fun x t => mem_orbit_hull ⟨x, t, rfl⟩) fun T t => by
      obtain ⟨γ, b, δ, b', _, ⟨x, y, rfl⟩, q⟩ := id t
      exact ⟨closed_subset_ambient c t, x, y, (par _ (m x (s y)) _ (closed_subset_ambient c t)).2 ⟨γ, b, δ, b', _, ((hLocalAux _ _).2 (l1 _ (m x (s y))).2.1).1, q⟩⟩
  have sU : ∀ U, IsLieClosed2 D U → (eval2 D μ₀ a₁ U).Nonempty → IsOptimalOrbit (3 * M) 𝔲 (e.σ a₁) (up (B.X r) θ e.σ (eval2 D μ₀ a₁ U)) := fun U u v => by
    obtain ⟨𝔥, G, k1_2, k2⟩ := (hDegreeBound n D μ₀ p g r B 𝔲 e a₁ ha E₂ e₂ pr).1 U u v
    have : IsOptimalOrbit (3 * M) 𝔲 (e.σ a₁) (levelOrbit (3 * M) (e.σ '' eval2 D μ₀ a₁ U)) :=
      ⟨E₂, e₂, 𝔥, G, pr, (v.image _).mono fun _ => mem_orbit_hull, k1_2, by rw [k2]⟩
    rwa [uo _ (fun _ x => x.1) (outSlot.1 _ this).1]
  have hExistsFiberInZ : ∀ Z, IsOptimalOrbit (3 * M) 𝔲 (e.σ a₁) Z → ∀ x ∈ hermitianDomain2 D μ₀, e.σ x ∈ Z → ∃ U, IsLieClosed2 D U ∧ x ∈ eval2 D μ₀ a₁ U ∧ ∀ y ∈ eval2 D μ₀ a₁ U, e.σ y ∈ Z := by
    intro Z s x u v
    have c := closed_subset_ambient (outSlot.1 _ s).1
    obtain ⟨E', e', 𝔥, G, hGCondition, -, k, rfl⟩ := s
    obtain ⟨γ, b, δ, b', z, t, q⟩ := v
    have i := MixedShimura2.fixes_low_of_mem_level_group A.l b
    have i' := MixedShimura2.fixes_low_inv A.l i
    obtain ⟨transformedData, G', k', w⟩ := ta g r B 𝔲 E' e' 𝔥 G γ δ (roundedWeight_le_scaled lv _ hThreeDvdThreeMul b') hGCondition i k
    have x' : ExplicitAbc B B e' transformedData G' (e.σ a₁) (e.σ x) := q ▸ (w _ z (c (mem_orbit_hull t))).1 t
    obtain ⟨U, u', f⟩ := (hDegreeBound n D μ₀ p g r B 𝔲 e a₁ ha E' e' hGCondition).2 transformedData G' k' x u x'
    refine ⟨U, u', f.ge ⟨u, x'⟩, fun y h => ?_⟩
    obtain ⟨_, -, -, mm, -⟩ := (hInitialInput g r B).1 _ i' _ (roundedWeight_le_scaled lv _ hThreeDvdThreeMul (inv_mem b'))
    have hActionInvCancel : modularAction γ δ (modularAction γ⁻¹ δ⁻¹ (e.σ y)) = e.σ y := by simpa using action_inv_cancel4 A i' δ⁻¹ (m y h.1)
    exact ⟨γ, b, δ, b', _, (w _ _ (mm _ (m y h.1)).1).2 (hActionInvCancel.symm ▸ (f.le h).2), hActionInvCancel.symm⟩
  have hTopLocusEqDomain : domain2 D μ₀ ⊤ = hermitianDomain2 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => PureShimura2.L.mem_span_iff_functionals.2 fun _ => trivial
  have hTopFiberEqDomain : eval2 D μ₀ a₁ ⊤ = hermitianDomain2 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => mem_span_iff_rational_functionals.2 fun _ => trivial
  have hTopAdmissible : IsLieClosed2 D ⊤ := ⟨fun _ _ _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
  have m0 : μ₀ ∈ domain2 D μ₀ ⊤ := hTopLocusEqDomain.ge (mem_connectedComponentIn p)
  have sY := hTopFiberEqDomain ▸ sU ⊤ hTopAdmissible ⟨_, hTopFiberEqDomain.ge ha⟩
  have hLambdaZSpec := fun Λ Z b h => exists_partner_of_degree_closure _ D μ₀ p Λ Z b ((hLambdaCriterion _ D μ₀ p Λ a₁ ha).1 Z h)
  have hWSpec := fun {W} c => closed_up_of_closed_image (outSlot.1 _ sY).1 (hPrimeCase W c)
  have mu := fun {W} c {x} => mem_up_iff m (hPrimeCase W c) (p := x)
  have hPreimageUpEq : ∀ W, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ₀) W → {x ∈ hermitianDomain2 D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨closed_subset_ambient c h, (mu c (closed_subset_ambient c h)).2 h⟩⟩
  have := countable_rational_submodules (n := n)
  obtain ⟨hBound47, -, hDeg17, hSpec44⟩ := tr _ _ _ (forms2 D μ₀ Γ₀) (isGraphSpecial D μ₀ Γ₀ a₁) _ _ _ (up (B.X r) θ e.σ) no outSlot
    ⟨⊤, hTopAdmissible.1, hTopAdmissible.2, ⟨_, ha⟩, ((congrArg _ hTopFiberEqDomain).trans (hl _ (hDomainSpec _))).symm⟩
    (fun W W₁ => by ext T; simp only [MixedShimura2.ProjectiveTransfer.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [MixedShimura2.ProjectiveTransfer.up]) ⟨fun W c => ⟨hWSpec c, hUpMono (closed_subset_ambient c)⟩, fun W c W₁ c₁ e => by rw [← hPreimageUpEq W c, e, hPreimageUpEq W₁ c₁],
      fun W' c => ⟨_, cl _ (dropUnit m c.1), up_preimage_eq_of_subset m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (dropUnit m (no.union _ _ (hWSpec c) (hWSpec c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [hPreimageUpEq W c, hPreimageUpEq W₁ c₁] at this)
    (by simpa using cl _ (dropUnit m no.empty)) fun Z => ⟨fun h => ⟨(hLambdaZSpec Γ₀ Z gp.1 h).1, by
      have c := closed_subset_ambient (hLambdaZSpec Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      obtain ⟨_, t, t', -⟩ := t
      have s := sU U ⟨u, u'⟩ ⟨t, t'⟩
      rwa [Subset.antisymm (ul c (outSlot.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (hThetaEqvIff _ q.1.1 _ (c v)).2 q.2⟩)
        (hUpMono fun x v => ⟨x, v, equiv_refl x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (eval2 D μ₀ a₁ U)) ''
        {U | IsLieClosed2 D U ∧ (eval2 D μ₀ a₁ U).Nonempty ∧ eval2 D μ₀ a₁ U ⊆ Z}) (outSlot.1 _ s) ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (outSlot.1 _ (sU U u.1 u.2.1)).1) fun T ⟨t, x, v, q⟩ => by
          obtain ⟨U, u, i, k⟩ := hExistsFiberInZ _ s x (closed_subset_ambient c v) ((mu c (closed_subset_ambient c v)).2 v)
          exact ⟨_, ⟨U, ⟨u, ⟨x, i⟩, fun y z => (mu c z.1).1 (k y z)⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t.mono l, Subset.antisymm (fun x v => (q ((mu c (closed_subset_ambient c v)).2 v)).2.imp fun y z =>
        ⟨z.1, (hThetaEqvIff _ z.1.1 _ (closed_subset_ambient c v)).1 z.2⟩) fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine zilber_pink_of_arithmetic_subgroup aut hOrderAux p n1 hNormBound35 hTransfer50 hLambdaZSpec gp.1 a hBound47 (fun V v 𝒵 hZCondition hZSpec u => ?_) (hSpec44 fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨hWSpec v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (closed_subset_ambient v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (dropUnit m y)) (cl _ (dropUnit m y')) fun x t => (s ((mu v.1 (closed_subset_ambient v.1 t)).2 t)).imp
        (And.intro (closed_subset_ambient v.1 t)) (And.intro (closed_subset_ambient v.1 t))).imp (fun h => ul (closed_subset_ambient v.1) y fun x t => (h t).2)
        fun h => ul (closed_subset_ambient v.1) y' fun x t => (h t).2⟩ (hZCondition.image _) (forall_mem_image.2 fun Z z => hWSpec (hZSpec Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (hZSpec Z z) (closed_subset_ambient v.1 t)).1 (q ((mu v.1 (closed_subset_ambient v.1 t)).2 t))⟩
  · obtain ⟨k1_2, k2, hTopConclusion⟩ := d3 ⊤ (fun _ _ _ _ => trivial) _ m0
    have := alg _ _ ((hLocalAux _ _).1 k1_2).1 (k2 le_top)
    rw [hTopConclusion, hTopLocusEqDomain] at this
    rw [← uo _ subset_rfl this.1.1, d1, d2] at this
    rw [hDeg17, ← this.2, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ this.1).1

end MixedShimura3.HasLocalProductExpansion
