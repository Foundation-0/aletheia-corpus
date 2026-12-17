/- Reading edition
Shows that the degree-D part of an ideal has finitely many generators with integral models
at almost all valuations, and uses this to derive normalized general-type generators with
discriminant-bounded denominators.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Hypersurfaces.V.ValuationUnitsAndLogarithmicBounds

set_option autoImplicit false
namespace ProjectiveVarieties2.B
open MvPolynomial hiding funext
open NumberField IsDedekindDomain SmoothHypersurfaces2 Module
namespace IntegralGenerators
variable {N n c D : ℕ} {K : Type} [Field K] {O : ValuationSubring K} {I : Ideal (Poly2 N K)}
theorem weightedColumnBlocks {A : Type} [CommRing A] [IsNoetherianRing A] (J : Ideal (Poly2 N A)) (D : ℕ) : ∃ (q : ℕ) (G : Fin q → Poly2 N A),
    ∀ f, f ∈ Submodule.span A (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous D := by
  obtain ⟨q, G, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Submodule.FG.of_le_of_isNoetherian (S := J.restrictScalars A ⊓ homogeneousSubmodule (Fin N) A D)
    (T := restrictTotalDegree (Fin N) A D) fun f m => (mem_restrictTotalDegree _ _ _).2 (IsHomogeneous.totalDegree_le m.2))
  exact ⟨q, G, fun f => by rw [e]; rfl⟩
theorem mem_gen_of_mem_span {A J : Type} [CommRing A] {G : J → Poly2 N A} {f : Poly2 N A} (h : f ∈ Submodule.span A (Set.range G)) : f ∈ gen G := Submodule.span_le_restrictScalars A _ _ h
theorem gen_le_gen_of_forall_exists {A J J' : Type} [CommRing A] {G : J → Poly2 N A} {G' : J' → Poly2 N A} (h : ∀ j, ∃ i, G' i = G j) : gen G ≤ gen G' := Ideal.span_mono (Set.range_subset_iff.2 h)
variable (c D O I) in
def P : Prop := ∃ (q : ℕ) (G : Fin q → Poly2 N O), (∀ j, map O.subtype (G j) ∈ I ∧ (G j).IsHomogeneous D) ∧ MinorsNonvanishing c G
variable (o : EquationLaws)
include o
theorem P.symplecticIndex_of_span_subset (h : P c D O I) {J : Type} [Fintype J] {G : J → Poly2 N O} (s : ∀ f, map O.subtype f ∈ I ∧ f.IsHomogeneous D → f ∈ gen G) : MinorsNonvanishing c G := by
  obtain ⟨q, G₁, a, r⟩ := h
  refine (o.smooth N c O _ J (Sum.elim G G₁) G 1 ?_).1 fun k _ φ x p => ?_
  · rw [(o.move N O _ 1).1]
    exact le_antisymm (Ideal.span_mono fun _ ⟨j, e⟩ => ⟨.inl j, e⟩) (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => by
      cases j; exacts [Ideal.subset_span ⟨_, rfl⟩, s _ (a _)]))
  · obtain ⟨ι, κ, e⟩ := r k φ x ⟨p.1, fun f m => p.2 f (gen_le_gen_of_forall_exists (G := G₁) (fun j => ⟨.inr j, rfl⟩) m)⟩
    exact ⟨.inr ∘ ι, κ, e⟩
theorem P.of_move_integral (h : P c D O I) {g : GL (Fin N) K} (m : ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) : P c D O (move g I) := by
  obtain ⟨q, G, a, r⟩ := h
  obtain ⟨g₀, e⟩ := LocalEquivalenceHeightBounds.lift O g m
  refine ⟨q, fun j => subst g₀.val (G j), fun j => ⟨?_, (o.subst N O _).2.2.1 _ _ (a j).2⟩, (o.smooth N c O _ _ G _ g₀ ((o.move N O ⊥ g₀).2.2.2.2.1 _ G)).1 r⟩
  rw [((o.subst N O _).2.2.2.2.2.1 K O.subtype).1, e]
  exact ((o.move N K I g).2.1 _).2 (a j).1
theorem exists_finset_eventually_holds {q : ℕ} {G : Fin q → Poly2 N K} (a : ∀ j, G j ∈ I ∧ (G j).IsHomogeneous D) (r : MinorsNonvanishing c G) : ∃ T : Finset K, ∀ O : ValuationSubring K, (∀ x ∈ T, x ∈ O) → P c D O I := by
  classical
  obtain ⟨u, e, u0, h⟩ := o.hSolutions N K _ K (Sum.elim G fun p : (Fin c → Fin q) × (Fin c → Fin N) => jacobianMinor G p.1 p.2) (Sum.elim (fun _ => D) fun _ => c * (D - 1)) (RingHom.id K)
    (fun j => by cases j; exacts [(a _).2, (o.gen N K _ G).2.2.1 D c (fun j => (a j).2) _ _]) fun k _ ψ x p => by
      obtain ⟨ι, κ, e⟩ := r k _ x ⟨p.1, fun f m => p.2 f (gen_le_gen_of_forall_exists (G := G) (fun j => ⟨.inl j, rfl⟩) m)⟩
      exact e (p.2 _ (Ideal.subset_span ⟨.inr (ι, κ), rfl⟩))
  choose w hw using fun l => Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.unit_mul_mem_iff_mem _ ((Ne.isUnit u0).map C)).1 (h l))
  refine ⟨Finset.univ.biUnion (fun j => (G j).coeffs) ∪ Finset.univ.biUnion fun l => Finset.univ.biUnion fun j => (w l j).coeffs, fun O m => ?_⟩
  have li : ∀ f : Poly2 N K, (∀ x ∈ f.coeffs, x ∈ O) → ∃ f₀, map O.subtype f₀ = f := fun f k => mem_range_map_iff_coeffs_subset.2 fun x p => ⟨⟨x, k x p⟩, rfl⟩
  choose G₀ e₀ using fun j => li (G j) fun x p => m x (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, p⟩))
  choose w₀ e₁ using fun l j => li (w l j) fun x p => m x (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, p⟩⟩))
  obtain rfl : quarterMin O.subtype G₀ = G := funext e₀
  refine ⟨q, G₀, fun j => ⟨(a j).1, (a j).2.of_map O.subtype_injective⟩, fun k _ φ x p => by_contra fun z => p.1 (funext fun l => by_contra fun n => pow_ne_zero e n ?_)⟩
  have s : ∑ j, w₀ l j * Sum.elim G₀ (fun p : (Fin c → Fin q) × (Fin c → Fin N) => jacobianMinor G₀ p.1 p.2) j = X l ^ e := map_injective _ O.subtype_injective (by
    rw [map_pow, map_X, ← hw l, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, e₁]
    cases j; exacts [rfl, congrArg _ (((o.gen N O _ G₀).2.2.2 K O.subtype).2.1 _ _ _).symm])
  have := congrArg (eval₂Hom φ x) s
  rw [map_pow, eval₂Hom_X', map_sum] at this
  refine this.symm.trans (Finset.sum_eq_zero fun j _ => (map_mul _ _ _).trans (mul_eq_zero_of_right _ ?_))
  cases j; exacts [p.2 _ (Ideal.subset_span ⟨_, rfl⟩), by_contra fun b => z ⟨_, _, b⟩]
theorem generators_saturate_and_stay_prime [CharZero K] (generates2 : CompleteIntersectionCriterion) (m : importedIsModel n D 0 0 I) {J : Type} [Fintype J] {G : J → Poly2 N K} (a : ∀ j, G j ∈ I ∧ (G j).IsHomogeneous D)
    (s : ∀ f, f ∈ I ∧ f.IsHomogeneous D → f ∈ gen G) : hom_isSaturated (gen G) = I ∧ MinorsNonvanishing (N - (n + 1)) G ∧ IsSmoothCanonical n D 0 0 G ∧ ∀ (L : Type) [Field L] [Algebra K L],
      (hom_isSaturated (gen (quarterMin (algebraMap K L) G))).IsPrime := by
  have e : gen G = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous D} := le_antisymm (Ideal.span_mono (Set.range_subset_iff.2 a)) (Ideal.span_le.2 s)
  obtain rfl : hom_isSaturated (gen G) = I := Ideal.ext fun f => by rw [m.cut f, e]; rfl
  obtain ⟨s₁, s₂, -, -, s₅, s₆, -⟩ := o.sat N K (gen G)
  obtain ⟨e, γ, cn⟩ := m.canonical
  replace cn := (s₆ _ _ _ _ _).1 cn
  have f := fun (k : Type) [Field k] (φ : K →+* k) x (p : On2 (gen G) φ x) => (cn.2 k φ x p.1 p.2).elim fun w h => h.elim fun _ h =>
    ((((o.gen N K J G).1 k φ x).2 p).2 n w ⟨h.1, h.2.1⟩).2
  have pr : ∀ (L : Type) [Field L] [Algebra K L], (hom_isSaturated (gen (quarterMin (algebraMap K L) G))).IsPrime := fun L _ _ => by
    obtain ⟨Q, q, b, -⟩ := m.integral L (algebraMap K L)
    rwa [((o.gen N K J G).2.2.2 L _).1, (o.field N K L _).2.1, ← s₂, ← (o.field N K L _).2.1, ← show Q = hom_isSaturated _ from Ideal.ext b]
  have p₀ : (hom_isSaturated (gen G)).IsPrime := by
    have := pr K
    rwa [show quarterMin (algebraMap K K) G = G from funext fun j => map_id _] at this
  refine ⟨rfl, fun k _ φ x p => (f k φ x p).1, ⟨fun j => (a j).2, generates2 N _ K J G (fun k _ φ x p => (f k φ x p).1) fun ι κ => s₂.le (fun l => ⟨1, ?_⟩ : IsSaturated2 _ _), e, γ, cn⟩, pr⟩
  obtain ⟨t, h⟩ := s₅ _ (fun k _ φ x p => (f k φ x p).2 ι κ) l
  rw [pow_one]
  exact p₀.mem_of_pow_mem t (s₁ h)
theorem isFunctionField_mulVec_of_move {J R : Type} [Field R] [Algebra K R] {G : J → Poly2 N K} {g : GL (Fin N) K} (e : hom_isSaturated (gen G) = move g I) {x : Fin N → R} (h : IsGeneratingGenericPoint G x) :
    BirationalCase2.IsHomogeneousGenericPoint I ((g.val.map (algebraMap K R)).mulVec x) := by
  obtain ⟨y, hyDef⟩ : ∃ y, y = (g.val.map (algebraMap K R)).mulVec x := ⟨_, rfl⟩
  have ex : x = ((g⁻¹).val.map (algebraMap K R)).mulVec y := by
    rw [hyDef, Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  refine ⟨fun f m p => ?_, ?_⟩
  · rw [← (o.move N K I g).2.1, ← e]
    refine (h.1.2 _ m ((o.subst N K f).2.2.1 _ _ p)).trans (Eq.congr_left ?_)
    rw [subst, comp_aeval_apply]
    exact congrArg (aeval · f) (funext fun i => by simp [Matrix.mulVec, dotProduct])
  obtain ⟨l, n⟩ := Function.ne_iff.1 (show y ≠ 0 from fun z => h.1.1 (by rw [ex, z, Matrix.mulVec_zero]))
  rw [← hyDef]
  have b : ∀ i, x i / y l ∈ IntermediateField.adjoin K {w | ∃ i j, w = y i / y j} := fun i => by
    rw [congrFun ex i, Matrix.mulVec, dotProduct, Finset.sum_div]
    exact sum_mem fun j _ => by rw [mul_div_assoc]; exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨j, l, rfl⟩)
  refine top_unique (h.2.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
  rintro _ ⟨i, j, rfl⟩
  rw [← div_div_div_cancel_right₀ n]
  exact div_mem (b i) (b j)
end IntegralGenerators
open IntegralGenerators in
theorem normalized_generators_of_inputs : ImportedFoundations → GenericPointBaseChange → GenericPointExistence → IntegralGeneratorsBoundedDenominator → NormalizedGeneratorsOutsideS := by
  classical
  intro o _ pt hSetup N n d r
  have k := o.toDirectionsIncluded.toFormLaws.toEquationLaws
  obtain ⟨hSat, -, hSection9⟩ := o.orderInput
  obtain ⟨hBound, hSection9⟩ := hSection9 (N + d)
  generalize hSat (N + d) = D at hBound hSection9
  obtain ⟨c₁, g1⟩ := o.glue N r
  obtain ⟨c₂, g2⟩ := hSetup N D r
  refine ⟨c₁ * c₂ + (c₁ + c₂), D, fun K _ _ hr S I ⟨hIntegral, cut, gt, red⟩ => ?_⟩
  obtain ⟨-, D1, -⟩ := LocalEquivalenceHeightBounds.norm2 S
  obtain ⟨hPresentation, hMinPoly⟩ := o.heightInput.2 K
  have m₀ : importedIsModel n d 0 0 I := ⟨cut, hIntegral.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (hIntegral.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.additionLawsExistIff N n K I).1 d 0 0 m₀).2.2 D (le_add_self.trans hBound)
  obtain ⟨q, F, hF⟩ := weightedColumnBlocks I D
  have a := fun j => (hF _).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨T, hT⟩ := exists_finset_eventually_holds k a (generators_saturate_and_stay_prime k o.saturation6 m₁ a fun f p => mem_gen_of_mem_span ((hF f).2 p)).2.1
  obtain ⟨S₀, h₀⟩ := LocalEquivalenceHeightBounds.exists_finite_exceptional_primes T
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ g : GL (Fin N) K, (v ∉ S₀ → g = 1) ∧ (v ∉ S → P (N - (n + 1)) D (v.valuation K).valuationSubring (move g I)) := fun v => by
    by_cases m : v ∈ S₀ ∧ v ∉ S
    · obtain ⟨g, h⟩ := red v m.2
      have : IsDiscreteValuationRing (v.valuation K).valuationSubring := inferInstance
      obtain ⟨q, G, e⟩ := weightedColumnBlocks ((move g I).comap (map (v.valuation K).valuationSubring.subtype)) D
      exact ⟨g, fun h => (h m.1).elim, fun _ => ⟨q, G, fun j => (e _).1 (Submodule.subset_span ⟨j, rfl⟩),
        (hSection9 N n d 0 0 K _ _ le_rfl ((k.hEquationTransfer N n 0 0 K I g).2 d m₀) h q G this e).1⟩⟩
    · exact ⟨1, fun _ => rfl, fun h => by rw [(k.move N K I 1).1]; exact hT _ (h₀ v fun s => m ⟨s, h⟩)⟩
  choose g one_le_I_one three_le_two_pow_I_one using ch
  obtain ⟨γ, t, t0, hGammaSpec, ht⟩ := g1 K hr S₀ g one_le_I_one
  obtain ⟨t', G, htPos, tl', hG⟩ := g2 K hr (move γ I)
  have : Nonempty (Fin c₂) := ⟨⟨0, Nat.pos_of_ne_zero fun z => by
    rw [z, Nat.cast_zero, zero_mul] at tl'; exact tl'.not_gt (Nat.cast_pos.2 htPos)⟩⟩
  obtain ⟨p, sp⟩ : ∃ p : Fin (c₁ * c₂ + (c₁ + c₂)) → Fin c₂, Function.Surjective p := ⟨_, Function.invFun_surjective (Fin.castLE_injective (by omega))⟩
  have gp : ∀ {A : Type} [CommRing A] (G : Fin c₂ → Poly2 N A), gen (G ∘ p) = gen G := fun G => congrArg Ideal.span (sp.range_comp G)
  have hMemTop := ValuationSubring.mem_top (K := K)
  obtain ⟨G₀, rfl, e₀⟩ := hG ⊤ (LocalEquivalenceHeightBounds.valuation_eq_one_of_mem_of_inv_mem _ (Nat.cast_ne_zero.2 htPos.ne') (hMemTop _) (hMemTop _))
  obtain ⟨e, -, f, pr⟩ := generators_saturate_and_stay_prime k o.saturation6 ((k.hEquationTransfer N n 0 0 K I γ).2 D m₁) (G := quarterMin (⊤ : ValuationSubring K).subtype G₀ ∘ p)
    (fun j => ((e₀ _).1 (Submodule.subset_span ⟨p j, rfl⟩)).imp id fun h => h.map _) fun f h => by
      obtain ⟨f, rfl⟩ := map_surjective (⊤ : ValuationSubring K).subtype (fun x => ⟨⟨x, hMemTop x⟩, rfl⟩) f
      rw [gp, ((k.gen N _ _ G₀).2.2.2 K _).1]
      exact Ideal.mem_map_of_mem _ (mem_gen_of_mem_span ((e₀ f).2 ⟨h.1, h.2.of_map (ValuationSubring.subtype_injective _)⟩))
  obtain ⟨R, _, _, x, hxSpec, hxBound, ge⟩ := pt N n D K _ _ f (pr _)
  refine ⟨γ, t * t', _, Nat.mul_pos t0 htPos, ?_, e, ⟨f, R, _, _, x, hxSpec, hxBound, ge, gt R _ (isFunctionField_mulVec_of_move k e hxSpec)⟩, fun O u => ?_⟩
  · rw [Nat.cast_mul]
    refine (mul_le_mul hGammaSpec tl' (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add, ← Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 le_self_add) (pow_le_pow_right₀ D1 le_add_self) (by positivity) (Nat.cast_nonneg _)
  obtain ⟨u, huSpec⟩ := LocalEquivalenceHeightBounds.valuation_nat_factors_eq_one _ u
  obtain ⟨p1, p2⟩ := LocalEquivalenceHeightBounds.valuation_nat_factors_eq_one _ u
  obtain ⟨G₁, b, e₁⟩ := hG O p2
  refine ⟨G₁ ∘ p, congrArg (· ∘ p) b, P.symplecticIndex_of_span_subset k (D := D) (I := move γ I) ?_ fun f h => by rw [gp]; exact mem_gen_of_mem_span ((e₁ f).2 h)⟩
  obtain rfl | ⟨v, rfl⟩ := hPresentation O
  · exact (hT _ fun x _ => hMemTop x).of_move_integral k fun _ _ => ⟨hMemTop _, hMemTop _⟩
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  rw [← mul_inv_cancel_left (g v) γ, ← (k.move N K I (g v)).2.2.1]
  refine (three_le_two_pow_I_one v fun m => hMinPoly S v m huSpec).of_move_integral k fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact LocalEquivalenceHeightBounds.mem_of_unit_valuation_mul_mem _ p1 (mm _ (ht v i j).2)
end ProjectiveVarieties2.B
