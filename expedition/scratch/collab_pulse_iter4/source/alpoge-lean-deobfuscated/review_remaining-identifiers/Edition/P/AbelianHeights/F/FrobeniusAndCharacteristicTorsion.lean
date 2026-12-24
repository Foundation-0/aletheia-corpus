/- Reading edition
Combines Frobenius invariance, valuation reduction, and automorphisms fixing algebraic
elements to exclude an exceptional affine immersion into the characteristic torsion of an
abelian variety.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Semiabelian2

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron2

namespace CharacteristicTorsionFiniteness

open FiniteField

variable {k : Type} [Field k]

theorem specMap_comp_specMap2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (σ : S →ₐ[k] T) (τ : R →ₐ[k] S) :
    specMap2 σ ≫ specMap2 τ = specMap2 (σ.comp τ) := by
  apply Over.OverMorphism.ext
  simp only [specMap2, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.comp_toRingHom]

theorem specMap_id3 {R : Type} [CommRing R] [Algebra k R] : specMap2 (AlgHom.id k R) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  simp only [specMap2, Over.homMk_left, Over.id_left]
  exact Spec.map_id _

theorem eq_of_specMap_left_eq {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    {σ τ : R →ₐ[k] S} (h : (specMap2 σ).left = (specMap2 τ).left) : σ = τ := by
  simp only [specMap2, Over.homMk_left] at h
  have h' := Spec.map_injective h
  exact AlgHom.ext fun x => congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of S => g.hom x) h'

theorem fixing_subgroup_apply_eq_self {s : Set (algClosureRatFunc k)} (σ : fixingGroupOverT s) {x : algClosureRatFunc k}
    (hx : x ∈ insert (rationalVariable k) s ∪ {x | IsAlgebraic k x}) : σ.1 x = x :=
  (mem_fixingSubgroup_iff _).1 σ.2 x hx

theorem algebraic_mem_parameter_closure {x : algClosureRatFunc k} (hx : IsAlgebraic k x) : x ∈ integralClosureOver (rationalVariable k) := by
  show x ∈ integralClosure _ _
  rw [mem_integralClosure_iff]
  exact hx.isIntegral.tower_top

theorem algebraic_nonunit_eq_zero {O : ValuationSubring (algClosureRatFunc k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    {d : algClosureRatFunc k} (hd : IsAlgebraic k d) (hn : d ∈ O.nonunits) : d = 0 := by
  have hinv : d⁻¹ ∈ O :=
    hO _ (mem_algebraicClosure_iff.1 (inv_mem (mem_algebraicClosure_iff.2 hd)))
  rcases (ValuationSubring.mem_nonunits_iff_or _).1 hn with h | h
  · exact h
  · exact (h hinv).elim

theorem automorphism_eq_pow_on_algebraic {O : ValuationSubring (algClosureRatFunc k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    (φ : algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k) (n : ℕ) (hφ : AgreeModMaximal O φ (· ^ n)) {x : algClosureRatFunc k}
    (hx : IsAlgebraic k x) : φ x = x ^ n := by
  have h1 : φ x - x ^ n ∈ O.nonunits := (hφ x (hO x hx)).2.2
  have a1 : φ x ∈ algebraicClosure k (algClosureRatFunc k) :=
    mem_algebraicClosure_iff.2 (hx.algHom (φ : algClosureRatFunc k →ₐ[k] algClosureRatFunc k))
  have a2 : x ∈ algebraicClosure k (algClosureRatFunc k) := mem_algebraicClosure_iff.2 hx
  exact sub_eq_zero.1 (algebraic_nonunit_eq_zero hO (mem_algebraicClosure_iff.1 (sub_mem a1 (pow_mem a2 n))) h1)

variable [Fintype k]

theorem frobenius_alg_hom_pow_apply {Ω : Type} [Field Ω] [Algebra k Ω] (m : ℕ) (x : Ω) :
    (frobeniusAlgHom k Ω ^ m) x = x ^ (Fintype.card k ^ m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, coe_frobeniusAlgHom]
    show (x ^ _) ^ Fintype.card k = _
    rw [← pow_mul, ← pow_succ]

theorem frobenius_commutes_with_point_map {Ω : Type} [Field Ω] [Algebra k Ω] {X : Over (Spec (.of k))} (m : ℕ)
    (ψ : Ω →ₐ[k] Ω) (c : spec k Ω ⟶ X) :
    specFrobeniusPow k Ω m ≫ specMap2 ψ ≫ c = specMap2 ψ ≫ specFrobeniusPow k Ω m ≫ c := by
  have e : (frobeniusAlgHom k Ω ^ m).comp ψ = ψ.comp (frobeniusAlgHom k Ω ^ m) :=
    AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, frobenius_alg_hom_pow_apply, frobenius_alg_hom_pow_apply, map_pow]
  simp only [specFrobeniusPow, ← Category.assoc, specMap_comp_specMap2, e]

theorem fixed_point_of_fixing_algebraics (hCoords5 : Coordinates2) {Ω : Type} [Field Ω] [Algebra k Ω]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] {m : ℕ} (hm : 0 < m)
    (c : spec k Ω ⟶ X) (hc : specFrobeniusPow k Ω m ≫ c = c) (ψ : Ω →ₐ[k] Ω)
    (hψ : ∀ x, IsAlgebraic k x → ψ x = x) : specMap2 ψ ≫ c = c := by
  obtain ⟨s, -, hs⟩ := hCoords5 k Ω X c inferInstance
  have h1 := (hs (frobeniusAlgHom k Ω ^ m) (AlgHom.id k Ω)).1
    (by rw [specMap_id3, Category.id_comp]; exact hc)
  have h2 := (hs ψ (AlgHom.id k Ω)).2 fun x hx => by
    apply hψ
    have hx' : x ^ (Fintype.card k ^ m) = x := by simpa [frobenius_alg_hom_pow_apply] using h1 x hx
    refine ⟨Polynomial.X ^ (Fintype.card k ^ m) - Polynomial.X,
      FiniteField.X_pow_card_sub_X_ne_zero k (Nat.one_lt_pow hm.ne' Fintype.one_lt_card), ?_⟩
    simp [hx']
  rwa [specMap_id3, Category.id_comp] at h2

open MonObj in
theorem no_exceptional_p_torsion_immersion (hCharImage : BoundedCharacterImage) (hFrobPlaces : FrobeniusTwistedPlaces) (hCoords5 : Coordinates2) (lan : Lang2)
    (red : FrobeniusPointReduction) {p : ℕ} [Fact p.Prime] [CharP k p] (B : AbelianVariety2 k) {R : Type}
    [CommRing R] [Algebra k R] (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] algClosureRatFunc k)
    (hj : IsImmersion j.left) (hjPow : j ^ p = 1) (hf : IsCurveChart f) : False := by
  obtain ⟨hfin, hrange, hint⟩ := hf
  obtain ⟨y₀, hy₀⟩ := (AlgHom.mem_range f).1 hrange
  obtain ⟨t, ht⟩ := hfin.out
  set s : Set (algClosureRatFunc k) := f '' (t : Set R) with hsDef2
  have hs : s.Finite := t.finite_toSet.image f
  have hfix : ∀ ψ : algClosureRatFunc k →ₐ[k] algClosureRatFunc k, (∀ x ∈ s, ψ x = x) → ψ.comp f = f :=
    fun ψ hψ => AlgHom.ext_of_adjoin_eq_top ht fun x hx => by
      simp only [AlgHom.comp_apply]
      exact hψ _ ⟨x, hx, rfl⟩
  set P : spec k (algClosureRatFunc k) ⟶ B.toOver := specMap2 f ≫ j with hPDef4
  have hFixP : ∀ ψ : algClosureRatFunc k →ₐ[k] algClosureRatFunc k, (∀ x ∈ s, ψ x = x) → specMap2 ψ ≫ P = P :=
    fun ψ hψ => by rw [hPDef4, ← Category.assoc, specMap_comp_specMap2, hfix ψ hψ]
  have hPp : P ^ p = 1 := by rw [hPDef4, ← MonObj.comp_pow, hjPow, MonObj.comp_one]
  obtain ⟨r, hr⟩ := hCharImage k p s hs
  obtain ⟨m, a, O, φ, hm, ha, hφ⟩ := hFrobPlaces k s (r + 1) hs
  obtain ⟨Q, hQ⟩ := lan k (algClosureRatFunc k) B m P hm
  have hFixC : ∀ c : spec k (algClosureRatFunc k) ⟶ B.toOver, specFrobeniusPow k _ m ≫ c = c →
      ∀ σ : fixingGroupOverT s, specMap2 (σ.1 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) ≫ c = c := fun c hc σ =>
    fixed_point_of_fixing_algebraics hCoords5 hm c hc _ fun x hx => fixing_subgroup_apply_eq_self σ (Or.inr hx)
  have hFixAll : ∀ ψ : algClosureRatFunc k →ₐ[k] algClosureRatFunc k, (∀ x ∈ s, ψ x = x) →
      specFrobeniusPow k _ m ≫ ((specMap2 ψ ≫ Q) / Q) = (specMap2 ψ ≫ Q) / Q := fun ψ hψ => by
    rw [GrpObj.comp_div, frobenius_commutes_with_point_map, hQ, MonObj.comp_mul, hFixP ψ hψ, mul_div_mul_left_eq_div]
  have hQp : specFrobeniusPow k _ m ≫ Q ^ p = Q ^ p := by
    rw [MonObj.comp_pow, hQ, _root_.mul_pow, hPp, _root_.one_mul]
  have hgs : ∀ σ : fixingGroupOverT s, ∀ x ∈ s, (σ.1 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) x = x :=
    fun σ x hx => fixing_subgroup_apply_eq_self σ (Or.inl (Set.mem_insert_of_mem _ hx))
  let χ : fixingGroupOverT s →* (spec k (algClosureRatFunc k) ⟶ B.toOver) :=
    { toFun := fun σ => (specMap2 (σ.1 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) ≫ Q) / Q
      map_one' := by
        have e : ((1 : fixingGroupOverT s).1 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) = AlgHom.id k _ :=
          AlgHom.ext fun _ => rfl
        simp only [e, specMap_id3, Category.id_comp, div_self']
      map_mul' := fun σ τ => by
        have e : ((σ * τ).1 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) =
            (σ.1 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k).comp (τ.1 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) :=
          AlgHom.ext fun _ => rfl
        have hτ := hFixC _ (hFixAll _ (hgs τ)) σ
        rw [e, ← specMap_comp_specMap2, Category.assoc]
        conv_lhs => rw [← div_mul_cancel (specMap2 (τ.1 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) ≫ Q) Q]
        rw [MonObj.comp_mul, hτ, _root_.mul_div_assoc, _root_.mul_comm] }
  have hχ : ∀ σ, χ σ = (specMap2 (σ.1 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) ≫ Q) / Q := fun _ => rfl
  have hChiPow : ∀ σ, χ σ ^ p = 1 := fun σ => by
    rw [hχ, div_pow, ← MonObj.comp_pow, hFixC _ hQp σ, div_self']
  have hChiProp : IsUnramifiedCharacter χ := by
    refine ⟨?_, ?_⟩
    · obtain ⟨s', hs', hQs⟩ := hCoords5 k (algClosureRatFunc k) B.toOver Q inferInstance
      refine ⟨s', hs', fun σ hσ => ?_⟩
      rw [hχ, (hQs _ (AlgHom.id k _)).2 (fun x hx => hσ x hx), specMap_id3, Category.id_comp,
        div_self']
    · intro σ O' hOMem hc
      obtain ⟨N, hN1, hN2⟩ := red k (algClosureRatFunc k) B O' hOMem
      have hmem : χ σ ∈ N := by
        have := hN1 (σ.1 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) (AlgHom.id k _) Q hc
        rwa [specMap_id3, Category.id_comp] at this
      exact (hN2 m (χ σ) hm (hFixAll _ (hgs σ))).1 hmem
  have hRes4 := hr _ χ hChiPow hChiProp
  have hAlgMem : ∀ i, ∀ y, IsAlgebraic k y → y ∈ O i := fun i y hy =>
    (hφ i).2.1 y (algebraic_mem_parameter_closure hy)
  have hφc : ∀ i, ∀ x, IsAlgebraic k x → φ i x = x ^ (Fintype.card k ^ m) := fun i x hx =>
    automorphism_eq_pow_on_algebraic (hAlgMem i) (φ i) _ (hφ i).2.2.2.2 hx
  have hRatio12 : ∀ i, (φ 0)⁻¹ * φ i ∈ fixingGroupOverT s := fun i => by
    rw [fixingGroupOverT, mem_fixingSubgroup_iff]
    intro y hy
    rw [AlgEquiv.smul_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    rcases hy with hy | hy
    · rw [(hφ i).2.2.2.1 y hy, (hφ 0).2.2.2.1 y hy]
    · rw [hφc i y hy, hφc 0 y hy]
  have hg : ∀ i, ∃ g : R →ₐ[k] algClosureRatFunc k,
      specMap2 g ≫ j = (specMap2 (φ i : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) ≫ Q) / Q ∧
        ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ (O i).nonunits := fun i => by
    obtain ⟨N, hN1, hN2⟩ := red k (algClosureRatFunc k) B (O i) fun c => hAlgMem i _ (isAlgebraic_algebraMap c)
    have hPhiFix2 : ∀ x ∈ s, (φ i : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) x = x := fun x hx =>
      (hφ i).2.2.2.1 x (Set.mem_insert_of_mem _ hx)
    have e : ⇑(frobeniusAlgHom k (algClosureRatFunc k) ^ m) = (· ^ (Fintype.card k ^ m)) :=
      funext (frobenius_alg_hom_pow_apply m)
    have hcong : AgreeModMaximal (O i) (φ i : algClosureRatFunc k →ₐ[k] algClosureRatFunc k)
        ((frobeniusAlgHom k (algClosureRatFunc k) ^ m : algClosureRatFunc k →ₐ[k] algClosureRatFunc k)) := by
      rw [AlgEquiv.coe_toAlgHom, e]
      exact (hφ i).2.2.2.2
    have h1 := hN1 _ _ Q hcong
    change (specMap2 _ ≫ Q) / (specFrobeniusPow k _ m ≫ Q) ∈ N at h1
    rw [hQ] at h1
    have h2 : (specMap2 f ≫ j) / ((specMap2 (φ i : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) ≫ Q) / Q) ∈ N := by
      have e2 : ∀ x : spec k (algClosureRatFunc k) ⟶ B.toOver, P / (x / Q) = (x / (P * Q))⁻¹ := fun x => by
        rw [_root_.inv_div, _root_.div_div_eq_mul_div]
      rw [← hPDef4, e2]
      exact inv_mem h1
    exact (hN2 m _ hm (hFixAll _ hPhiFix2)).2 R j f hj (fun y => (hφ i).2.1 _ (hint y)) h2
  choose g hgCompEq hgSpec18 using hg
  have hga : ∀ i, g i y₀ = a i := fun i => by
    have h1 := (hgSpec18 i y₀).2
    rw [hy₀] at h1
    have h3 : g i y₀ - a i ∈ (O i).nonunits := by
      have := sub_mem (hφ i).2.2.1 h1
      rwa [sub_sub_sub_cancel_left] at this
    have halg : IsAlgebraic k (g i y₀ - a i) := mem_algebraicClosure_iff.1
      (sub_mem (mem_algebraicClosure_iff.2 (hgSpec18 i y₀).1) (mem_algebraicClosure_iff.2 (hφ i).1))
    exact sub_eq_zero.1 (algebraic_nonunit_eq_zero (hAlgMem i) halg h3)
  let τ : Fin (r + 1) → fixingGroupOverT s := fun i => ⟨_, hRatio12 i⟩
  have hnot : ¬ Function.Injective (χ ∘ τ) := fun hinj => by
    have h1 := hinj.encard_range
    have h2 : (Set.range (χ ∘ τ)).encard ≤ (Set.range χ).encard :=
      Set.encard_le_encard (Set.range_comp_subset_range τ χ)
    rw [h1, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h2
    have h3 := h2.trans hRes4
    norm_cast at h3
    omega
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i, i', hii, hDistinct⟩ := hnot
  have hc : ∀ l, specMap2 (φ l : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) ≫ Q =
      specMap2 (φ 0 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) ≫ (χ (τ l) * Q) := fun l => by
    have e : (φ l : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) =
        (φ 0 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k).comp ((τ l).1 : algClosureRatFunc k →ₐ[k] algClosureRatFunc k) :=
      AlgHom.ext fun x => by simp [τ, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    rw [hχ, _root_.div_mul_cancel, e, ← specMap_comp_specMap2, Category.assoc]
  have hcc : specMap2 (g i) ≫ j = specMap2 (g i') ≫ j := by
    rw [hgCompEq, hgCompEq, hc i, hc i']
    simp only [Function.comp_apply] at hii
    rw [hii]
  have := hj
  have hl := congrArg (fun h => h.left) hcc
  simp only [Over.comp_left] at hl
  have hgg := eq_of_specMap_left_eq ((cancel_mono j.left).1 hl)
  exact hDistinct (ha (by rw [← hga i, ← hga i', hgg]))

end CharacteristicTorsionFiniteness

theorem abelian_p_torsion_finite : CharTorsionReduction := by
  intro hCharImage hFrobPlaces exists_split hCoords5 lan red k _ _ p _ _ B
  rcases exists_split k (.mk B.toOver) p ⟨inferInstance, inferInstance⟩ with
    h | ⟨R, _, _, j, f, hj, hjPow, hf⟩
  · exact h
  · exact (CharacteristicTorsionFiniteness.no_exceptional_p_torsion_immersion hCharImage hFrobPlaces hCoords5 lan red B j f hj hjPow hf).elim

end ArithmeticCore.AbelianHeights2.Semiabelian2
