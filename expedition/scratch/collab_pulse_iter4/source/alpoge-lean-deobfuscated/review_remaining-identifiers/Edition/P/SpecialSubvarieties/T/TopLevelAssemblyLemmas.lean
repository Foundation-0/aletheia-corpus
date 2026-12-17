/- Reading edition
Collects properties of the integer symplectic action and proves that a finite-index
stabilizer forces finitely many translates of a stable set, feeding the top-level uniform
assembly.
-/

import P.SpecialSubvarieties.D.DatumActionBasics

set_option autoImplicit false
namespace Siegel4.Top
open Matrix Siegel4.Uniformity2 Set
open Siegel2 hiding Closed2 Subvariety2 chains2 dim sectionMassDefect Optimal2 OptFinite2 AtypFinite2 forms2 IsSpecialSet IsForm2 IsHolomorphicAtIdentity
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → CoordinateFamily g → CoordinateFamily g} {j : G → CoordinateFamily g → ℂ} {w : ℕ}

open Siegel4.uniformThetaSelfBound

theorem castMatrix_mul2 (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B := by
  simpa [intToRat] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem action_one (hL2 : GramDeterminantBounds) (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  rw [(hL2 g).1, show intToRat ((1 : SubFamily g) : MatrixFamily g ℤ) = 1 by simp [intToRat]]
  exact ((hL2 g).2.2.1 τ).1

theorem arithmeticAction_mem_of_terms (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 γ.1 τ ∈ siegelProof g := by
  obtain ⟨hq, hDeg16, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (hDeg16 γ).1).2 τ hτ).1

theorem action_mul (hL2 : GramDeterminantBounds) (δ γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (δ * γ).1 τ = act2 δ.1 (act2 γ.1 τ) := by
  obtain ⟨hq, hDeg16, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, castMatrix_mul2]
  exact ((hα _ (hDeg16 γ).1).2 τ hτ).2.2 _ (hDeg16 δ).1

theorem action_neg (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (-γ.1) τ = act2 γ.1 τ := by
  obtain ⟨hq, hDeg16, h1, hα⟩ := hL2 g
  have hm : (-1 : MatrixFamily g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : intToRat (-γ.1) = -1 * intToRat γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (hDeg16 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem den_neg (γ : MatrixFamily g ℤ) (τ : CoordinateFamily g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

theorem action_inv_action (routing_lower_bound : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 (γ⁻¹).1 (act2 γ.1 τ) = τ := by
  rw [← action_mul routing_lower_bound _ _ h, inv_mul_cancel, action_one routing_lower_bound]

structure IsTrivialOn : Prop where
  l1 : coefficientNorm2
  routing_lower_bound : GramDeterminantBounds
  locUnif : LocalUniformization
  hBlock5 : BlockLieProducts
  map_arithmeticAction2 : LieDomainTransportByIsomorphism
  a2 : SecondAuxIndex
  hTransfer47 : LocalFinitenessAndTranslateLifting
  alg : LieDomainAlgebraicityAndIrreducibility
  t0 : LevelThreeSpecialSetDescription
  n1 : F.hNPos4
  hQuadPrinciple : F.ApproximateQuadraticFormPrinciple
  q : F.QuotientByGroupTransfer
  zp : ∀ g, EventuallyOnPositiveMultiples fun M => ∃ 𝒯, GradingRep g M 𝒯 ∧ F.NoetherianClosedSystem (siegelProof g) (thetaForms M) ∧
    F.hasSpecialClosure (siegelProof g) (thetaForms M) (Siegel2.IsSpecialSet (diagonal_equalizer_stable g M)) ∧ Siegel2.OptFinite2 (thetaForms M) (diagonal_equalizer_stable g M)

theorem frobeniusData_localProductExpansion (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (del : LevelCongruenceNormalizes) (d : ActionCompatibilityData 𝔥 a j w) :
    EventuallyOnPositiveMultiples fun M => ∀ 𝒯, GradingRep g M 𝒯 → ∃ G₀, HasLocalProductExpansion 𝔥 a j w G₀ M 𝒯 := by
  obtain ⟨τ₀, h₀⟩ := d.ne
  obtain ⟨M₀, m0, hd⟩ := del g 𝔥 τ₀ (scaleFilter l1 d h₀)
  obtain ⟨G₀, N, n1, hQuadPrinciple, hGZeroSpec, hArithSpec, hArithAux⟩ := d.arith
  refine ⟨M₀ * N, Nat.mul_pos m0 hGZeroSpec, fun M _ hM 𝒯 l => ⟨G₀, d, l, n1, hQuadPrinciple, hArithSpec, fun δ hδ τ h h' => ?_⟩⟩
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := l
  obtain ⟨t, t1, t2⟩ : ∃ t : SubFamily g, CongruentMod (2 * M) t.1 1 ∧ ∀ σ ∈ siegelProof g, act2 t.1 σ = act2 δ.1 σ ∧
      (den t.1 σ).det ^ 2 = (den δ.1 σ).det ^ 2 := by
    rcases hB.hLiftCongr δ hδ with u | u
    · exact ⟨δ, u, fun _ _ => ⟨rfl, rfl⟩⟩
    refine ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun p q => ?_, fun σ v => ⟨action_neg routing_lower_bound δ v, ?_⟩⟩
    · have e : (-δ.1 - 1) p q = -((δ.1 - -1) p q) := by
        simp only [Matrix.sub_apply, Matrix.neg_apply]
        ring
      exact e.symm ▸ dvd_neg.2 (u p q)
    · show (den (-δ.1) σ).det ^ 2 = _
      rw [den_neg, det_neg, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have hDivisorSpec : ∀ n : ℕ, n ∣ M₀ * N → CongruentMod n t.1 1 := fun n u p q =>
    (Int.natCast_dvd_natCast.2 ((u.trans hM).mul_left 2)).trans (t1 p q)
  obtain ⟨γ, u, v⟩ := hArithAux t (hDivisorSpec N (dvd_mul_left _ _)) (hd t (hDivisorSpec M₀ (dvd_mul_right _ _)) τ h ((t2 τ h.1).1.symm ▸ h'))
  exact ⟨γ, u, fun σ x => ⟨(v σ x).1.trans (t2 σ x.1).1, by
    rw [(v σ x).2, ← pow_mul, mul_comm w, pow_mul, (t2 σ x.1).2, ← pow_mul]⟩⟩

theorem finite_translates_of_finiteIndex_stable (d : ActionCompatibilityData 𝔥 a j w) {Λ : Subgroup G} (bounds_pull : Λ.FiniteIndex) {W : Set (CoordinateFamily g)} (h : W ⊆ domain2 𝔥)
    (hW : ∀ s ∈ Λ, ∀ τ ∈ W, a s τ ∈ W) (Γ : Subgroup G) : {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite := by
  refine (finite_range fun q : G ⧸ Λ => a q.out '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  refine ⟨(γ : G ⧸ Λ), ?_⟩
  simp only [hs]
  exact Subset.antisymm (fun _ ⟨τ, u, e⟩ => ⟨_, hW s s.2 τ u, (act_mul4 d γ s (h u)).symm.trans e⟩) fun _ ⟨τ, u, e⟩ =>
    ⟨_, hW _ (Λ.inv_mem s.2) τ u, (act_mul4 d _ _ (h u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩

theorem saturate_top_saturate (d : ActionCompatibilityData 𝔥 a j w) (Γ : Subgroup G) {W : Set (CoordinateFamily g)} (h : W ⊆ domain2 𝔥) :
    hom_isSaturated a ⊤ (hom_isSaturated a Γ W) = hom_isSaturated a ⊤ W :=
  Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, τ, u, e⟩, e'⟩ => ⟨γ * δ, trivial, τ, u, by rw [act_mul4 d _ _ (h u), ← e, e']⟩)
    fun _ ⟨γ, _, τ, u, e⟩ => ⟨γ, trivial, τ, ⟨1, Γ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩

theorem domain_mono2 {𝔨 imageSubalg : Lie g} (h : 𝔨 ≤ imageSubalg) : domain2 𝔨 ⊆ domain2 imageSubalg := fun _ ⟨u, Y, v, x⟩ =>
  ⟨u, Y, Submodule.span_mono (image_mono h) v, x⟩

theorem eq_top_of_base_and_generator_mem (o : IsTrivialOn) : uniformFromCore := by
  intro del hDelAux hNormFromZero cl dom res g 𝔥 G _ a j w d τ hτ Y hY
  have routing_lower_bound := o.routing_lower_bound
  obtain ⟨M, m0, hM⟩ := (o.zp g).conj2 (frobeniusData_localProductExpansion o.l1 routing_lower_bound del d)
  obtain ⟨⟨𝒯, l, hN, hS, hO⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨-, left_combined_of_linear_input, -, -, mv, inv, -⟩ := o.a2 g M 𝒯 l
  obtain ⟨hLieSpec, hDomainSpec, -⟩ := (o.hBlock5 g τ).2.1 𝔥 (scaleFilter o.l1 d hτ)
  obtain ⟨Λ, bounds_pull, hΛ, -⟩ := hDelAux g 𝔥 G a j w G₀ M 𝒯 st
  replace cl := cl g 𝔥 G a j w G₀ M 𝒯 st
  have alg := (o.alg g M 𝒯 l).1
  have hSubsetOrbit : ∀ E : Set (CoordinateFamily g), E ⊆ orbitSet (diagonal_equalizer_stable g M) E := fun E x u => ⟨1, one_mem _, x, u, (action_one routing_lower_bound x).symm⟩
  have om : ∀ E ⊆ domain2 𝔥, orbitSet (diagonal_equalizer_stable g M) E ⊆ orbitSet (diagonal_equalizer_stable g M) (domain2 𝔥) := fun E h _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, h v, e⟩
  have hDomainOrbitSubset : orbitSet (diagonal_equalizer_stable g M) (domain2 𝔥) ⊆ siegelProof g := fun _ ⟨s, _, x, v, e⟩ => e ▸ arithmeticAction_mem_of_terms routing_lower_bound s v.1
  obtain ⟨r1, r2, hImageEq, hRestrictionSpec, hRestrictionAux⟩ := res _ (siegelProof g) (orbitSet (diagonal_equalizer_stable g M) (domain2 𝔥)) (domain2 𝔥) (thetaForms M) _ hN hS
    ⟨𝔥, d.ne, rfl⟩ (hSubsetOrbit _) fun Z Z' z z' u v x hx => by
      obtain ⟨s, s1, y, theta_mem_projective_cone, rfl⟩ := u hx
      exact (inv Z' z').subset ⟨s, s1, y, v ⟨(inv Z z).subset ⟨s⁻¹, inv_mem s1, _, hx, (action_inv_action routing_lower_bound s theta_mem_projective_cone.1).symm⟩, theta_mem_projective_cone⟩, rfl⟩
  have ci : ∀ W, Closed2 (domain2 𝔥) (thetaForms M) W ↔ ∃ Z, Siegel2.Closed2 (thetaForms M) Z ∧ W = Z ∩ domain2 𝔥 := fun W =>
    ⟨fun ⟨T, t, e⟩ => ⟨_, ⟨T, t, rfl⟩, e.trans (Set.ext fun x => ⟨fun u => ⟨⟨u.1.1, u.2⟩, u.1⟩, fun u => ⟨u.2, u.1.2⟩⟩)⟩,
      fun ⟨Z, ⟨T, t, e⟩, e'⟩ => ⟨T, t, e'.trans (Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩,
        fun u => ⟨e.superset ⟨u.1.1, u.2⟩, u.1⟩⟩)⟩⟩
  have hActionImageInterDomain : ∀ γ δ, DegreeCompatible 𝔥 a j w γ δ → ∀ Z ⊆ siegelProof g, a γ '' (Z ∩ domain2 𝔥) = act2 δ.1 '' Z ∩ domain2 𝔥 := fun γ δ r Z z =>
    Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨⟨x, u.1, (r x u.2).1.symm.trans e⟩, e ▸ a_mem_Icc d γ u.2⟩) fun y ⟨⟨x, u, e⟩, v⟩ => by
      have m := a_mem_Icc d γ⁻¹ v
      have e' : a γ⁻¹ y = x := by
        rw [← action_inv_action routing_lower_bound δ m.1, ← (r _ m).1, act_act_inv2 d γ v, ← e, action_inv_action routing_lower_bound δ (z u)]
      exact ⟨_, ⟨e'.symm ▸ u, m⟩, act_act_inv2 d γ v⟩
  have key : ∀ E ⊆ domain2 𝔥, hom_isSaturated a G₀ (orbitSet (diagonal_equalizer_stable g M) E ∩ domain2 𝔥) = hom_isSaturated a G₀ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, u, _, ⟨⟨s, s1, x, v, e⟩, m⟩, e'⟩ => by
      obtain ⟨γ', theta_mem_projective_cone, y2⟩ := st.sep s s1 x (h v) (e ▸ m)
      exact ⟨γ * γ', mul_mem u theta_mem_projective_cone, x, v, by rw [act_mul4 d _ _ (h v), (y2 x (h v)).1, ← e, e']⟩)
      fun _ ⟨γ, u, x, v, e⟩ => ⟨γ, u, x, ⟨hSubsetOrbit E v, h v⟩, e⟩
  have ac := fun (Γ : Subgroup G) x hx => And.intro (d.mul x hx).1 fun γ (_ : γ ∈ Γ) =>
    And.intro (a_mem_Icc d γ hx) fun δ (_ : δ ∈ Γ) => act_mul4 d δ γ hx
  obtain ⟨p1, p2, hQuotientSpec, hQuotientAux, hQuotientConclusion⟩ := o.q _ G a G₀ (domain2 𝔥) (thetaForms M) (forms2 𝔥 a j w G₀) _ (IsSpecialSet 𝔥 a G₀) r1 (ac _)
    (fun W h => by
      obtain ⟨Z, z, rfl⟩ := (ci W).1 h
      refine ⟨finite_translates_of_finiteIndex_stable d bounds_pull inter_subset_right (fun s u x v => ⟨?_, a_mem_Icc d s v.2⟩) _, fun γ u => ?_⟩
      · obtain ⟨δ, theta_mem_projective_cone, y2⟩ := hΛ s u
        exact (inv Z z).subset ⟨δ, theta_mem_projective_cone, x, v.1, y2 x v.2⟩
      · obtain ⟨δ, r⟩ := st.rep γ u
        exact (ci _).2 ⟨_, mv δ Z z, hActionImageInterDomain γ δ r Z (closed_iff_separating.1 z).1⟩)
    (cl G₀ le_rfl) (by
      rintro _ ⟨T, t1, t2, rfl⟩ γ u
      obtain ⟨δ, r⟩ := st.rep γ u
      refine ⟨_, (o.t0 g M 𝒯 l).2.1 T t1 δ, ?_, hActionImageInterDomain γ δ r T (t2.trans hDomainOrbitSubset)⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, s1, y, theta_mem_projective_cone, rfl⟩ := t2 hx
      exact ⟨_, left_combined_of_linear_input.conj_mem s s1 δ, _, a_mem_Icc d γ theta_mem_projective_cone, by
        rw [(r y theta_mem_projective_cone).1, ← action_mul routing_lower_bound _ _ theta_mem_projective_cone.1, ← action_mul routing_lower_bound _ _ theta_mem_projective_cone.1, inv_mul_cancel_right]⟩)
    (fun S' => ⟨fun ⟨𝔨, k1_2, k2, e⟩ => ⟨_, ⟨orbitSet (diagonal_equalizer_stable g M) (domain2 𝔨), ⟨𝔨, k2, rfl⟩, om _ (domain_mono2 k1_2), rfl⟩,
      e.trans (key _ (domain_mono2 k1_2)).symm⟩, by
      rintro ⟨_, ⟨T, t1, t2, rfl⟩, rfl⟩
      obtain ⟨𝔨, x, k1_2, rfl⟩ := ((o.t0 g M 𝒯 l).1 T).1 t1
      obtain ⟨s, s1, s2⟩ := ((o.hTransfer47 g 𝔥 τ hLieSpec).2 (diagonal_equalizer_stable g M)).2 𝔨 x ((o.hBlock5 g x).2.1 𝔨 k1_2).1 (hDomainSpec ▸ (hSubsetOrbit _).trans t2)
      obtain ⟨c1, -, c2⟩ := o.map_arithmeticAction2 g _ ((routing_lower_bound g).2.1 s⁻¹).1
      obtain ⟨imageSubalg, c⟩ := c1 𝔨
      obtain ⟨-, -, b1, b2, -⟩ := (c2 𝔨 imageSubalg c).2.2 x k1_2.1
      obtain ⟨-, hKPrimeSpec, -, hKPrimeDomainIff, -⟩ := (o.hBlock5 g _).2.1 imageSubalg (b1 k1_2)
      rw [← hKPrimeSpec, ← funext ((routing_lower_bound g).1 (s⁻¹).1)] at b2
      rw [← hDomainSpec] at s2
      have hKPrimeDomainSubset : domain2 imageSubalg ⊆ domain2 𝔥 := fun y u => by
        obtain ⟨z, hOneLeZ2, rfl⟩ := b2.superset u
        obtain ⟨z', hZPrimeMem, rfl⟩ := s2 hOneLeZ2
        rwa [action_inv_action routing_lower_bound s hZPrimeMem.1]
      have hInfDomainEq : domain2 (imageSubalg ⊓ 𝔥) = domain2 imageSubalg := (domain_mono2 inf_le_left).antisymm fun y u => by
        obtain ⟨m1, hMinimal⟩ := (o.locUnif g).2.2.2.2 y u.1
        exact domain_mono2 (le_inf (hMinimal _ ((hKPrimeDomainIff y).1 u).2.2) (hMinimal _ (scaleFilter o.l1 d (hKPrimeDomainSubset u)).2.2))
          ((((o.hBlock5 g y).2.1 _ m1).2.2.2.1 y).2 m1)
      have hOrbitEq : orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔨 x) = orbitSet (diagonal_equalizer_stable g M) (domain2 imageSubalg) := Subset.antisymm
        (fun _ ⟨t, t1, y, theta_mem_projective_cone, e⟩ => ⟨t * s, mul_mem t1 s1, _, b2.subset ⟨y, theta_mem_projective_cone, rfl⟩, by
          rw [← action_mul routing_lower_bound _ _ theta_mem_projective_cone.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, theta_mem_projective_cone, e⟩ => by
          obtain ⟨z, hOneLeZ2, rfl⟩ := b2.superset theta_mem_projective_cone
          exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, hOneLeZ2, e.trans (action_mul routing_lower_bound _ _ hOneLeZ2.1).symm⟩
      exact ⟨imageSubalg ⊓ 𝔥, inf_le_right, hInfDomainEq.symm ▸ ⟨_, (hKPrimeDomainIff _).2 (b1 k1_2)⟩, by rw [hInfDomainEq, hOrbitEq]; exact key _ hKPrimeDomainSubset⟩⟩) hRestrictionSpec
  obtain ⟨hTopQuotient, hTopAction, hTopQuotientSpec, hTopQuotientAux, hTopQuotientConclusion⟩ := o.q _ G a ⊤ (domain2 𝔥) (forms2 𝔥 a j w G₀) (forms2 𝔥 a j w ⊤) _ (IsSpecialSet 𝔥 a ⊤) p1 (ac _)
    (fun W h => by
      obtain ⟨h1, h2⟩ := closed_iff_separating.1 h
      refine ⟨finite_translates_of_finiteIndex_stable d st.fin h1 ((saturate_eq_self_iff d h1).1 ((cl G₀ le_rfl W).1 h).2) _, fun γ _ => closed_iff_separating.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ a_mem_Icc d γ (h1 u), fun x u n => ?_⟩⟩
      obtain ⟨f, f1, f2, hFSpec⟩ := h2 _ (a_mem_Icc d γ⁻¹ u) fun v => n ⟨_, v, act_act_inv2 d γ u⟩
      obtain ⟨f', v1, v2⟩ := (hNormFromZero g 𝔥 G a j w d G₀ f f1).1 st.left_combined_of_linear_input γ⁻¹
      refine ⟨f', v1, mt (v2 x u).1 f2, ?_⟩
      rintro _ ⟨y, theta_mem_projective_cone, rfl⟩
      rw [v2 _ (a_mem_Icc d γ (h1 theta_mem_projective_cone)), act_inv_act2 d γ (h1 theta_mem_projective_cone)]
      exact hFSpec y theta_mem_projective_cone)
    (fun W => (cl ⊤ le_top W).trans (and_congr_left fun e => ⟨fun h => (cl G₀ le_rfl W).2 ⟨h,
      (saturate_eq_self_iff d (closed_iff_separating.1 h).1).2 fun γ _ => (saturate_eq_self_iff d (closed_iff_separating.1 h).1).1 e γ trivial⟩,
        fun h => ((cl G₀ le_rfl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, k1_2, k2, rfl⟩ γ -
      obtain ⟨imageSubalg, b1, b2⟩ := dom g 𝔥 G a j w d γ 𝔨 k1_2
      refine ⟨imageSubalg, b1, b2 ▸ k2.image _, ?_⟩
      rw [← b2]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
        exact ⟨_, st.left_combined_of_linear_input.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by
          rw [← act_mul4 d _ _ (domain_mono2 k1_2 u), ← act_mul4 d _ _ (domain_mono2 k1_2 u), inv_mul_cancel_right]⟩
      · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, st.left_combined_of_linear_input.conj_mem' s s1 γ, x, u, rfl⟩, by
          rw [← act_mul4 d _ _ (domain_mono2 k1_2 u), ← act_mul4 d _ _ (domain_mono2 k1_2 u), ← mul_assoc, mul_inv_cancel_left]⟩)
    (fun S' => ⟨fun ⟨𝔨, k1_2, k2, e⟩ => ⟨_, ⟨𝔨, k1_2, k2, rfl⟩, e.trans (saturate_top_saturate d G₀ (domain_mono2 k1_2)).symm⟩, by
      rintro ⟨_, ⟨𝔨, k1_2, k2, rfl⟩, rfl⟩
      exact ⟨𝔨, k1_2, k2, saturate_top_saturate d G₀ (domain_mono2 k1_2)⟩⟩) hQuotientAux
  have hu : ∀ W, hull2 (fun p q => ∃ γ, q = a γ p) W = hom_isSaturated a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  have op := hTopQuotientConclusion (hQuotientConclusion (hRestrictionAux hO))
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((cl ⊤ le_top W).1 h).2, hTopQuotientAux.1, ?_, hTopQuotientAux.2⟩, op, o.hQuadPrinciple _ _ _ _ hTopQuotient hTopQuotientAux op⟩
  · obtain ⟨b1, b2, -⟩ := (o.hBlock5 g x).2.2.2 hx.1
    have b := (alg ⊥ x b1).1
    have s := singleton_subset_iff.2 hx
    rw [b2] at b
    rw [hu, ← saturate_top_saturate d G₀ s, ← key _ s]
    exact hTopAction _ (p2 _ (r2 _ b (om _ s)))
  · obtain ⟨b1, b2⟩ := alg 𝔥 τ hLieSpec
    rw [← hDomainSpec] at b1 b2
    have b := ((o.n1 _ _ _ hN).2.2.2.2 _ b1).1
    obtain rfl := (((o.l1 g).1 τ hτ.1).2.2.2.2 Y).1 hY
    rw [show F.dim (siegelProof g) (thetaForms M) _ = _ from b2] at b
    rw [show chains2 _ _ _ = _ from (hTopQuotientSpec.trans hQuotientSpec).trans hImageEq]
    exact b

end Siegel4.Top
