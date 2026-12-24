/- Reading edition
Constructs nonzero bounded homogeneous integer polynomials vanishing on tensor coordinates
of product subvarieties, using dimension and degree hypotheses together with
Ackermann-type bounds.
-/

import P.SpecialSubvarieties.P.ProductsOfDefinableSubvarieties
import P.SpecialSubvarieties.A.AuxiliaryPolynomialConstruction
import P.MixedShimura.D.DimensionCoordinatesOfSubvarieties
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.BoxCombinatorics
open Siegel2 MixedShimura2.periodMatrix3 MvPolynomial ZilberPink3
open GrowthBounds (E IsTrivialOn Le le_E_succ_of_Le le_E_one_of_Le le_E CoordDual)
open MixedShimura2.ProjectiveTransfer (closed_subset_ambient)
open Siegel2.F (coordForm)
attribute [local irreducible] GrowthBounds.E PureShimuraBounds2.A
variable {P κ : Type} [Fintype κ] {j : ℕ} {Y V : Set P} {𝒯 : Finset (Finset κ)} {θ : P → κ → ℂ}

theorem hParams (G : MixedShimura2.GeometricAndArithmeticHypotheses) (fx : IsTrivialOn) (hRelation3 : BoundedRelationPrimeExtension) (p1 : FrobeniusProjectiveFiltration.hMulBound6) (normExponent : F.ImportedModel Y θ 𝒯) (hV : F.Subvariety2 Y (coordForm θ) V) {R v e w : ℕ}
    (ev : F.dim Y (coordForm θ) V = v) (hd : CoordinateRelationDegreeBound θ v e V) (hRBound19 : GrowthBounds.ScaleAtLeast65536 R) (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (finiteness_branch_of_auxiliary_results : 1 + (v + 1) * e ≤ R) (slotLabels : 1 + j ≤ R)
    (cc : Fin (w + 2) → Fin j → κ) : ∃ H : MvPolynomial (Fin (w + 2)) ℤ, H ≠ 0 ∧ BoundedWittIndex (E 2 R) H ∧ (∃ k, H.IsHomogeneous k) ∧
      ∀ p ∈ piPower j V, aeval (scale2 θ p ∘ cc) H = 0 := by
  subst ev
  obtain ⟨-, c₀, I, hI, hIBound⟩ := exists_chart_with_degree_bounds G normExponent hV hd
  obtain ⟨blockFamily2, hFamilyPrime2⟩ := exists_importedModel_piPower normExponent j
  choose f f1 f2 hCombined3 using hIBound
  choose y hy using f2
  have nd : ∀ c, ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (e + 1) ∧ (∃ T ∈ V, eval (θ T) Q ≠ 0) ∧ ∀ T, eval (θ T) Q ≠ 0 →
      θ T c₀ ≠ 0 ∧ f c (fun o => o.elim (y c none) fun l => F.embed2 θ c₀ T (I l)) ≠ 0 := fun c => by
    have e1 : ∀ {σ : Type} (g : _ → σ), ProductDatumExists e fun x : σ → ℂ => f c fun o => o.elim (y c none) fun l => x (g l) := fun g => by
      obtain ⟨R, a, b⟩ := (f1 c).sub2 (fun o => o.elim (.inl (y c none)) fun l => .inr (g l))
      exact ⟨R, a, fun x => (congrArg (f c) (funext fun o => by cases o <;> rfl)).trans (b x)⟩
    obtain ⟨Q, cartanForm_map_one, complement_mul_add⟩ := (e1 I).hom c₀
    obtain ⟨T, t1, t2, hTProp⟩ := hI _ _ (e1 id) ⟨fun l => y c (some l), fun z => hy c
      ((congrArg (f c) (funext fun o => by cases o <;> rfl)).trans z)⟩
    exact ⟨Q, cartanForm_map_one, ⟨T, t1, fun z => hTProp ((complement_mul_add _).1 z t2)⟩, fun T z => Classical.not_imp.1 fun u => z ((complement_mul_add _).2 u)⟩
  choose Q cartanForm_map_one complement_mul_add theta_structure_properties using nd
  obtain ⟨s, -, hs⟩ := finite_bounded_int_polys (Fin (w + 2)) (E 2 R)
  obtain ⟨p, m, g⟩ := gen hFamilyPrime2 fx (pi_subvariety normExponent fun _ => hV)
    (𝒮 := (Set.range fun x : Fin j × κ => Set.univ.pi fun l => {z ∈ Y | l = x.1 → eval (θ z) (Q x.2) = 0}) ∪
      (fun H => {p ∈ piPower j Y | True → eval (scale2 θ p) (rename cc (map (Int.castRingHom ℂ) H)) = 0}) ''
        {H | H ∈ s ∧ ∃ k, H.IsHomogeneous k})
    ((Set.countable_range _).union ((s.countable_toSet.mono fun _ a => a.1).image _)) (by
      rintro _ (⟨x, rfl⟩ | ⟨H, ⟨-, k, h⟩, rfl⟩)
      exacts [pi_closed normExponent fun l => zariski_closure_is_submonoid θ (cartanForm_map_one _) _, zariski_closure_is_submonoid _ (h.map _).rename_isHomogeneous _])
  have hClosed := fun i => closed_subset_ambient hV.1 (m i trivial)
  have nz : ∀ i c, eval (θ (p i)) (Q c) ≠ 0 := fun i c z =>
    let ⟨T, t1, t2⟩ := complement_mul_add c
    t2 ((g _ (Or.inl ⟨(i, c), rfl⟩) (fun l _ => ⟨hClosed l, fun u => u ▸ z⟩) (a := fun _ => T) (fun _ _ => t1) i trivial).2 rfl)
  have n0 := fun i => (theta_structure_properties c₀ _ (nz i c₀)).1
  obtain ⟨H, h0, h1, h2, h3⟩ := exists_ne_zero_homogeneous_poly_aeval_eq_zero hRelation3 G.f.hAdmissibleChoice p1 hRBound19 f1 (fun c => y c none) I hw c1 c2 finiteness_branch_of_auxiliary_results slotLabels (y := fun i => F.embed2 θ c₀ (p i))
    (fun i c => ⟨hCombined3 c _ (m i trivial) (n0 i), (theta_structure_properties c _ (nz i c)).2⟩) cc (∏ i, θ (p i) c₀)
  have ev : ∀ q : Fin j → P, eval (scale2 θ q) (rename cc (map (Int.castRingHom ℂ) H)) = aeval (scale2 θ q ∘ cc) H := fun q =>
    (eval_rename _ _ _).trans (eval_map_int_cast_eq_aeval2 _ _)
  refine ⟨H, h0, h1, h2, fun q hq => (ev q).symm.trans ((g _ (Or.inr ⟨H, ⟨hs H h1, h2⟩, rfl⟩)
    ⟨fun i _ => hClosed i, fun _ => (ev p).trans ((congrArg (aeval · H) (funext fun l => ?_)).trans h3)⟩ hq).2 trivial)⟩
  change ∏ i, θ (p i) (cc l i) = (∏ i, θ (p i) c₀) * ∏ i, θ (p i) (cc l i) / θ (p i) c₀
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (n0 i)).symm

theorem exists_homogeneous_poly_vanishing_on_smaller_defect (fx : IsTrivialOn) (normExponent : F.ImportedModel Y θ 𝒯) {SpecialSet2 uniformAuxiliaryCoordinateData : Set P → Prop} (s1 : F.hasSpecialClosure Y (coordForm θ) SpecialSet2) (s2 : F.hasSpecialClosure Y (coordForm θ) uniformAuxiliaryCoordinateData)
    {s μ ω ω' : ℕ} {isSpecial neighborhood} (h : PowerOfTwoConstraints Y θ SpecialSet2 uniformAuxiliaryCoordinateData j s isSpecial neighborhood) (hV : F.Subvariety2 Y (coordForm θ) V) {Z : Set (Fin j → P)}
    (hj : μ + s < j) (hOptimal9 : ShimuraComponentBounds.OptimalCountBound2 (piPower j Y) (scale2 θ) isSpecial ω Z) (l : ω ≤ ω') (c0 : Fintype.card (Fin j → κ) + 2 ≤ ω') (hBoxSub : piPower j V ⊆ Z)
    (hZDepends : ∀ W ⊆ Z, F.Subvariety2 (piPower j Y) (coordForm (scale2 θ)) W → F.dim (piPower j Y) (coordForm (scale2 θ)) W ≤ μ + j * F.dim Y (coordForm θ) V) :
    ∃ Q : MvPolynomial κ ℂ, (∃ k ≤ ω * ω' ^ ZilberPink3.A.levelStepCount (Fintype.card (Fin j → κ)), Q.IsHomogeneous k) ∧ (∃ p ∈ V, eval (θ p) Q ≠ 0) ∧
      ∀ W, F.Subvariety2 Y (coordForm θ) W → W ⊆ V → F.sectionMassDefect Y (coordForm θ) SpecialSet2 W < F.sectionMassDefect Y (coordForm θ) SpecialSet2 V → ∀ p ∈ W, eval (θ p) Q = 0 := by
  classical
  obtain ⟨hFirstLe, hSecondLe, hCoLe⟩ := hOptimal9
  obtain ⟨blockFamily2, hFamilyPrime2⟩ := exists_importedModel_piPower normExponent j
  have no := (fx.hFieldInput _ _ _ _ _ hFamilyPrime2).1
  have hSucc := (fx.hNSucc _ _ _ (fx.hFieldInput _ _ _ _ _ normExponent).1).2.2.2.1
  have mn' := (fx.hNSucc _ _ _ no).2.2.2.1
  have hSpecialCover : ∀ W, F.Subvariety2 (piPower j Y) (coordForm (scale2 θ)) W → ∃ p ∈ W, isSpecial (neighborhood p) ∧ W ⊆ neighborhood p := fun W u =>
    let ⟨p, a, b⟩ := gen hFamilyPrime2 fx u h.left_independent_input_proof.1 fun S m => (h.sub S m).1
    have c := (h.left_independent_input_proof.2 p (closed_subset_ambient u.1 a)).1
    ⟨p, a, c.1, b _ c.1 c.2⟩
  obtain ⟨U, hU⟩ := s2.2 V hV
  obtain ⟨T, hT⟩ := s1.2 U (s2.1 U hU.1.1)
  have hCore := pi_subvariety (j := j) normExponent fun _ => hV
  obtain ⟨p₀, g1, -, g2⟩ := hSpecialCover _ hCore
  have lo := h.low V U p₀ hV hU (fun i => g1 i trivial) g2
  have ex : ∀ W ∈ hFirstLe.toFinset.filter fun W => p₀ ∉ W, ∃ (Q : MvPolynomial (Fin j → κ) ℂ) (k : ℕ), k ≤ ω' ^ ZilberPink3.A.levelStepCount (Fintype.card (Fin j → κ)) ∧
      Q.IsHomogeneous k ∧ eval (scale2 θ p₀) Q ≠ 0 ∧ ∀ q ∈ W, eval (scale2 θ q) Q = 0 := fun W m => by
    obtain ⟨m1, hNotMem⟩ := Finset.mem_filter.1 m
    have hMemFinset := hFirstLe.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := ZilberPink3.A.hShiftPartition fx hFamilyPrime2 hMemFinset.1 c0 (ZilberPink3.A.CoordinateRelationDegreeBound.mono (hCoLe W hMemFinset) l)
    by_contra hc
    exact hNotMem (c2.superset ⟨closed_subset_ambient hCore.1 g1, fun Q hQ => by_contra fun z => let ⟨⟨k, a, b⟩, _⟩ := c1 Q hQ
      hc ⟨Q, k, a, b, z, fun T hT => (c2.subset hT).2 Q hQ⟩⟩)
  choose! Θ k k1_2 k2 hLower8 hPowEq19 using ex
  obtain ⟨Q, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := exists_separating_slice (IsHomogeneous.prod _ Θ k k2) g1 (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 hLower8)
    (S := {y | ∃ W, (F.Subvariety2 Y (coordForm θ) W ∧ W ⊆ V ∧ F.sectionMassDefect Y (coordForm θ) SpecialSet2 W < F.sectionMassDefect Y (coordForm θ) SpecialSet2 V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using fun i => hτ i trivial
    have hCoreW := pi_subvariety normExponent fun i => (hW i).1
    obtain ⟨p, h1, h2, h3⟩ := hSpecialCover _ hCoreW
    obtain ⟨W', hWSub, hWMem, hWOpt⟩ := exists_minimal_extension fx.hNSucc no isSpecial hCoreW ((Set.pi_mono fun i _ => (hW i).2.1).trans hBoxSub)
    have hWFilter : W' ∈ hFirstLe.toFinset.filter fun W => p₀ ∉ W := Finset.mem_filter.2 ⟨hFirstLe.mem_toFinset.2 hWMem, fun m => by
      choose S hS using fun i => s1.2 _ (hW i).1
      have relativeTangent := hU.1.2.trans hT.1.2
      obtain ⟨p', r1, r2⟩ := h.up U S p hU.1.1 (fun i => ⟨(hS i).1.1, hU.1.2 ((hW i).2.1 (h1 i trivial)), (hS i).1.2 (h1 i trivial)⟩)
        T hT fun i => (hS i).2 ⟨hT.1.1, (hW i).2.1.trans relativeTangent⟩
      have hIndep := (h.left_independent_input_proof.2 p' fun i _ => (r1 i).1).1
      have e1 := mn' _ _ ((h.left_independent_input_proof.2 p (closed_subset_ambient hCoreW.1 h1)).2 ⟨hIndep.1, mem_closed_of_proj_equiv (h.sub _ hIndep.1).1 (closed_subset_ambient hCoreW.1 h1) hIndep.2 fun i => (r1 i).2⟩)
      have e2 : ∑ i, ((F.dim Y (coordForm θ) (S i) : ℤ) + F.dim Y (coordForm θ) U - F.dim Y (coordForm θ) T) ≤
          ∑ i, ((F.dim Y (coordForm θ) (W i) : ℤ) + (F.dim Y (coordForm θ) U - F.dim Y (coordForm θ) V - 1)) := Finset.sum_le_sum fun i _ => by
        obtain ⟨S', a, b, c⟩ := (sectionMassDefect_spec (Y := Y) (𝓕 := coordForm θ) (hS i).1.1 (hS i).1.2).2
        have := hSucc _ _ ((hS i).2 ⟨a, b⟩)
        have := (sectionMassDefect_spec (Y := Y) (𝓕 := coordForm θ) hT.1.1 relativeTangent).1
        have := (hW i).2.2
        omega
      rw [Finset.sum_add_distrib (f := fun i => (F.dim Y (coordForm θ) (W i) : ℤ)), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Nat.cast_sum, mul_sub, mul_sub, mul_one, ← Nat.cast_mul, ← Nat.cast_mul] at e2
      have hReduce := dim_pi_ge_sum normExponent fx _ W (fun i => (hW i).1) le_rfl
      have hFirstPart := (sectionMassDefect_spec (Y := piPower j Y) (𝓕 := coordForm (scale2 θ)) h2 h3).1
      obtain ⟨q, -, a, b⟩ := hSpecialCover _ hWMem.1
      obtain ⟨S', a', b', hSecondPart⟩ := (sectionMassDefect_spec (Y := piPower j Y) (𝓕 := coordForm (scale2 θ)) a b).2
      have hTrans2 := lo.trans (mn' _ _ ((h.left_independent_input_proof.2 p₀ (closed_subset_ambient hCore.1 g1)).2 ⟨a', b' m⟩))
      have hBound := hZDepends W' hWMem.2.1 hWMem.1
      have hChain := (Nat.cast_le.2 e1).trans (r2.trans (add_le_add le_rfl e2))
      omega⟩
    rw [map_prod]
    exact Finset.prod_eq_zero hWFilter (hPowEq19 W' hWFilter _ (hWSub fun i _ => hτ i))
  refine ⟨Q, ⟨_, (Finset.sum_le_card_nsmul _ _ _ k1_2).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)), cartanForm_map_one⟩, complement_mul_add,
    fun W a b c y m => theta_structure_properties y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Set.ncard_eq_toFinset_card _ hFirstLe] at hSecondLe

theorem E_le_A_three {k R : ℕ} (b : GrowthBounds.ScaleAtLeast65536 R) (l : k ≤ 999 := by norm_num) : E k R ≤ PureShimuraBounds2.A 3 R :=
  have : 65536 ≤ R := b
  (explicit_le_ack_six (by omega) (by omega)).trans ((show ack 6 R = PureShimuraBounds2.A 1 R by unfold PureShimuraBounds2.A; rfl).le.trans (ackIterate_mono (by norm_num) R))

theorem keyVanishing (G : MixedShimura2.GeometricAndArithmeticHypotheses) (fx : IsTrivialOn) (hRelation3 : BoundedRelationPrimeExtension) (p1 : FrobeniusProjectiveFiltration.hMulBound6) (p2 : FrobeniusProjectiveFiltration.BinaryPolynomial2) : KeyVanishingStatement := by
  intro P κ _ Y θ 𝒯 SpecialSet2 uniformAuxiliaryCoordinateData b c normExponent s1 s2 _ hb hn _ H d V hV hd
  have B : GrowthBounds.ScaleAtLeast65536 (d + b) := le_trans hb le_add_self
  have a1 : ∀ {k}, Le k (d + b) (Fintype.card κ) := Le.pairSub (hn.trans le_add_self)
  have a2 : ∀ {k}, Le k (d + b) (F.dim Y (coordForm θ) V) := Le.pairSub (((exists_chart_with_degree_bounds G normExponent hV hd).1.trans hn).trans le_add_self)
  have a3 : ∀ {k}, Le k (d + b) d := Le.pairSub le_self_add
  generalize ev : F.dim Y (coordForm θ) V = v at hd a2
  have hLe3 : Le 3 (d + b) ((d + 1) ^ (v + 1)) := (a3.add Le.discriminant_estimates_le_bound).pow (a2.add Le.discriminant_estimates_le_bound)
  obtain ⟨μ, hμ⟩ : ∃ μ, Fintype.card κ * (d + 1) ^ (v + 1) = μ := ⟨_, rfl⟩
  have hLe4 : Le 4 (d + b) μ := hμ ▸ a1.mul hLe3
  obtain ⟨j, hj⟩ : ∃ j, μ + b + 1 = j := ⟨_, rfl⟩
  have hLe6 : Le 6 (d + b) j := hj ▸ (hLe4.add (Le.pairSub le_add_self)).add Le.discriminant_estimates_le_bound
  have a7 : Le 9 (d + b) (μ + j * v + 2) := Le.add (Le.add hLe4.mono (hLe6.mul a2)) Le.discriminant_estimates_le_bound
  have hCardLe : Fintype.card (Fin j → κ) ≤ E 1 (d + b) := le_E_one_of_Le B (by simpa using (a1.pow hLe6).mono (k := 99))
  choose Φ hAtZero3 f1 f2 hCombined3 using hParams (j := j) (w := μ + j * v) G fx hRelation3 p1 normExponent hV ev hd (B.E 1) (hμ ▸ le_rfl)
    (le_E_one_of_Le B (Le.add a7.mono (Le.mul hLe6.mono a1))) (le_E_one_of_Le B hLe3.mono) (le_E_one_of_Le B (Le.add Le.discriminant_estimates_le_bound (Le.mul (Le.add a2 Le.discriminant_estimates_le_bound) a3)))
    (le_E_one_of_Le B (Le.add Le.discriminant_estimates_le_bound hLe6.mono))
  rw [show E 2 (E 1 (d + b)) = E 3 (d + b) from GrowthBounds.E_comp 2 1 _] at f1
  obtain ⟨isSpecial, neighborhood, h, hOptimal9⟩ := H (PureShimuraBounds2.A 3 (d + b)) j ((le_E_one_of_Le B hLe6.mono).trans (E_le_A_three B))
  obtain ⟨blockFamily2, hFamilyPrime2⟩ := exists_importedModel_piPower normExponent j
  replace hOptimal9 := hOptimal9 (Set.range fun cc => rename (Sum.inr ∘ cc) (Φ cc)) (by
    rintro _ ⟨cc, rfl⟩
    refine ⟨fun t ρ r1 r2 => ?_, (f2 cc).imp fun k u => ?_⟩
    · rw [aeval_rename]
      refine (p2 _ _ _ (2 ^ E 3 (d + b)) (f1 cc).1 (fun m => by exact_mod_cast (f1 cc).2 m) _ ρ r1 fun i => r2 _).trans
        (mul_le_mul ?_ (pow_le_pow_right₀ r1 (E_le_A_three B)) (by positivity) (by positivity))
      have : (E 3 (d + b) + 1) ^ (μ + j * v + 2) * 2 ^ E 3 (d + b) ≤ 2 ^ PureShimuraBounds2.A 3 (d + b) := ((le_E_succ_of_Le (k := 3) B (Le.mul (Le.pow
        (Le.add (Le.pairSub le_rfl) Le.discriminant_estimates_le_bound) (Le.pairSub (GrowthBounds.up (le_E_one_of_Le B a7.mono)))) (Le.pow Le.discriminant_estimates_le_bound (Le.pairSub le_rfl)))).trans
        (E_le_A_three B)).trans Nat.lt_two_pow_self.le
      rw [Fintype.card_fin]
      exact_mod_cast this
    · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ (Fin j → κ) → ℕ) = 1 from funext (by rintro (i | i); exacts [i.elim0, rfl])]
      exact u.rename_isHomogeneous)
  beta_reduce
  generalize c (PureShimuraBounds2.A 3 (d + b)) = ω at hOptimal9 ⊢
  have l : d + b ≤ ω + d + b := by omega
  have B' := B.mono l
  have hTrans := hCardLe.trans (GrowthBounds.E_mono 1 l)
  have a0 : ω ≤ E 1 (ω + d + b) := GrowthBounds.le_E_of_le 1 (by omega)
  have key := exists_homogeneous_poly_vanishing_on_smaller_defect (μ := μ) fx normExponent s1 s2 h hV (by omega) hOptimal9 (a0.trans le_self_add) (Nat.add_le_add_right hTrans 2)
  rw [ev] at key
  obtain ⟨Q, ⟨k, q0, cartanForm_map_one⟩, complement_mul_add⟩ := key (fun p m => ⟨closed_subset_ambient (pi_subvariety normExponent fun _ => hV).1 m, by
      rintro _ ⟨cc, rfl⟩
      rw [aeval_rename]
      exact hCombined3 cc p m⟩) fun W u w => ring_krull_dim_le_of_trdeg_le hFamilyPrime2 fx w fun cc =>
    ⟨map (Int.castRingHom ℂ) (Φ cc), fun z => hAtZero3 cc (map_injective _ Int.cast_injective (z.trans (map_zero _).symm)),
      (f2 cc).imp fun _ a => a.map _, fun p m => (eval_map_int_cast_eq_aeval2 _ _).trans (by
        have := (u m).2 _ ⟨cc, rfl⟩
        rw [aeval_rename] at this
        exact this)⟩
  exact ⟨Q, ⟨⟨k, q0.trans ((le_E_succ_of_Le (k := 1) B' (Le.mul (Le.pairSub a0) (Le.pow (Le.add (Le.pairSub le_rfl) Le.discriminant_estimates_le_bound) (Le.mul (Le.pow Le.discriminant_estimates_le_bound
    (Le.mul (Le.add (Le.pairSub hTrans) Le.discriminant_estimates_le_bound) (Le.add (Le.pairSub hTrans) Le.discriminant_estimates_le_bound))) (Le.pow (Le.add (Le.pairSub hTrans) Le.discriminant_estimates_le_bound) Le.discriminant_estimates_le_bound))))).trans
    (E_le_A_three (k := 1 + 1) B' (by norm_num))), cartanForm_map_one⟩, fun _ => trivial⟩, complement_mul_add⟩
end ShimuraComponentBounds.BoxCombinatorics
