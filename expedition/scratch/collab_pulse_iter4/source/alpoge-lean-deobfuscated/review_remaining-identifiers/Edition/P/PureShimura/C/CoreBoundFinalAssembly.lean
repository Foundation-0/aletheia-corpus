/- Reading edition
Shows a level exponent parameter is primitive recursive given the good reduction bound,
and combines eight quotient, projection, realization, cover and reduction inputs into the
final core bound.
-/

import P.PureShimura.C.CongruenceIndexCountingAssembly
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
namespace PureShimura2.PadicLevelBounds
open Matrix
open L (harm)
section LocalCoordinates
variable {Γ : Type} [Group Γ]
end LocalCoordinates
section TracePairing
open Matrix
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
end TracePairing
section LatticeEstimates2
open Matrix
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
end LatticeEstimates2
section GoodReduction4
open Matrix
theorem level_param_primrec [PureShimuraBounds2.T.Sc] (hGoodReduction : PureShimura2.PadicLevelBounds.T.GoodReductionBound2) (c : ℕ) : PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition c) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun expConst : ℕ => ∀ (n : ℕ) (L : LieLattice2 n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : padicGL n l) (d : SameWeightHeightLe L l c a β B δ w t), B → Control (padicVal l) ((l : ℝ) ^ (2 * a + expConst * β)) t := by
  obtain ⟨expConst, hG⟩ := hGoodReduction c
  refine ⟨expConst, fun n L l _ a β B δ w t d hB => ?_⟩
  have hlPos2 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hOneLeL8 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hTwoLeC : 2 ≤ c := by have := d.ok.1.1; omega
  have hGSpec := hG n L ℚ_[l] (padicVal l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : residualTerm2 L 2 d.x := d.ty.1.isBounded_iff2.2.1
  have hxc : residualTerm2 L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : logT (padicVal l) ((l : ℝ) ^ β) d.x := d.rowSchedule.1 d.x (by simp)
  choose π _ hGoodRed hπ using fun i : ℤ => hGSpec d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ expConst := by positivity
  have hPowNonneg : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + expConst * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ expConst := by
    rw [← pow_mul, ← pow_add, mul_comm β expConst]
  rw [d.tt.2.1 hB, e2]
  refine ⟨matBound_of_eigen_decomp L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ hGoodRed hPowNonneg hB0,
    matBound_of_eigen_decomp L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ hGoodRed hPowNonneg hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ hOneLeL8 (by push_cast; nlinarith)
  · intro i y hy
    exact inv_mulVec_eigen (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ hOneLeL8 (by push_cast; nlinarith)
end GoodReduction4
section LieLatticeBounds
open Matrix
end LieLatticeBounds
section OrbitCounting
variable {Γ : Type} [Group Γ]
end OrbitCounting
section RelativeIndex
variable {Γ : Type} [Group Γ]
end RelativeIndex
section CosetActions
open Matrix
variable {n : ℕ} {l : ℕ} [Fact l.Prime]
end CosetActions
section IntersectionBounds
open Matrix
theorem core_bound_of_inputs [PureShimuraBounds2.T.Sc] (hQuotientFamily : PureShimura2.PadicLevelBounds.T.boundedQuotientFamily) (hQuotientBounds : PureShimura2.PadicLevelBounds.T.Sl2CaseConjugateInverse) (hProjectionBounds : PureShimura2.PadicLevelBounds.T.Sl2CaseConjugateBounded) (hProjectorReal : PureShimura2.PadicLevelBounds.T.BoundedProjectorRealization) (hRealizationInput : RelIndexConjInversion) (hProjectionInput : PadicCosetCountBound)
    (exists_extension2 : PureShimura2.PadicLevelBounds.T.NilpotentExpEstimates) (hGoodReduction : PureShimura2.PadicLevelBounds.T.GoodReductionBound2) : PureShimura2.PadicLevelBounds.T.Sl2CaseOrbitCount := by
  intro c
  obtain ⟨dBound, hD⟩ := hQuotientFamily c
  obtain ⟨tBound, hT⟩ := hQuotientBounds c
  obtain ⟨mBound, hM⟩ := hProjectionBounds c
  obtain ⟨sBound, hS⟩ := hProjectorReal c
  obtain ⟨witnessE, hE⟩ := exists_extension2 c
  obtain ⟨expConst, hG⟩ := level_param_primrec hGoodReduction c
  refine ⟨max (max dBound tBound) (max (max mBound sBound) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, hCT⟩, ⟨hCM, hCS⟩, hOneLeC⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨tScale, hT'⟩ := hT C hCT
  obtain ⟨firstScale, hM'⟩ := hM C hCM
  obtain ⟨secondScale, hS'⟩ := hS C hCS
  refine ⟨expConst + secondScale + (2 * secondScale + 1) * c ^ 2 + C * c ^ 2 + (2 * firstScale + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have hlPrime : l.Prime := Fact.out
  have hlPos : 0 < l := hlPrime.pos
  have hOneLeL8 : (1 : ℝ) ≤ l := by exact_mod_cast hlPrime.one_lt.le
  have hβ := beta_pos_of_three L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set intersection := ProductExpansionNormBounds L l ⊓ genericFiberMap {δ.1, w.1} with hIntersectionDef
  set interGroup := G L ℚ_[l] ⊓ genericFiberMap {δ.1, w.1} with hAmbientDef
  have htMemInter : t ∈ interGroup := d.tt.1
  have htMemG : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 htMemInter).1
  obtain ⟨tWitness, s, hsMem, hst⟩ := hT' n L l a β B δ w t d hB
  have hESpec := (hE n L ℚ_[l] (padicVal l) ((l : ℝ) ^ β) d.ok.1).2.1
  have hGSpec2 := hG n L l a β B δ w t d hB
  have hIntersectionLeAmbient : intersection ≤ interGroup := fun g hg =>
    Subgroup.mem_inf.2 ⟨(level_three_props L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have hIntersectionLeLeft : intersection ≤ ProductExpansionNormBounds L l := inf_le_left
  have hMemIntersection : ∀ g ∈ ProductExpansionNormBounds L l, g ∈ interGroup → g ∈ intersection := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have hPLeInf := P_le_Kprime d C hOneLeC
  have hPLeLeft : d.P C ≤ ProductExpansionNormBounds L l := hPLeInf.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (level_three_props L (hPLeLeft hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ genericFiberMap {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact centralizer_anti (by simp) h5
  have hTripleMulMemG : ∀ x y z : padicGL n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ interGroup, intersection.relIndex (intersection.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := exists_pow_bound z
    obtain ⟨s', _, hs'⟩ := covering_by_congruence hProjectionInput L (2 * N) β hβ
    refine (relIndex_le_card_of_cover intersection (ProductExpansionNormBounds L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨hValMem4, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := level_three_props L (hIntersectionLeLeft hk)
      have hzMemG : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (hTripleMulMemG _ _ _ hzMemG hValMem4 ((G L ℚ_[l]).inv_mem hzMemG)) (twoSided_conj hN one_le_I_two alpha_add_three_le_two_pow_I_two)
    · intro g hg g' hg' h3
      have hle := conj_map_le interGroup intersection hIntersectionLeAmbient hz
      exact hMemIntersection _ h3 (interGroup.mul_mem (interGroup.inv_mem (hle hg)) (hle hg'))
  have hProjectionInput2 := conj_mem_Kprime d hB C hOneLeC
  obtain ⟨sY, _, hsY⟩ := covering_by_congruence hProjectionInput L (2 * (2 * a + expConst * β)) β hβ
  have hCosetSetFinite : {y : padicGL n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : padicGL n l) : padicGL n l ⧸ d.K') = y}.Finite := by
    refine (finite_ncard_le_of_cover _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ ProductExpansionNormBounds L l then
      ((h.choose * t : padicGL n l) : padicGL n l ⧸ d.K') else ((1 : padicGL n l) : padicGL n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨hValMem4, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := level_three_props L (hPLeLeft hk)
    have hb : Control (padicVal l) ((l : ℝ) ^ (2 * (2 * a + expConst * β))) (t⁻¹ * k * t) := by
      have := twoSided_conj (twoSided_inv hGSpec2) one_le_I_two alpha_add_three_le_two_pow_I_two
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (hTripleMulMemG _ _ _ ((G L ℚ_[l]).inv_mem htMemG) hValMem4 htMemG) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ ProductExpansionNormBounds L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨hkReal, hChosenClose3⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine hProjectionInput2 _ ((d.P C).mul_mem ((d.P C).inv_mem hkReal) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (ProductExpansionNormBounds L l).mul_mem ((ProductExpansionNormBounds L l).inv_mem hChosenClose3) h3
  obtain ⟨s0, hCoverCardBound, hs0⟩ := hProjectionInput n L l 0 (C * β)
  let chooseNearby : padicGL n l → padicGL n l := fun a' =>
    if h : ∃ m ∈ intersection, a'⁻¹ * m ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let imageSet := (s0.filter (fun a' => ∃ m ∈ intersection, a'⁻¹ * m ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹)).image chooseNearby
  have hFrameCard : imageSet.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hCoverCardBound
  have hSubset : ∀ a' ∈ imageSet, a' ∈ intersection := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [chooseNearby, dif_pos hb']
    exact hb'.choose_spec.1
  have hFrameCovers : ∀ m ∈ intersection, ∃ a' ∈ imageSet, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨boundWitness, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := level_three_props L (hIntersectionLeLeft hm)
    obtain ⟨b, hb, hApproximation⟩ := hs0 m boundWitness ⟨by simpa using one_le_I_two, by simpa using alpha_add_three_le_two_pow_I_two⟩
    have hex : ∃ m ∈ intersection, b⁻¹ * m ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, hApproximation⟩
    refine ⟨chooseNearby b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [chooseNearby, dif_pos hex]
    obtain ⟨hm0, hChosenClose⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ intersection := intersection.mul_mem (intersection.inv_mem hm0) hm
    have hChooseMem : hex.choose⁻¹ * m ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (congruenceSubgroup3 L (padicVal l) _).mul_mem ((congruenceSubgroup3 L (padicVal l) _).inv_mem hChosenClose) hApproximation
    exact mem_P_of_props d hB C _ (hIntersectionLeLeft hmem) (Subgroup.mem_inf.1 hmem).2 hChooseMem
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (padicGL n l ⧸ d.K'), T.card ≤ l ^ ((2 * (firstScale * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ ProductExpansionNormBounds L l) →
        ((k * t : padicGL n l) : padicGL n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, hFirstCoverCardBound, hs1⟩ := covering_by_congruence hProjectionInput L (firstScale * β) β hβ
    let F : padicGL n l → padicGL n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ ProductExpansionNormBounds L l then
        ((h.choose * t : padicGL n l) : padicGL n l ⧸ d.K') else ((1 : padicGL n l) : padicGL n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans hFirstCoverCardBound, ?_⟩
    rintro k hk ⟨g, hg, hControl4, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have hkMemG := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := hTripleMulMemG _ _ _ ((G L ℚ_[l]).inv_mem hkMemG) hg hkMemG
    have hConjFixesE : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : padicGL n l) : SquareMatrix n ℚ_[l]), hControl4,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have hConjMem : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ ProductExpansionNormBounds L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have hFirstScaleSpec := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' hConjFixesE hConjMem
    have hConjMemG : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := hTripleMulMemG _ _ _ ((G L ℚ_[l]).inv_mem htMemG) (hPG _ hq) htMemG
    obtain ⟨a', ha', h4⟩ := hs1 _ hConjMemG hFirstScaleSpec
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ ProductExpansionNormBounds L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨hkReal, hChosenClose2⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine hProjectionInput2 _ ((d.P C).mul_mem ((d.P C).inv_mem hkReal) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (ProductExpansionNormBounds L l).mul_mem ((ProductExpansionNormBounds L l).inv_mem hChosenClose2) h4
  have hRangeImp : ∀ u, UniformResiduesBelowDepth L (padicVal l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (secondScale * β) * (ProductExpansionNormBounds L l).relIndex (interGroup ⊓ MulAction.stabilizer (padicGL n l) ((u * t : padicGL n l) : padicGL n l ⧸ d.K')) ∧
      (intersection.map (MulAut.conj t).toMonoidHom).relIndex
        (interGroup ⊓ MulAction.stabilizer (padicGL n l) ((u * t : padicGL n l) : padicGL n l ⧸ d.K')) ≤ l ^ ((2 * (secondScale * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨secondWitness, hSecondScaleSpec⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨secondWitness, ?_⟩
    obtain ⟨s2, hSecondCoverCardBound, hSecondCover⟩ := covering_by_congruence hProjectionInput L (secondScale * β) β hβ
    refine ((relIndex_le_card_of_cover (intersection.map (MulAut.conj t).toMonoidHom) ((ProductExpansionNormBounds L l).map (MulAut.conj t).toMonoidHom)
      (interGroup ⊓ MulAction.stabilizer (padicGL n l) ((u * t : padicGL n l) : padicGL n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans hSecondCoverCardBound)
    · intro g hg
      have hgMemAmbient : g ∈ interGroup := (Subgroup.mem_inf.1 hg).1
      have hgMemG : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hgMemAmbient).1
      obtain ⟨a', ha', h4⟩ := hSecondCover _ (hTripleMulMemG _ _ _ ((G L ℚ_[l]).inv_mem htMemG) hgMemG htMemG) (hSecondScaleSpec g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, hConjEq⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hConjEq
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← hConjEq]; group
      have hkMemAmbient : k ∈ interGroup := by
        rw [hk']
        exact interGroup.mul_mem (interGroup.mul_mem (interGroup.inv_mem htMemInter)
          (interGroup.mul_mem (interGroup.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) htMemInter
      refine Subgroup.mem_map.2 ⟨k, hMemIntersection k hk hkMemAmbient, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact hConjEq
  have hExistsG : ∀ k ∈ d.P C, ∃ g ∈ generatedGroup L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (generatedGroup L ℚ_[l]).mul_mem tWitness
      (generated_normal_under_auto L hESpec k (G_preserves_bracket L (hPG k hk)) _ ((generatedGroup L ℚ_[l]).inv_mem tWitness)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact hPLeInf hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ ProductExpansionNormBounds L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ ProductExpansionNormBounds L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ ProductExpansionNormBounds L l := by
    rintro k _ k' _ ⟨g, hg, hControl4, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [hControl4]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (ProductExpansionNormBounds L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : padicGL n l) : padicGL n l ⧸ d.K') = ((k' * t : padicGL n l) : padicGL n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ ProductExpansionNormBounds L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, hSSpec, hCoverSpec⟩ := index_count_assembly d.K' (ProductExpansionNormBounds L l) interGroup intersection (d.P C) (generatedGroup L ℚ_[l]) t
    (fun u => UniformResiduesBelowDepth L (padicVal l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ ProductExpansionNormBounds L l)
    (l ^ a) (l ^ (secondScale * β)) (l ^ ((2 * (secondScale * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (firstScale * β) + β) * n ^ 2))
    (pow_pos hlPos a) inf_le_left hPLeInf htMemInter hIntersectionLeLeft hIntersectionLeAmbient hMemIntersection
    (hD' n L l a β B δ w t d)
    (fun u hu => unipotentWord_mem_generated L (padicVal l) hu)
    (fun m hm g hg => generated_normal_under_auto L hESpec m (G_preserves_bracket L (level_three_props L (hIntersectionLeLeft hm)).1) g hg)
    hRangeImp
    (fun S' hSubgroupLe h1 h2 => relIndex_conj_of_inversion hRealizationInput interGroup intersection S' t s htMemInter hsMem hst hIntersectionLeAmbient hSubgroupLe hcomm h1 h2)
    hCosetSetFinite.toFinset (fun y => hCosetSetFinite.mem_toFinset)
    imageSet hFrameCard hSubset hFrameCovers
    hrefl hsymm hsep hN1 hExistsG
  have hLocalBoundLeTotal : expConst ≤ expConst + secondScale + (2 * secondScale + 1) * c ^ 2 + C * c ^ 2 + (2 * firstScale + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, hPLeLeft, congruence_le_Kprime d _ (by omega), htMemG,
    twoSided_mono hGSpec2 (pow_le_pow_right₀ hOneLeL8 (Nat.add_le_add_left (Nat.mul_le_mul hLocalBoundLeTotal le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(hSSpec k hk).1, (hSSpec k hk).2.1,
      fun k' hk' g hg hControl4 h3 => (hSSpec k hk).2.2 k' hk' ⟨g, hg, hControl4, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (secondScale * β) + β) * n ^ 2 ≤ (2 * secondScale + 1) * c ^ 2 * β := by
    calc (2 * (secondScale * β) + β) * n ^ 2 = ((2 * secondScale + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * secondScale + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * secondScale + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (firstScale * β) + β) * n ^ 2 ≤ (2 * firstScale + 1) * c ^ 2 * β := by
    calc (2 * (firstScale * β) + β) * n ^ 2 = ((2 * firstScale + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * firstScale + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * firstScale + 1) * c ^ 2 * β := by ring
  have hExponentSumLe : secondScale * β + (2 * (secondScale * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (firstScale * β) + β) * n ^ 2 ≤
      (expConst + secondScale + (2 * secondScale + 1) * c ^ 2 + C * c ^ 2 + (2 * firstScale + 1) * c ^ 2) * β := by
    have e : (expConst + secondScale + (2 * secondScale + 1) * c ^ 2 + C * c ^ 2 + (2 * firstScale + 1) * c ^ 2) * β =
        expConst * β + (secondScale * β + (2 * secondScale + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * firstScale + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have hPowerProductLe : l ^ (secondScale * β) * l ^ ((2 * (secondScale * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (firstScale * β) + β) * n ^ 2) ≤
      l ^ ((expConst + secondScale + (2 * secondScale + 1) * c ^ 2 + C * c ^ 2 + (2 * firstScale + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right hlPos hExponentSumLe
  calc V.card * l ^ a ≤ l ^ (secondScale * β) * l ^ ((2 * (secondScale * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (firstScale * β) + β) * n ^ 2) * S.card := hCoverSpec
    _ ≤ _ := Nat.mul_le_mul_right _ hPowerProductLe
end IntersectionBounds
end PureShimura2.PadicLevelBounds
