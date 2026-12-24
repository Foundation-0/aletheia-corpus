/- Reading edition
Constructs Frobenius-fixed units on a torus whose monomials are Galois-equivariant and
congruent to prescribed powers, using separation of distinct weight characters and
smallness of exponent differences.
-/

import P.PureShimura.G.GaloisTorusUnitsAndComplexEmbedding
import P.PureShimura.A.AdmissibleConjugatorsAndAdelicClosure

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
open Matrix LatticeModel LatticeModel.TriBits coordDiff
open Transfer4 (WeightedLieData)
open FiniteGrowthAlgebra.SecondAuxIndex (selectCoordinateBlock torusElement2)
open normProduct (ratMatrixToComplex translateWitt)
open LT.A (IsIntegralAutomorph)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {l : ℕ} {D : Datum2} {𝔱 : RationalSubspace D.n} {H : WeightedLieData D.n l} {P : SquareMatrix D.n ℂ}

theorem is_galois_of_algebraic_alg_closed (m : termModel D 𝔱 H P) : ∃ ρ : IsIntegralAutomorph →* SquareMatrix l ℤ, (∀ σ : IsIntegralAutomorph, IsWeightVector H H (P⁻¹ * P.map σ) (ρ σ)) ∧ ∀ σ k, ρ σ k ∈ Set.range H.wt := by
  choose s hs using m.σ.base.1
  choose V hV using fun σ => (m.sj σ).exists_shift
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have r : ∀ (σ : IsIntegralAutomorph) k, ∃ j, ∀ V, IsWeightVector H H (P⁻¹ * P.map σ) V → H.wt j = V k := fun σ k => ((m.sj σ).row (s k)).imp fun j h V w => by
    rw [w _ _ h, hs, single_one_vecMul]; rfl
  have q : ∀ (σ : IsIntegralAutomorph) V', IsWeightVector H H (P⁻¹ * P.map σ) V' → V σ = V' := fun σ V' w => funext fun k =>
    let ⟨_, h⟩ := r σ k; (h _ (hV σ)).symm.trans (h _ w)
  refine ⟨⟨⟨V, q 1 1 fun i j h => ?_⟩, fun σ τ => q _ _ fun i j h => ?_⟩, hV, fun σ k => (r σ k).imp fun j h => h _ (hV σ)⟩
  · rw [show P.map (1 : IsIntegralAutomorph) = P from rfl, nonsing_inv_mul _ u] at h
    rw [vecMul_one, not_not.1 fun z => h (one_apply_ne z)]
  · rw [show P.map (σ * τ : IsIntegralAutomorph) = (P.map τ).map σ from rfl, ← mul_nonsing_inv_cancel_left P (P.map τ) u, Matrix.map_mul,
      ← mul_assoc, mul_apply] at h
    obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [hV τ a j fun z => right_ne_zero_of_mul h ((congrArg σ z).trans (map_zero σ)), hV σ i a (left_ne_zero_of_mul h), vecMul_vecMul]
theorem exists_unit_character {S : Set (Fin l → ℤ)} (hFinite38 : S.Finite) (ρ : IsIntegralAutomorph →* SquareMatrix l ℤ) (r : ∀ σ k, ρ σ k ∈ S) (φ : A →+* A) (j : A →+* ℂ) {q : A}
    (c : ∀ w, φ w = w → ∃ m : ℤ, q ∣ w - m) (un : ∀ a b, IsUnit b → q ∣ a - b → IsUnit a) {t : Fin l → A} (hFixed55 : ∀ k, φ (t k) = t k)
    (ac : ∀ σ, (ρ σ).map (Int.castRingHom ℂ) *ᵥ ((σ.toRingHom.comp j) ∘ t) = j ∘ t)
    (sp : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → IsUnit (Int.castRingHom A ∘ v ⬝ᵥ t - Int.castRingHom A ∘ v' ⬝ᵥ t)) (ν : Fin l → ℤ) {z : Aˣ}
    (e : φ z = z) : ∃ u : Fin l → Aˣ, (∀ w, φ (selectCoordinateBlock u w) = selectCoordinateBlock u w) ∧ (∀ (σ : IsIntegralAutomorph) w, σ (j (selectCoordinateBlock u (w ᵥ* ρ σ))) = j (selectCoordinateBlock u w)) ∧
      ∀ w, q ∣ (selectCoordinateBlock u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧ ((∀ σ, (w ᵥ* ρ σ) ⬝ᵥ ν = 0) → selectCoordinateBlock u w = 1) := by
  classical
  let Γ := ρ.toHomUnits.range
  have hGammaMem7 : ∀ (γ : Γ) k, γ.1.1 k ∈ S := fun ⟨_, σ, h⟩ k => h ▸ r σ k
  have := hFinite38.to_subtype
  have : Finite Γ := .of_injective (fun γ k => (⟨_, hGammaMem7 γ k⟩ : S)) fun a b h =>
    Subtype.ext (Units.ext (funext fun k => congrArg Subtype.val (congrFun h k)))
  have := Fintype.ofFinite Γ
  let rr : IsIntegralAutomorph →* Γ := ρ.toHomUnits.rangeRestrict
  let ev := Pi.evalRingHom fun _ : Γ => A
  let R : Subring (Γ → A) := (⨅ γ, (φ.comp (ev γ)).eqLocus (ev γ)) ⊓
    ⨅ (σ : IsIntegralAutomorph) (γ), ((σ.toRingHom.comp j).comp (ev γ)).eqLocus (j.comp (ev (rr σ * γ)))
  have hMemCharacter : ∀ β, β ∈ R ↔ (∀ γ, φ (β γ) = β γ) ∧ ∀ (σ : IsIntegralAutomorph) γ, σ (j (β γ)) = j (β (rr σ * γ)) := fun β => by
    simp only [R, Subring.mem_inf, Subring.mem_iInf]; rfl
  have mv : ∀ {B : Type} [CommRing B] (f : A →+* B) (M : SquareMatrix l ℤ) k, f ((M.map (Int.castRingHom A) *ᵥ t) k) =
      (M.map (Int.castRingHom B) *ᵥ (f ∘ t)) k := fun f M k => by simp [mulVec, dotProduct]
  obtain ⟨β, b, b1, b2⟩ := exists_approx_indicator 1 φ R q c (fun β b => ((hMemCharacter β).1 b).1) (fun γ g => by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 fun h : (1⁻¹ : Γ).1.1 = γ⁻¹.1.1 => g (inv_injective (Subtype.ext (Units.ext h))).symm
    refine ⟨fun γ => (γ⁻¹.1.1.map (Int.castRingHom A) *ᵥ t) k, (hMemCharacter _).2 ⟨fun γ => ?_, fun σ γ => ?_⟩, sp _ (hGammaMem7 _ k) _ (hGammaMem7 _ k) hk⟩
    · rw [mv, show φ ∘ t = t from funext hFixed55]
    · refine (mv (σ.toRingHom.comp j) _ k).trans ?_
      rw [mv, ← ac σ, mulVec_mulVec, ← Matrix.map_mul, show γ⁻¹ = (rr σ * γ)⁻¹ * rr σ by group]; rfl) e
  obtain ⟨f1, f2⟩ := (hMemCharacter β).1 b
  choose U hU using fun γ => show IsUnit (β γ) from if g : γ = 1 then un _ _ z.isUnit (g ▸ b1) else un _ _ isUnit_one (b2 γ g)
  have hMonomialEval : ∀ w, selectCoordinateBlock (fun k => ∏ γ, U γ ^ (γ.1.1 *ᵥ ν) k) w = ∏ γ, U γ ^ ((w ᵥ* γ.1.1) ⬝ᵥ ν) := fun w => by
    simp only [← dotProduct_mulVec, ← FiniteGrowthAlgebra.SecondAuxIndex.selectCoordinateBlock_zpow, selectCoordinateBlock, ← Finset.prod_zpow]; exact Finset.prod_comm
  have mp : ∀ {B : Type} [CommRing B] (f : A →+* B) w, f (selectCoordinateBlock (fun k => ∏ γ, U γ ^ (γ.1.1 *ᵥ ν) k) w) =
      (∏ γ, Units.map f.toMonoidHom (U γ) ^ ((w ᵥ* γ.1.1) ⬝ᵥ ν)).1 := fun f w => by
    simp only [hMonomialEval, ← map_zpow, ← map_prod]; rfl
  obtain rfl : (fun γ => (U γ).1) = β := funext hU
  refine ⟨_, fun w => (mp φ w).trans ?_, fun σ w => (mp (σ.toRingHom.comp j) _).trans ?_, fun w => ⟨?_, fun h => ?_⟩⟩
  · rw [hMonomialEval]; exact congrArg _ (Finset.prod_congr rfl fun γ _ => congrArg (· ^ _) (Units.ext (f1 γ)))
  · rw [mp, ← Equiv.prod_comp (Equiv.mulLeft (rr σ)) fun γ => Units.map j.toMonoidHom (U γ) ^ ((w ᵥ* γ.1.1) ⬝ᵥ ν)]
    exact congrArg _ (Finset.prod_congr rfl fun γ _ => congrArg₂ (· ^ ·) (Units.ext (f2 σ γ)) (by rw [vecMul_vecMul]; rfl))
  · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, mp, Finset.prod_eq_single 1 (fun γ _ g => by
      rw [show Units.map _ (U γ) = 1 from Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (b2 γ g))), _root_.one_zpow])
      (by simp), show Units.map _ (U 1) = Units.map (Ideal.Quotient.mk _).toMonoidHom z from
        Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 b1)), ← map_zpow, show w ᵥ* (1 : Γ).1.1 = w from vecMul_one w]
    rfl
  · rw [hMonomialEval]; exact Finset.prod_eq_one fun ⟨_, σ, g⟩ _ => by subst g; exact (congrArg _ (h σ)).trans (zpow_zero _)
theorem torusMatrix_map {N : ℕ} {H : WeightedLieData N l} (f : A →+* B) (u : Fin l → Aˣ) : (torusElement2 H u).map f = torusElement2 H fun k => Units.map f.toMonoidHom (u k) := by
  rw [torusElement2, torusElement2, diagonal_map (map_zero f)]
  exact congrArg _ (funext fun i => by simp only [selectCoordinateBlock, ← map_zpow, ← map_prod]; rfl)

theorem norm2 (w : boundedFiberWitnesses) (hFinMod : TermModelForAllData) (pp : IntegralFixedMatrixDescends) (ap : LocalIntegrality2) : GaloisEquivThetaRatios := fun D C g s => by
  obtain ⟨c, c0, ap⟩ := ap D C g s
  have m := hFinMod D C g
  obtain ⟨c', -, std_properties⟩ := m.σ.std_properties
  refine ⟨c + c' + 2, by omega, fun p _ e eg o ν z k hkSpec => ?_⟩
  obtain ⟨⟨P, P', hP, hP'⟩, hApprox⟩ := ap p e eg (by omega)
  subst eg
  change termModel D e.𝔱 e.H₀ e.P₀ at m
  obtain ⟨ρ, exists_shift, r⟩ := is_galois_of_algebraic_alg_closed m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := supportFiltration w e.toLoc
  have un : ∀ k a b, IsUnit b → (p : e.W) ^ (k + 1) ∣ a - b → IsUnit a := fun k a b x y => h.scaleParameter fun t =>
    (h.mem b).1 (by simpa using t.sub ((dvd_pow_self _ k.succ_ne_zero).trans y)) (x.map _)
  obtain ⟨y, d, hyProp, y2, -, hyAux⟩ := FiniteGrowthAlgebra.IsGoodRing.reg2 (H := e.H₀)
    (std_properties c' le_rfl _ (factorial_isUnit_of_lt_prime h.hp (by omega) (base_scale_input (fixed_subring_regular_complete e.frobeniusOnValuationRing (w.2 p e.toLoc).2.1.1 h.torsion_bound_of_projection_inputs).1))).1
  obtain ⟨a, x, hxSpec, hx⟩ := hApprox {i | e.H₀.wt i = 0} (Subring.subtype _ ∘ y) 1
    (fun σ i j q => not_iff_not.1 ⟨(m.sj σ).weight_ne_zero_of_entry_ne_zero q, (m.sj σ).weight_ne_zero_of_entry q⟩) fun i => ⟨(y i).2, fun b => congrArg Subtype.val (y2 i b)⟩
  choose s hs using m.σ.base.1
  have hfCompMem : ∀ f : e.W →+* ℂ, f ∘ x ∈ zeroWeightSpace e.H₀ := fun f i b => (congrArg f ((hx i).2.1 b)).trans (map_zero f)
  have am : ∀ (f : e.W →+* ℂ) i, diagEntryForm e.H₀ i (f ∘ x) = f (ad e.H₀.L e.W x i i) := fun f i => congrFun₂ (ad_map_ringHom f x) i i
  have lin : ∀ (f : e.W →+* ℂ) i, f (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) = diagEntryForm e.H₀ i (f ∘ x) :=
    fun f i => by
      obtain ⟨t, ht⟩ := exists_coord_eq_weight_sum m.σ (hfCompMem f)
      rw [ht, dotProduct, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, ← am, ht, hs]; simp [Pi.single_apply]
  obtain ⟨v, v1, v2, v3⟩ := exists_unit_character (Set.finite_range _) ρ r e.frobeniusOnValuationRing (embedding6 e.toLoc) (fun x => ((localization_statement_of_count_bound w).2 p e.toLoc (by omega)).1 x (k + 1))
    (un k) (t := fun k => ad e.H₀.L e.W x (s k) (s k)) (fun k => (congrFun₂ (ad_map_ringHom e.frobeniusOnValuationRing x) _ _).symm.trans (by
      rw [show e.frobeniusOnValuationRing ∘ x = x from funext fun i => (hx i).1])) (fun σ => funext fun k => by
      obtain ⟨j, q⟩ := (m.sj σ).row (s k)
      have := (lin (σ.toRingHom.comp (embedding6 e.toLoc)) j).trans ((m.sj σ).partitionEntropy (hfCompMem _) q)
      rw [exists_shift σ _ _ q, hs, single_one_vecMul, ← mulVec_mulVec, show e.P₀.map σ *ᵥ (σ.toRingHom.comp (embedding6 e.toLoc) ∘ x) =
        e.P₀ *ᵥ (embedding6 e.toLoc ∘ x) from
        (map_mulVec_comp3 σ.toRingHom e.P₀ (embedding6 e.toLoc ∘ x)).trans ((congrArg (σ ∘ ·) hxSpec.symm).trans (.trans (funext fun i => by
          simp [permutationTags, countable_algebraicClosure_rat]) hxSpec)), mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, am] at this
      exact .trans (by simp [mulVec, dotProduct]) this) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ q
      have t : ∀ i, (p : e.W) ^ (0 + 1) ∣ (Int.castRingHom _ ∘ e.H₀.wt i ⬝ᵥ fun k => ad e.H₀.L e.W x (s k) (s k)) - d i := fun i => by
        have := congrFun₂ (ad_map_ringHom (H := e.H₀) (Subring.subtype _) y) i i
        rw [hyProp, map_apply, diagonal_apply_eq] at this
        rw [embedding_injective4 _ ((lin _ i).trans (am _ i)), show (d i : e.W) = _ from this.symm, ← Matrix.sub_apply, ← L.ad_sub, ad_apply_eq_sum]
        exact Finset.dvd_sum fun c _ => (hx c).2.2.mul_right _
      exact un 0 _ _ ((hyAux i j q).map (Subring.subtype _)) (by convert (t i).sub (t j) using 1; simp; ring)) ν hkSpec
  have hConjMap : ∀ v, (P * torusElement2 e.H₀ v * P').map (embedding6 e.toLoc) = e.P₀ * (torusElement2 e.H₀ v).map (embedding6 e.toLoc) * e.P₀⁻¹ := fun v => by
    rw [Matrix.map_mul, Matrix.map_mul]; exact congrArg₂ (· * _ * ·) hP hP'
  have pi : ∀ x, e.P₀ *ᵥ e.P₀⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  obtain ⟨θ, t1, t2, hThetaSpec⟩ := pp D p e.w ((P * torusElement2 e.H₀ v * P').map (embedding6 e.toLoc)) ((P * torusElement2 e.H₀ v⁻¹ * P').map (embedding6 e.toLoc)) D.y₀
    m.hundred_le_lam.1.1 h.hp (fun x => by
      have : e.P₀⁻¹ * ad D.L ℂ x = ad e.H₀.L ℂ (e.P₀⁻¹ *ᵥ x) * e.P₀⁻¹ := by
        rw [← nonsing_inv_mul_cancel_left _ (ad e.H₀.L ℂ _) u, m.hm, pi, mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
      rw [hConjMap, torusMatrix_map, mul_assoc, this, ← mul_assoc, mul_assoc e.P₀, FiniteGrowthAlgebra.SecondAuxIndex.torusElement_isHomogeneous, ← mul_assoc, m.hm]
      simp only [mul_assoc, mulVec_mulVec])
    (by rw [hConjMap, hConjMap, mul_assoc, mul_assoc e.P₀ _ e.P₀⁻¹, nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc, mul_assoc e.P₀,
      ← Matrix.map_mul, FiniteGrowthAlgebra.SecondAuxIndex.torusElement_mul_inv, Matrix.map_one _ (map_zero _) (map_one _), mul_one, mul_nonsing_inv _ u])
    (fun σ => by
      rw [hConjMap]
      refine conj_root_vector_eq_smul u σ.toRingHom ?_
      rw [torusElement2, diagonal_map (map_zero _), diagonal_map (map_zero _)]
      exact mul_diagonal_comm_iff.2 fun i j q => by rw [exists_shift σ i j q]; exact v2 σ _)
    (by
      have := (m.isActiveSlot (e.P₀⁻¹ *ᵥ permutationTags D.y₀)).1 (by
        rw [pi]; exact L.mem_rationalSpan_iff_forall_functional.2 fun φ => L.mem_real_span_iff_rho_add_central.1 m.hundred_le_lam.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ))
      rw [hConjMap, torusMatrix_map, ← mulVec_mulVec, ← mulVec_mulVec]
      refine (congrArg _ (funext fun i => ?_)).trans (pi _)
      rw [torusElement2, mulVec_diagonal]
      by_cases b : e.H₀.wt i = 0
      · rw [b, FiniteGrowthAlgebra.SecondAuxIndex.selectCoordinateBlock_zero, Units.val_one, one_mul]
      · rw [this i b, mul_zero])
    fun i j => ⟨(e.ι _).2, (e.ι _).2⟩
  exact ⟨θ, v, t2, hThetaSpec, by rw [t1, hConjMap, nonsing_inv_mul_cancel_right _ _ u]; rfl, fun k => FiniteGrowthAlgebra.SecondAuxIndex.unitPow_single v k ▸ v1 _,
    fun x => ⟨(pow_dvd_pow _ k.le_succ).trans (v3 x).1, fun b => (v3 x).2 fun σ => b σ _ (exists_shift σ)⟩⟩
theorem frobenius_fixes_monomial {φ : A →+* A} {u : Fin l → Aˣ} (h : ∀ k, φ (u k) = u k) (w) : φ (selectCoordinateBlock u w) = selectCoordinateBlock u w :=
  congrArg Units.val (FiniteGrowthAlgebra.SecondAuxIndex.selectCoordinateBlock_mem (S := (Units.map φ.toMonoidHom).eqLocus (.id _)) (fun k => Units.ext (h k)) w)
theorem isUnit_pow_sub_of_small_exponent {V : ValuationSubring ℂ} {ι : A →+* V} (h : PadicValuationEmbedding p ι) {z : Aˣ} (e : z.1 = 2) {a b : ℤ} (d : a - b ≠ 0)
    (o : 2 ^ (a - b).natAbs < p) : IsUnit ((z ^ a).1 - (z ^ b).1) := by
  wlog g : b ≤ a generalizing a b
  · exact IsUnit.sub_iff.1 (this (a := b) (b := a) (by omega) (by rwa [← Int.natAbs_neg, neg_sub]) (by omega))
  obtain ⟨r, rfl⟩ := Int.le.dest g
  rw [add_sub_cancel_left] at d o
  rw [_root_.zpow_add, Units.val_mul, ← mul_sub_one, zpow_natCast, Units.val_pow_eq_pow_val, e]
  have : (1 : ℤ) < 2 ^ r := one_lt_pow₀ one_lt_two (by omega)
  have o : (2 : ℤ) ^ r < p := by exact_mod_cast o
  exact (Units.isUnit _).mul (by simpa using h.int (m := 2 ^ r - 1) fun t => by have := Int.le_of_dvd (by omega) t; omega)

theorem theta_ratio_statement : GaloisTorusImplication := fun w hFinMod hProd5 D C g s => by
  obtain ⟨c, c0, hProd5⟩ := hProd5 D C g s
  have m := hFinMod D C g
  obtain ⟨ν₁, h₁⟩ := FiniteGrowthAlgebra.gen (fun s : {s : Fin g.s.N × Fin g.s.N // g.H.wt s.1 ≠ g.H.wt s.2} => g.H.wt s.1.1 - g.H.wt s.1.2)
    fun s => sub_ne_zero.2 s.2
  refine ⟨c + ∑ s : Fin g.s.N × Fin g.s.N, 2 ^ (g.H.wt s.1 ⬝ᵥ ν₁ - g.H.wt s.2 ⬝ᵥ ν₁).natAbs + 2, by omega, fun p _ e eg o F hFBound => ?_⟩
  replace hProd5 := hProd5 p e eg (by omega)
  subst eg
  change termModel D e.𝔱 e.H₀ e.P₀ at m
  have u := (isUnit_iff_isUnit_det _).1 m.un
  have h := supportFiltration w e.toLoc
  have cm : ∀ {r s t : ℕ} (a : Matrix (Fin r) (Fin s) e.W) (b : Matrix (Fin s) (Fin t) e.W), netParams e (a * b) = netParams e a * netParams e b :=
    fun a b => Matrix.map_mul (f := embedding6 e.toLoc)
  have q : IsCompatibleProjection e.H e.H₀ (netParams e F * e.P₀) := ⟨e.hH.1, m.σ, fun x => by
    rw [Matrix.mul_assoc, m.hm, ← Matrix.mul_assoc, hFBound.fr.1.2.1, e.hH.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y => by
      obtain ⟨S, a, -⟩ := hFBound.sec
      exact ⟨(e.P₀⁻¹ * netParams e S) *ᵥ y, by
        rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, ← cm, a]
        exact (congrArg (· *ᵥ y) (Matrix.map_one _ (map_zero (embedding6 e.toLoc)) (map_one _))).trans (one_mulVec y)⟩, fun x b => by
      rw [← mulVec_mulVec]
      refine (Submodule.span_le (p := (zeroWeightSpace e.H).comap (netParams e F).mulVecLin)).2 ?_
        (L.mem_span_iff_functionals.2 (L.mem_rationalSpan_iff_forall_functional.1 ((m.isActiveSlot x).2 b)) : e.P₀ *ᵥ x ∈ _)
      rintro _ ⟨a, b, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun i => (Complex.ofReal_ratCast (a i)).symm : _ = permutationTags (countable_algebraicClosure_rat a)) (hFBound.fr.2.2 a b)⟩
  obtain ⟨V, exists_shift⟩ := q.exists_shift
  have one : ∀ k ν (z : e.Wˣ), e.frobeniusOnValuationRing z = z → ∃ θ v, (∀ k, e.frobeniusOnValuationRing (v k).1 = v k) ∧ SubmoduleModel D p θ ∧ translateWitt θ D.y₀ = D.y₀ ∧
      netParams e F * ratMatrixToComplex θ = netParams e (torusElement2 e.H v * F) ∧ ∀ i, (p : e.W) ^ k ∣ (selectCoordinateBlock v (e.H.wt i)).1 - (z ^ (e.H.wt i ⬝ᵥ ν)).1 := fun k ν z f => by
    obtain ⟨ν, rfl, -⟩ := q.lift exists_shift ν
    obtain ⟨θ, v, a1, a2, a3, hMulLeftLe, ack_iterate_bound⟩ := hProd5 ν z k f
    refine ⟨θ, fun k => selectCoordinateBlock v (V k), fun k => frobenius_fixes_monomial hMulLeftLe _, a1, a2, ?_, fun i => by rw [select_block_comp, dotProduct_mulVec]; exact (ack_iterate_bound _).1⟩
    rw [← mul_nonsing_inv_cancel_right _ (ratMatrixToComplex θ) u, a3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cm]
    rw [show netParams e (torusElement2 e.H₀ v) = _ from torusMatrix_map (embedding6 e.toLoc) v, show netParams e (torusElement2 e.H fun k => selectCoordinateBlock v (V k)) = _ from torusMatrix_map (embedding6 e.toLoc) _,
      exists_shift.torusElement2, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
    simp only [selectCoordinateBlock, map_prod, map_zpow]
  have hMemSubgroup : ∀ v, (∀ k, e.frobeniusOnValuationRing (v k).1 = v k) → torusElement2 e.H v ∈ frobeniusFixedTorus e := fun v f => ⟨FiniteGrowthAlgebra.SecondAuxIndex.mem_torus_iff.2 ⟨v, fun _ => ⟨trivial, trivial⟩, rfl⟩,
    (torusMatrix_map _ v).trans (congrArg _ (funext fun k => Units.ext (f k)))⟩
  refine ⟨fun k t ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := FiniteGrowthAlgebra.SecondAuxIndex.mem_torus_iff.1 a
    rw [← Finset.univ_prod_mulSingle v]
    refine Finset.prod_induction _ (fun v => ∃ θ, ∃ t' ∈ frobeniusFixedTorus e, SubmoduleModel D p θ ∧ translateWitt θ D.y₀ = D.y₀ ∧ netParams e F * ratMatrixToComplex θ = netParams e (t' * F) ∧
      tailComplementSum p k t' (torusElement2 e.H v)) (fun v v' ⟨θ, t, a1, ⟨d, a2, a3⟩, hMulLeftLe, ack_iterate_bound, hIterAckFourLe⟩ ⟨θ', t', b1, ⟨d', b2, hFirstIndexCard⟩, hCostLeSize, hFirstSizeLe, hFirstBound⟩ =>
        ⟨θ * θ', t * t', ⟨mul_mem a1.1 b1.1, by rw [Matrix.map_mul, a1.2, b1.2]⟩, ⟨_, a2.mul_left b2, K.isogeny_trans a3 hFirstIndexCard⟩,
          by rw [rational_action_mul, hCostLeSize, hMulLeftLe], by rw [K.rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, ack_iterate_bound, cm, Matrix.mul_assoc, hFirstSizeLe, ← cm, Matrix.mul_assoc],
          FiniteGrowthAlgebra.SecondAuxIndex.torusElement_mul v v' ▸ mul22 hIterAckFourLe hFirstBound⟩) ?_ fun r _ => ?_
    · obtain ⟨θ, v, a1, a2, a3, hMulLeftLe, ack_iterate_bound⟩ := one k 0 1 (map_one _)
      exact ⟨θ, _, hMemSubgroup v a1, a2, a3, hMulLeftLe, fun i j => by
        rw [torusElement2, torusElement2, diagonal_sub, diagonal_apply]
        exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (by simpa [selectCoordinateBlock] using ack_iterate_bound i), fun _ => zero_mem _⟩⟩
    obtain ⟨i, hi⟩ := e.hH.1.base.1 r
    obtain ⟨θ, v', a1, a2, a3, hMulLeftLe, ack_iterate_bound⟩ := one k (Pi.single r 1) (v r) (by
      simpa [torusElement2, hi, FiniteGrowthAlgebra.SecondAuxIndex.unitPow_single] using congrFun₂ b i i)
    exact ⟨θ, _, hMemSubgroup v' a1, a2, a3, hMulLeftLe, fun i j => by
      rw [show Pi.mulSingle r (v r) = fun k => v r ^ (Pi.single r 1 : _ → ℤ) k from funext fun k => by
        by_cases g : k = r <;> simp [g], torusElement2, torusElement2, diagonal_sub, diagonal_apply, FiniteGrowthAlgebra.SecondAuxIndex.selectCoordinateBlock_zpow]
      exact ite_mem.2 ⟨fun _ => Ideal.mem_span_singleton.2 (ack_iterate_bound i), fun _ => zero_mem _⟩⟩
  obtain ⟨z, hz⟩ : IsUnit (2 : e.W) := by simpa using h.int (m := 2) fun z => by have := Int.le_of_dvd two_pos z; omega
  obtain ⟨θ, v, a1, a2, a3, hMulLeftLe, ack_iterate_bound⟩ := one 1 ν₁ z (by rw [hz, map_ofNat])
  refine ⟨θ, fun i => selectCoordinateBlock v (e.H.wt i), ⟨a2, a3, hFBound.fr.1, hMulLeftLe.trans (cm _ _), fun i j b => h.scaleParameter fun t => (h.mem _).1 ?_
    ((isUnit_pow_sub_of_small_exponent h hz (sub_dotProduct _ _ ν₁ ▸ h₁ ⟨(i, j), b⟩) ?_).map _), fun i b => by simp [b, FiniteGrowthAlgebra.SecondAuxIndex.selectCoordinateBlock_zero],
    fun i => ⟨i, frobenius_fixes_monomial a1 _, rfl⟩⟩, fun i => frobenius_fixes_monomial a1 _⟩
  · convert t.sub (pow_one (p : e.W) ▸ (ack_iterate_bound i).sub (ack_iterate_bound j)) using 1; ring
  · exact (Finset.single_le_sum (f := fun s : Fin e.s.N × Fin e.s.N => 2 ^ (e.H.wt s.1 ⬝ᵥ ν₁ - e.H.wt s.2 ⬝ᵥ ν₁).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))).trans_lt ((Nat.le_add_left _ c).trans_lt ((Nat.le_add_right _ 2).trans_lt o))

end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
