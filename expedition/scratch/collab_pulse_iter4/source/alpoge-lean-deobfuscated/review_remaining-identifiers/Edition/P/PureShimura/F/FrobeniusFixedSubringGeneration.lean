/- Reading edition
Studies local rings with Frobenius lifts and their fixed subrings, descending fixed group
elements and showing a submonoid containing enough root elements equals the full
congruence group.
-/

import P.PureShimura.R.RankOneGenerationAndTwoByTwoModels
import P.PureShimura.C.CoweightTaggingOfGroupElements
import P.PureShimura.P.PrimePowerCongruenceLifting
import P.PureShimura.T.TwistedConjugationModuloIdeals
import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : AuxVar2 l}

theorem root_element_mem_of_eigen {F : Type} [Field F] [Finite F] (hCharOk : sl2GenerationProperty F) {u : Fˣ} (hu : 16 < orderOf u) (γ : IsGoodRing H F) (δ : AdmissibleRing H F) {k : Type} [Field k] (χ : F →+* k)
    {S : Submonoid (SquareMatrix n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (hi : H.wt i ≠ 0) {π : SquareMatrix n k} (pc : ∀ y, Commute π (ad H.L k y))
    (pi : π *ᵥ Pi.single i 1 = Pi.single i 1) {IsAdapted : Set (Fin n)} (hKillInside : ∀ b ∈ IsAdapted, π *ᵥ Pi.single b 1 = 0)
    (hFixOutside4 : ∀ b, H.wt b ≠ 0 → b ∉ IsAdapted → π *ᵥ Pi.single b 1 = Pi.single b 1) {g} (hg : g ∈ S)
    (cm : ∀ ν u, H.wt i ⬝ᵥ ν = 0 → (∀ b ∈ IsAdapted, H.wt b ⬝ᵥ ν = 0) → g * H.scale2 ν u = H.scale2 ν u * g)
    {v : Vec2 n k} {z : k} (v0 : v ≠ 0) (hPNonunit : π *ᵥ v = v) (hWitness : χ.mapMatrix g *ᵥ v = z • v) (hz : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  classical
  have γ' := γ.map χ
  have pa : ∀ y, ad H.L k (π *ᵥ y) = π * ad H.L k y := fun y => Matrix.ext_of_mulVec_single fun b => by
    rw [ad_mul_vec_antisymm, mulVec_mulVec, ← (pc _).eq, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm y, mulVec_neg]
  have z0 : ∀ {a a' m ν}, LocalPowers H a a' m ν → π *ᵥ Pi.single a 1 = Pi.single a 1 → ∀ b ∈ IsAdapted, H.wt b ⬝ᵥ ν = 0 := fun {a a' m ν} c e b f => by
    obtain ⟨q, hq, hqSpec⟩ := γ'.basisThreePointLimit (γ'.coordStepRel_spec c)
    have e1 := pa (Pi.single a 1)
    have e2 := c.minimalBreakpoints γ'.toTaggedIndex hq (single_mem_weightSpace2 b)
    rw [e] at e1
    rw [e1, mulVec_mulVec, mul_assoc, ((pc _).mul_right (pc _)).eq, (pc _).eq, ← mulVec_mulVec, ← mulVec_mulVec _ _ π, hKillInside b f, mulVec_zero, mulVec_zero,
      mulVec_zero, zero_add] at e2
    exact by_contra fun t => ((SecondAuxIndex.small γ'.toTaggedIndex t (by have := c.rowSchedule b; omega) (by have := c.rowSchedule b; omega)).mul hqSpec).ne_zero (by simpa using congrFun e2 b)
  obtain ⟨j, m, ν, c⟩ := γ.standard_statement.exists_sl2_data hi
  have pj := hFixOutside4 j c.wt_ne_zero_right fun f => by have := z0 c pi j f; have := c.hSum8; omega
  let A := AddSubgroup.zmultiples (H.wt i)
  have hA : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ A ↔ a = i ∨ a = j) := fun a f => ⟨fun ⟨s, e⟩ => by
    have := c.rowSchedule a
    rw [← e, smul_dotProduct, c.two, smul_eq_mul] at this
    obtain rfl | rfl | rfl : s = 1 ∨ s = -1 ∨ s = 0 := by omega
    exacts [.inl (H.one _ _ (by simp [← e]) f), .inr (H.one _ _ (by simp [← e, c.neg2]) f), (f (by simp [← e])).elim],
    by rintro (rfl | rfl); exacts [AddSubgroup.mem_zmultiples _, c.neg2 ▸ neg_mem (AddSubgroup.mem_zmultiples _)]⟩
  let B := U H (⊤ : Subring F) (H.wt '' IsAdapted)
  have bi : ∀ {P : SquareMatrix n F → Prop}, P 1 → (∀ b ∈ IsAdapted, ∀ s, P (x H b s)) → (∀ a b, P a → P b → P (a * b)) → ∀ y ∈ B, P y :=
    fun a b d y => SecondAuxIndex.unipotent_induction a (fun e f ⟨q, r, s⟩ t _ => b e (H.one _ _ s.symm f ▸ r) t) d
  have hNormalizes : ∀ a ∈ G H A ⊤, ∀ y ∈ B, ∃ y' ∈ B, y * a = a * y' := fun a => SecondAuxIndex.G_induction (P := fun a => ∀ y ∈ B, ∃ y' ∈ B, y * a = a * y')
    (fun u _ y f => (SecondAuxIndex.torus_mul_unipotent_eq (SecondAuxIndex.torusElement_mem_torus u⁻¹) f).imp fun y' e => ⟨e.1, by
      rw [← one_mul y, ← SecondAuxIndex.torusElement_mul_inv (H := H) u, mul_assoc _ _ y, e.2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (SecondAuxIndex.torusElement_mul_inv u), mul_one]⟩)
    (fun a f e s _ y t => ⟨y, t, bi (P := fun y => Commute y (x H a s)) (Commute.one_left _) (fun b q r => by
      have e1 := pa (Pi.single a 1)
      have e2 := pa (Pi.single b 1)
      rw [show π *ᵥ Pi.single a 1 = Pi.single a 1 from ((hA a f).1 e).elim (fun t => t ▸ pi) fun t => t ▸ pj] at e1
      rw [hKillInside b q, ad_zero] at e2
      have : Commute (ad H.L k (Pi.single b 1)) (ad H.L k (Pi.single a 1)) := by
        rw [Commute, SemiconjBy, e1, ← mul_assoc, ← (pc _).eq, ← e2, (pc _).eq, mul_assoc, ← e2, mul_zero, zero_mul]
      have := ((Commute.one_right _).add_right (this.smul_right (χ s))).add_right ((this.pow_right 2).smul_right (Ring.inverse 2 * χ s ^ 2))
      refine map_injective χ.injective (show χ.mapMatrix _ = χ.mapMatrix _ from ?_)
      rw [map_mul, map_mul, mapMatrix_root _ γ.two, mapMatrix_root _ γ.two]
      exact ((Commute.one_left _).add_left (this.smul_left _)).add_left ((this.pow_left 2).smul_left _)) (fun _ _ => Commute.mul_left) y t⟩)
    fun a b p q y f => let ⟨s, s1, s2⟩ := p y f; let ⟨t, t1, t2⟩ := q s s1; ⟨t, t1, by rw [← mul_assoc, s2, mul_assoc, t2, mul_assoc]⟩
  have hMulRearrange : ∀ {a b s t}, b ∈ G H A ⊤ → s ∈ B → t ∈ B → ∃ r ∈ B, a * s * (b * t) = a * b * r := fun {a b s t} b1 s1 t1 =>
    let ⟨r, r1, r2⟩ := hNormalizes _ b1 s s1; ⟨_, mul_mem r1 t1, by rw [mul_assoc, ← mul_assoc s, r2]; simp only [mul_assoc]⟩
  have topEquiv2 := (Subring.topEquiv (R := F)).symm
  have := topEquiv2.isLocalRing
  obtain ⟨Λ', l1, hWeightMem10⟩ : ∃ Λ', g ∈ G H Λ' ⊤ ∧ ∀ b ∈ Finset.univ, H.wt b ≠ 0 → H.wt b ∈ Λ' → b ∈ IsAdapted ∨ b = i ∨ b = j := by
    generalize (Finset.univ : Finset (Fin n)) = s
    refine Finset.induction_on s ⟨Λ, h1 hg, by simp⟩ fun b s _ ⟨Λ', l1, hWeightMem10⟩ => ?_
    by_cases f : H.wt b ≠ 0 → b ∈ IsAdapted
    · exact ⟨Λ', l1, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun a _ => .inl (f a), hWeightMem10⟩⟩
    obtain ⟨f1, f2⟩ := Classical.not_imp.1 f
    obtain ⟨_, _, η, d⟩ := γ.standard_statement.exists_sl2_data f1
    have dt : ∀ a, H.wt a ⬝ᵥ ((2 : ℤ) • η - (H.wt i ⬝ᵥ η) • ν) = 2 * H.wt a ⬝ᵥ η - H.wt i ⬝ᵥ η * H.wt a ⬝ᵥ ν := fun a => by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    obtain ⟨d1, d2⟩ := d.rowSchedule i
    refine ⟨_, ChevalleyLocal.mem_levi_of_block_diagonal (ν := (2 : ℤ) • η - (H.wt i ⬝ᵥ η) • ν) (γ.map topEquiv2.toRingHom) (δ.map topEquiv2.toRingHom) l1 fun q r t => by_contra fun o => t ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨fun _ t => .inr ?_, fun a q r t => hWeightMem10 a q r t.1⟩⟩
    · have := congrFun₂ (cm _ u (by rw [dt, c.two]; ring) fun a t => by rw [dt, z0 c pi a t, z0 d (hFixOutside4 b f1 f2) a t]; simp) q r
      rw [WeightedLieData.scale2, mul_diagonal, diagonal_mul, mul_comm] at this
      refine sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (orderOf_dvd_sub_iff_zpow_eq_zpow.2 (Units.ext (mul_right_cancel₀ o this)).symm) ?_)
      have := c.rowSchedule q; have := c.rowSchedule r; have := d.rowSchedule q; have := d.rowSchedule r
      rw [dt, dt]
      generalize H.wt i ⬝ᵥ η = e at *
      interval_cases e <;> omega
    · have t1 := (dt b).symm.trans (SecondAuxIndex.mem_kernel_lattice_iff.1 t).2
      have := c.rowSchedule b
      rw [d.two] at t1
      obtain ⟨e1, e2⟩ | ⟨e1, e2⟩ : H.wt b ⬝ᵥ ν = 2 ∧ H.wt i ⬝ᵥ η = 2 ∨ H.wt b ⬝ᵥ ν = -2 ∧ H.wt i ⬝ᵥ η = -2 := by
        generalize H.wt i ⬝ᵥ η = e at *
        interval_cases e <;> omega
      exacts [.inl (γ.standard_statement.eq_of_mutual_pairing_two c d e1 e2), .inr (γ.standard_statement.eq_of_mutual_pairing_two c.symm d (by simp [e1]) (by simp [c.neg2, e2]))]
  obtain ⟨g, a1, y, hyMem, rfl⟩ := SecondAuxIndex.G_induction (P := fun g => ∃ a ∈ G H A ⊤, ∃ y ∈ B, g = a * y)
    (fun t _ => ⟨_, T_le_G (SecondAuxIndex.torusElement_mem_torus t), 1, one_mem _, (mul_one _).symm⟩)
    (fun b q r s _ => (hWeightMem10 b (Finset.mem_univ b) q r).elim (fun f => ⟨1, one_mem _, _, rootElt_mem_U q (Set.mem_image_of_mem _ f) trivial, (one_mul _).symm⟩)
      fun f => ⟨_, rootElt_mem_G q ((hA b q).2 f) trivial, 1, one_mem _, (mul_one _).symm⟩)
    (by rintro _ _ ⟨a, a1, s, s1, rfl⟩ ⟨b, b1, t, t1, rfl⟩; exact ⟨_, mul_mem a1 b1, hMulRearrange b1 s1 t1⟩) l1
  obtain ⟨w, hw⟩ := γ.two
  rw [map_mul, ← mulVec_mulVec, bi (P := fun y => χ.mapMatrix y *ᵥ v = v) (by rw [map_one, one_mulVec]) (fun b q s => by
    have : ad H.L k (Pi.single b 1) *ᵥ v = 0 := by rw [← hPNonunit, mulVec_mulVec, ← (pc _).eq, ← pa, hKillInside b q, ad_zero, zero_mulVec]
    rw [mapMatrix_root _ γ.two]
    simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero, one_mulVec])
    (fun a b p q => by rw [map_mul, ← mulVec_mulVec, q, p]) y hyMem] at hWitness
  obtain ⟨-, r, r1, s1⟩ := root_mem_of_nonsquare_eigenvalue γ δ c hA hCharOk (S := ⟨⟨{a | a ∈ G H A ⊤ ∧ ∃ y ∈ B, a * y ∈ S}, fun {a b} ⟨a1, s, s1, s2⟩ ⟨b1, t, t1, t2⟩ =>
      let ⟨r, r1, r2⟩ := hMulRearrange (a := a) b1 s1 t1; ⟨mul_mem a1 b1, r, r1, r2 ▸ mul_mem s2 t2⟩⟩, one_mem _, 1, one_mem _, mul_mem (one_mem S) (one_mem S)⟩)
    (fun _ a => a.1) (fun t a => ⟨T_le_G a, 1, one_mem _, mul_mem (h2 a) (one_mem S)⟩) χ ⟨a1, y, hyMem, hg⟩ v0 hWitness hz (a / 3)
  obtain ⟨r', -, hrPrimeMem, -⟩ := γ.exists_inv_mem r1
  have e := SecondAuxIndex.mul_inv_pair (SecondAuxIndex.root_mul_neg γ.toTaggedIndex hi (a / 3)) hrPrimeMem
  have := mul_mem (mul_mem (mul_mem (h2 (SecondAuxIndex.torusElt_mem_torus2 ν w)) s1) (h2 (SecondAuxIndex.torusElt_mem_torus2 (-ν) w))) (inv_mem_of_finite_submonoid s1 e (mul_eq_one_comm.1 e))
  rwa [← mul_assoc (H.scale2 ν w), torusElt_mul_rootElt, mul_assoc _ _ r,
    (bi (P := Commute (H.scale2 ν w)) (Commute.one_right _) (fun b q s => by
      rw [Commute, SemiconjBy, torusElt_mul_rootElt, z0 c pi b q, _root_.zpow_zero, Units.val_one, one_mul]) (fun _ _ => Commute.mul_right) r r1).eq,
    mul_assoc (x H i _), mul_assoc r, SecondAuxIndex.tensorPow_mul_neg, mul_one, mul_assoc, ← mul_assoc r, hrPrimeMem, one_mul, γ.root_mul_root hi, c.two, zpow_ofNat, Units.val_pow_eq_pow_val, hw,
    show (2 : F) ^ 2 * (a / 3) + -(a / 3) = a by have := γ.three.ne_zero; field_simp; ring] at this

structure FrobeniusLiftDatum (p : ℕ) {W : Type} [CommRing W] [IsLocalRing W] (σ : W →+* W) : Prop where
  hp : p.Prime
  reg : IsRegular (p : W)
  max : maximalIdeal W = .span {(p : W)}
  fr : LatticeModel.Lift p σ
theorem frobeniusLiftDatum_of_loc (fiberWitnesses : LatticeModel.boundedFiberWitnesses) {p} (e : LatticeModel.Loc p) : FrobeniusLiftDatum p e.frobeniusOnValuationRing :=
  let ⟨⟨_, _, a⟩, b, _, c, _⟩ := fiberWitnesses.2 p e
  ⟨e.v.hp.1, b.1, a.trans (congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (by simp)))), c⟩
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
instance isLocalHom_fixedSubring_subtype : IsLocalHom (σ.eqLocus (.id W)).subtype := ⟨fun a h => let ⟨b, e⟩ := h.exists_right_inv
  IsUnit.of_mul_eq_one ⟨b, h.mul_left_cancel ((congrArg (· * σ b) a.2.symm).trans (by rw [← map_mul]; exact (congrArg σ e).trans ((map_one σ).trans e.symm)))⟩
    (Subtype.ext e)⟩
instance : IsLocalRing (σ.eqLocus (.id W)) := (σ.eqLocus (.id W)).subtype.domain_isLocalRing
theorem FrobeniusLiftDatum.upper_companion (w : FrobeniusLiftDatum p σ) {a : W} : residue W a = 0 ↔ (p : W) ∣ a := by rw [residue_eq_zero_iff, w.max, Ideal.mem_span_singleton]
theorem FrobeniusLiftDatum.branchSelector (w : FrobeniusLiftDatum p σ) {c : ℕ} (h : c < p) : IsUnit (c.factorial : σ.eqLocus (.id W)) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField W) (w.hp.coprime_factorial_of_lt h)
  refine isUnit_of_map_unit ((residue W).comp (Subring.subtype _)) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue W) p, w.upper_companion.2 dvd_rfl, mul_zero, zero_add, ← map_natCast ((residue W).comp (σ.eqLocus (.id W)).subtype)] at e
theorem FrobeniusLiftDatum.pow_dvd_of_pow_dvd_val (w : FrobeniusLiftDatum p σ) (j : ℕ) {a : σ.eqLocus (.id W)} (h : (p : W) ^ j ∣ a.1) : (p : σ.eqLocus (.id W)) ^ j ∣ a :=
  let ⟨b, e⟩ := h; ⟨⟨b, (w.reg.pow j).left (by simpa [e] using (a.2 : σ a = a))⟩, Subtype.ext (by simpa using e)⟩
theorem FrobeniusLiftDatum.exists_residue_compatible_zmod [Fact p.Prime] (w : FrobeniusLiftDatum p σ) : ∃ (ψ : σ.eqLocus (.id W) →+* ZMod p) (χ : ZMod p →+* ResidueField W),
    χ.comp ψ = (residue W).comp (Subring.subtype _) := by
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue W) p).symm.trans (w.upper_companion.2 dvd_rfl))
  let χ := ZMod.castHom (dvd_refl p) (ResidueField W)
  let e := RingEquiv.ofBijective χ.rangeRestrict ⟨fun _ _ h => χ.injective (congrArg Subtype.val h), χ.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (((residue W).comp (Subring.subtype _)).codRestrict _ fun a => (bot_le : ⊥ ≤ χ.fieldRange)
    ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (by
      rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub]
      have := w.fr a
      rw [show σ a = a from a.2] at this
      exact w.upper_companion.2 (Ideal.mem_span_singleton.1 this)))), χ,
    RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem exists_fixed_preimage (γ : IsGoodRing H (σ.eqLocus (.id W))) (δ : AdmissibleRing H (σ.eqLocus (.id W))) {g : SquareMatrix n W} (hg : g ∈ G H Λ ⊤) (e : g.map σ = g) :
    ∃ g₀ ∈ G H Λ ⊤, (σ.eqLocus (.id W)).subtype.mapMatrix g₀ = g := by
  have γ' := γ.map (Subring.subtype _)
  obtain ⟨g, rfl⟩ : ∃ g₀, (σ.eqLocus (.id W)).subtype.mapMatrix g₀ = g := ⟨of fun a b => ⟨g a b, congrFun₂ e a b⟩, rfl⟩
  obtain ⟨g', e'⟩ := ((isUnit_iff_isUnit_det g).2 (isUnit_of_map_unit (Subring.subtype _) _ (by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 (γ'.mem_lieAut_of_mem_G hg).1))).exists_right_inv
  have s := mem_rootSpace_of_injective _ (Subring.subtype_injective _) (γ'.G_le_heightSubmodule hg).2
  exact ⟨g, γ.lift δ (residue _) residue_surjective (SecondAuxIndex.homogeneous_of_subtype_map (γ'.G_le_heightSubmodule hg).1) e' s (inverse_mem_graded e' s)
    (ChevalleyLocal.mem_of_map_mem ⟨γ.map (residue _), δ.map (residue _)⟩ (ResidueField.map (Subring.subtype _)) (map_mem_group (residue W) γ'.two hg)), rfl⟩
theorem map_mem_vanishesOnScalings (γ : IsGoodRing H (σ.eqLocus (.id W))) {μ g} (hg : g ∈ G H (hPrimeCase ⊤ μ) ⊤) : (σ.eqLocus (.id W)).subtype.mapMatrix g ∈ FrobeniusChartsAndTransfer.frobeniusFixedGroup H μ σ :=
  ⟨map_mem_group _ γ.two hg, Matrix.ext fun a b => (g a b).2⟩
theorem eq_of_generating_elements [IsDomain W] (w : FrobeniusLiftDatum p σ) (hp : 17 < p) (γ : IsGoodRing H (σ.eqLocus (.id W))) (δ : AdmissibleRing H (σ.eqLocus (.id W))) {μ k} {S : Submonoid (SquareMatrix n W)}
    (h1 : ↑S ⊆ FrobeniusChartsAndTransfer.frobeniusFixedGroup H μ σ) (h2 : ∀ g ∈ FrobeniusChartsAndTransfer.frobeniusFixedGroup H μ σ, FrobeniusChartsAndTransfer.tailComplementSum p k g 1 ∨ g ∈ T H ⊤ → g ∈ S) (h3 : ∀ i, H.wt i ≠ 0 → H.wt i ⬝ᵥ μ = 0 → ∃ h ∈ S, ∃ π,
      FrobeniusChartsAndTransfer.RestIndex H π i ∧ (∀ ν (u : Wˣ), FrobeniusChartsAndTransfer.IsKernelWeight H π i ν → σ u = u → FrobeniusChartsAndTransfer.tailComplementSum p 1 (h * H.scale2 ν u) (H.scale2 ν u * h)) ∧ ∃ (x : W) (v : _),
        IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : W) ∣ (h *ᵥ v - x • v) j) : ↑S = FrobeniusChartsAndTransfer.frobeniusFixedGroup H μ σ := by
  have := Fact.mk w.hp
  obtain ⟨ψ, χ, q⟩ := w.exists_residue_compatible_zmod
  let ι := (σ.eqLocus (.id W)).subtype
  have hMapInj : Function.Injective (ι.mapMatrix (m := Fin n)) := map_injective (Subring.subtype_injective _)
  have hPsiZeroIff : ∀ a, ψ a = 0 ↔ (p : W) ∣ ι a := fun a => by rw [← w.upper_companion, ← map_eq_zero χ]; exact Eq.congr_left (RingHom.congr_fun q a)
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have sj := ZMod.ringHom_surjective ψ
  have : IsLocalHom ψ := IsLocalHom.of_surjective ψ sj
  have s1 : S.comap ι.mapMatrix ≤ G H (hPrimeCase ⊤ μ) ⊤ := fun g a => let ⟨_, b, d⟩ := exists_fixed_preimage γ δ (h1 a).1 (h1 a).2; hMapInj d ▸ b
  have s2 : T H ⊤ ≤ S.comap ι.mapMatrix := fun g a => h2 _ (map_mem_vanishesOnScalings γ (T_le_G a)) (.inr (map_mem_torus ι a))
  have hMapLe := (torus_le_map ψ sj).trans (Submonoid.monotone_map s2)
  have hGLe : G H (hPrimeCase ⊤ μ) ⊤ ≤ (S.comap ι.mapMatrix).map ψ.mapMatrix := sup_le hMapLe (unipotentSubmonoid_le fun i hi b a _ => by
    obtain ⟨h, a1, π, ⟨p1, p2, hSumZero⟩, a2, z, v, hZSpec, ⟨t, hTopGram⟩, hRatioBound, hDerivFourth⟩ := h3 i hi b.2
    obtain ⟨h, -, rfl⟩ := exists_fixed_preimage γ δ (h1 a1).1 (h1 a1).2
    have sg : ∀ b, (residue W).mapMatrix π *ᵥ Pi.single b 1 = residue W ∘ (π *ᵥ Pi.single b 1) := fun b => by ext; simp
    have hResidueSingle : ∀ b : Fin n, residue W ∘ Pi.single b 1 = Pi.single b 1 := fun b => by ext; simp [Pi.single_apply, apply_ite (residue W)]
    refine root_element_mem_of_eigen (SourceHypotheses.diagonal_and_irreducible_generate_gl2 p (by omega)) (by rw [hu, Nat.card_eq_fintype_card, ZMod.card_units]; omega) (γ.map ψ) (δ.map ψ) χ (by rintro _ ⟨g, a, rfl⟩; exact map_mem_group ψ γ.two (s1 a)) hMapLe hi (π := (residue W).mapMatrix π)
      (fun y => ?_) (by rw [sg, hSumZero, hResidueSingle]) (IsAdapted := {b | π *ᵥ Pi.single b 1 = 0}) (fun b f => by rw [sg, f]; ext; simp) (fun b f t => ?_) ⟨h, a1, rfl⟩
      (fun ν u f t => ?_) (v := residue W ∘ v) (z := residue W z) (fun f => (hTopGram.map (residue W)).ne_zero (congrFun f t)) (by rw [mapMatrix_mulVec_comp2, hRatioBound])
      (funext fun b => ?_) (fun ⟨y, f⟩ => (hZSpec.map (residue W)).ne_zero (by
        rw [map_sub, map_pow, pow_mul, ← f, ← map_pow, ZMod.pow_card_sub_one_eq_one y.ne_zero, map_one, map_one, sub_self])) a
    · obtain ⟨y, rfl⟩ := (residue_surjective (R := W)).comp_left y
      exact ad_map_ringHom (H := H) (residue W) y ▸ (p2 y).map (residue W).mapMatrix
    · obtain ⟨y, d, hd, -, -, d2⟩ := (γ.map ι).reg2
      have c1 := SecondAuxIndex.mapVector (g := π) (i := b) (j := b) fun r o => (d2 r b fun u => o (H.one _ _ u.symm f).symm).mul_right_eq_zero.1 (by
        have := congrFun₂ (p2 y).eq r b
        rw [hd, mul_diagonal, diagonal_mul] at this
        linear_combination -this)
      have c2 := congrFun (congrArg (π *ᵥ ·) c1) b
      simp only [mulVec_mulVec, p1, mulVec_smul] at c2
      rw [sg, c1, mul_left_cancel₀ (a := π b b) (fun o => t (show _ = _ by rw [c1, o, zero_smul])) (show π b b * π b b = π b b * 1 by simpa using c2.symm),
        one_smul, hResidueSingle]
    · obtain ⟨u, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom ψ sj this u
      have := a2 ν (Units.map (ι : σ.eqLocus (.id W) →* W) u) ⟨f, t⟩ u.1.2
      rw [← mapMatrix_tensorPow, ← map_mul, ← map_mul] at this
      refine (mapMatrix_tensorPow ψ ν u ▸ sub_eq_zero.1 ?_ : ψ.mapMatrix h * H.scale2 ν (Units.map (ψ : σ.eqLocus (.id W) →* ZMod p) u) = H.scale2 ν (Units.map (ψ : σ.eqLocus (.id W) →* ZMod p) u) * ψ.mapMatrix h)
      rw [← map_mul, ← map_mul, ← map_sub]
      exact Matrix.ext fun r o => (hPsiZeroIff _).2 (pow_one (p : W) ▸ Ideal.mem_span_singleton.1 (this r o))
    · rw [mul_supported, q, ← mul_supported ι, mapMatrix_mulVec_comp2]
      exact (sub_eq_zero.1 ((map_sub (residue W) _ _).symm.trans (w.upper_companion.2 (hDerivFourth b)))).trans (map_mul (residue W) z (v b)))
  have hCongrLift : ∀ j, ∀ g ∈ G H (hPrimeCase ⊤ μ) ⊤, ∃ s ∈ S.comap ι.mapMatrix, EntrywiseCongrMod (.span {(p : σ.eqLocus (.id W)) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => exact fun g a => let ⟨s, b, d⟩ := hGLe (map_mem_group ψ γ.two a); ⟨s, b, fun r o => Ideal.mem_span_singleton.2 (w.pow_dvd_of_pow_dvd_val 1 ((pow_one (p : W)).symm ▸
        (hPsiZeroIff _).1 ((map_sub ψ _ _).trans (sub_eq_zero.2 (congrFun₂ d r o).symm))))⟩
    | succ j ih => exact fun g => δ.height_condition_of_subgroup_vanishing (fun ν g => γ.bigCell_decomposition_of_unit_lead δ) w.hp (by omega) (fun u => (u.map ψ).ne_zero (by simp)) s1 s2 j ih
  refine h1.antisymm fun g a0 => ?_
  obtain ⟨g, a, rfl⟩ := exists_fixed_preimage γ δ a0.1 a0.2
  obtain ⟨s, b, d⟩ := hCongrLift k g a
  obtain ⟨s', b1, hTagCap, hSPrimeSpec⟩ := γ.G_le_units (s1 b)
  rw [← mul_one g, ← hSPrimeSpec, ← mul_assoc, map_mul]
  refine mul_mem (h2 _ (map_mem_vanishesOnScalings γ (mul_mem a b1)) (.inl fun r o => Ideal.mem_span_singleton.2 ?_)) b
  rw [← map_one ι.mapMatrix, ← map_sub]
  have := map_dvd ι ((pow_dvd_pow _ k.le_succ).trans (Ideal.mem_span_singleton.1
    (congrMod_iff_quotient_map_eq.2 (by rw [map_mul, congrMod_iff_quotient_map_eq.1 d, ← map_mul, hTagCap]) r o : (g * s' - 1) r o ∈ _)))
  rwa [map_pow, map_natCast] at this
theorem estimates_of_frobenius_lift (fiberWitnesses : LatticeModel.boundedFiberWitnesses) : FrobeniusChartsAndTransfer.SubmonoidGenerationCriterion := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.std_properties
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((frobeniusLiftDatum_of_loc fiberWitnesses e).branchSelector (by omega))
  exact eq_of_generating_elements (frobeniusLiftDatum_of_loc fiberWitnesses e) (by omega) γ δ

end PureShimura2.FiniteGrowthAlgebra
