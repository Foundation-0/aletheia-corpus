/- Reading edition
Sets up power series rings with small derivatives, monomial combinations of coordinates
and conditions on Frobenius-twisted coordinate differences. It shows how such valuation
data imply separation properties for twisted automorphisms.
-/

import P.PureShimura.G.GradedValuationAndCosetLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe
open MvPowerSeries IsLocalRing PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.Lattice3
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open SquareMatrix3 (IsoData)

theorem pderiv_map3 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : σ) (F : MvPowerSeries σ R) :
    pderiv i (map f F) = map f (pderiv i F) := MvPowerSeries.ext fun a => by simp [coeff_pderiv]
theorem prime_dvd_coeff_of_shifted_aeval_zero {σ k : Type} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p] (c : σ → k) (P : MvPolynomial σ ℤ)
    (h : MvPolynomial.aeval (fun b => (C (c b) + X b : MvPowerSeries σ k)) P = 0) (μ : σ →₀ ℕ) : (p : ℤ) ∣ P.coeff μ := by
  classical
  have := Fact.mk hp
  have := NoZeroDivisors.to_isDomain (MvPowerSeries σ k)
  let χ := MvPolynomial.eval₂Hom ((C (σ := σ)).comp (ZMod.castHom (dvd_refl p) k)) fun b => C (c b) + X b
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a]
      congr 2
      by_cases e : l = j <;> simp [χ, e]
  have := MvPolynomial.ext_iff.1 (eq_zero_of_pderiv_stable_prime (RingHom.ker χ) (RingHom.ker_isPrime χ) (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun (f := χ.comp (MvPolynomial.map _))
      (g := (MvPolynomial.aeval fun b => (C (c b) + X b : MvPowerSeries σ k)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) h)) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p j : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s s' : ℂˣ} {Φ Φ' : IsIntegralAutomorph T} {x : T.X} {I : LayeredIndex m} {τ : ExponentVector T}
theorem block_map_subtype_iff_residue_eq_zero {σ : Type} (F : MvPowerSeries σ V) : Condition V (map V.subtype F) ↔ map (residue V) F = 0 :=
  (small_iff_reduction_eq_zero ⟨_, F, rfl⟩).trans (by rw [residueReduction_map_subtype])
theorem integral_pderiv {σ : Type} {F : MvPowerSeries σ ℂ} (h : rescaleRange V F) (i : σ) : rescaleRange V (pderiv i F) := fun a => by
  rw [coeff_pderiv]; exact mul_mem (h _) (add_mem (natCast_mem _ _) (one_mem _))
theorem block_zero {σ : Type} : Condition V (0 : MvPowerSeries σ ℂ) := fun a => by simp
theorem block_C_of_valuation_lt_one {σ : Type} {c : ℂ} (h : V.valuation c < 1) : Condition V (C c : MvPowerSeries σ ℂ) := fun a => by
  classical
  rw [coeff_C]; split_ifs; exacts [h, by simp]
variable (V) in
def integralDerivationSubring (σ : Type) : Subring (MvPowerSeries σ ℂ) where
  carrier := {F | rescaleRange V F ∧ ∀ b, Condition V (pderiv b F)}
  mul_mem' a b := ⟨integral_mul3 a.1 b.1, fun i => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact small_add2 (by rw [mul_comm]; exact small_mul_integral (b.2 i) a.1) (by rw [mul_comm]; exact small_mul_integral (a.2 i) b.1)⟩
  one_mem' := ⟨integral_iff_mem.2 (one_mem _), fun i => by simpa using block_zero⟩
  add_mem' a b := ⟨fun i => add_mem (a.1 i) (b.1 i), fun i => by rw [map_add]; exact small_add2 (a.2 i) (b.2 i)⟩
  zero_mem' := ⟨integral_iff_mem.2 (zero_mem _), fun i => by simpa using block_zero⟩
  neg_mem' a := ⟨fun i => neg_mem (a.1 i), fun i => by simpa using small_sub block_zero (a.2 i)⟩
theorem C_mem_derivSubring {σ : Type} {c : ℂ} (h : c ∈ V) : C c ∈ integralDerivationSubring V σ := ⟨integral_C h, fun i => by simpa using block_zero⟩
theorem mem_derivSubring_of_small {σ : Type} {F : MvPowerSeries σ ℂ} (h : Condition V F) : F ∈ integralDerivationSubring V σ := ⟨integral_of_small h, fun i a => by
  rw [coeff_pderiv]; exact small (h _) (add_mem (natCast_mem _ _) (one_mem _))⟩
theorem pow_prime_mem_derivSubring {σ : Type} {F : MvPowerSeries σ ℂ} (l : V.valuation p < 1) (h : rescaleRange V F) : F ^ p ∈ integralDerivationSubring V σ :=
  ⟨integral_iff_mem.2 (pow_mem (integral_iff_mem.1 h) p), fun i => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← map_natCast C]
    exact small_mul_integral (block_C_of_valuation_lt_one l) (integral_mul3 (integral_iff_mem.2 (pow_mem (integral_iff_mem.1 h) _)) (integral_pderiv h i))⟩
theorem valuation_prime_lt_one3 (G : TaggedIndex m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.exists_poly_derivation_extends.1
theorem valuation_eval_first_coord_eq_one (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ) : V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨a, -, u⟩ := c.2.1
  have e := m.ev_mem_of_coords_mem (K := ⊤) c.1.1
  simp only [logHeight2, map_mul (T.ev x)] at u
  exact (valuation_eq_one_of_mul_eq_one5 (c.1.1 _) (e _ (jacobian_mem_coordAlgebra G I)) (valuation_eq_one_of_mul_eq_one5 (e _ (m.monomial_mem2 V a)) (mul_mem (c.1.1 _) (e _ (jacobian_mem_coordAlgebra G I))) u).2).1
def mixedMonomial (I : LayeredIndex m) (a : Fin T.n → Fin p) : T.R := ∏ b, m.z (I 0) ^ (p - a b) * m.z (I b.succ) ^ (a b).1
theorem monomial_combination_mem_and_degree (a : Fin T.n → Fin p) : mixedMonomial I a ∈ m.A V ⊤ ∧ T.extendedDegree (∑ _ : Fin T.n, p) (mixedMonomial I a) :=
  ⟨prod_mem fun _ _ => mul_mem (pow_mem (m.z_mem2 V _) _) (pow_mem (m.z_mem2 V _) _), isHomogeneous_prod2 _ fun b _ => by
    simpa using degree_mul4 (isHomogeneous_coord_pow (I 0) (p - a b)) (isHomogeneous_coord_pow (I b.succ) (a b))⟩
theorem small_coeffs_of_small_combination (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ) (F : (Fin T.n → Fin p) → productCoeff T ℂ) (h : ∀ a, F a ∈ integralDerivationSubring V _)
    (e : Condition V (∑ a, F a * τ (mixedMonomial I a))) (a) : Condition V (F a) := by
  have := residue_eq_zero_iff10 G.1 (valuation_prime_lt_one3 G)
  choose F' r using fun a => integral_iff_mem.1 (h a).1
  let t : Fin (T.n + 1) → productCoeff T (ResidueField V) := fun b => C (residue V ⟨_, c.1.1 (I b)⟩) + X b
  have e : ∑ a, map (residue V) (F' a) * (∏ b, t 0 ^ (p - a b)) * ∏ b, t b.succ ^ (a b).1 = 0 := by
    have := (block_map_subtype_iff_residue_eq_zero (∑ a, F' a * ∏ b, (C ⟨_, c.1.1 (I 0)⟩ + X 0) ^ (p - a b) * (C ⟨_, c.1.1 (I b.succ)⟩ + X b.succ) ^ (a b).1)).1
      (by simpa [mixedMonomial, r, c.2.2.2] using e)
    simpa [t, Finset.prod_mul_distrib, mul_assoc] using this
  have := indZ p (fun k l n => by
    rw [← map_natCast C]
    exact (IsUnit.mk0 _ fun z => l.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero n) ((CharP.cast_eq_zero_iff _ p k).1 z))).map _) T.n
    (fun i => pderiv i.succ) (fun i => t i.succ) (fun i l => by simp [t, pderiv_X, Pi.single_apply, eq_comm]) _ (fun i a => by
      rw [Derivation.leibniz, pderiv_map3, (block_map_subtype_iff_residue_eq_zero (pderiv _ _)).1 (by rw [← pderiv_map3, r]; exact (h a).2 _), Finset.prod_pow_eq_pow_sum, Derivation.leibniz_pow]
      simp [t, pderiv_X, Pi.single_apply, (Fin.succ_ne_zero i).symm]) e a
  rw [← r, block_map_subtype_iff_residue_eq_zero]
  refine (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ fun z => ?_)
  exact ((residue_eq_zero_iff8 ⟨_, c.1.1 (I 0)⟩).1 (by simpa [t] using congrArg constantCoeff z)).ne (valuation_eval_first_coord_eq_one G c)

variable (m V p) in
def IsResidueIndependent (Φ : IsIntegralAutomorph T) (w : ValuationSubring T.Ω) : Prop := m.IsAdaptedValuation2 V w ∧ m.IsAdaptedValuation2 V (scaledBoxBudget Φ w) ∧ ∃ (d : ℕ) (μ : (Fin T.n → Fin p) → T.R), (∀ a, μ a ∈ m.A V ⊤ ∧ T.extendedDegree d (μ a)) ∧
  ∀ k (c : _ → m.A V ⊤), (∀ a, T.extendedDegree k (c a).1) → w.valuation (T.ι (∑ a, Φ (c a).1 * μ a)) < 1 → ∀ a, c a ∈ m.toFamily2 V ⊤
variable (p Φ) in
abbrev frobeniusCrossTerm (i l : m.κ) : T.R := Φ (m.z i) * m.z l ^ p - Φ (m.z l) * m.z i ^ p
variable (m V p) in
structure IsFrobeniusLiftAt (Φ : IsIntegralAutomorph T) (w : ValuationSubring T.Ω) : Prop where
  hModel14 : m.IsAdaptedValuation2 V w
  mem : ∀ i, T.ι (Φ (m.z i)) ∈ w
  one : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1
  fr : ∀ i l : m.κ, w.valuation (T.ι (frobeniusCrossTerm p Φ i l)) < 1
variable (m V A w) in
def isAdmissible : Prop := ∀ γ ∈ m.Γ, (∀ j, ∀ f ∈ m.B V A, T.extendedDegree j f → w.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1) → γ ∈ A
theorem mem_scaledBoxBudget_iff : T.ι f ∈ scaledBoxBudget Φ w ↔ T.ι (Φ f) ∈ w := iff_of_eq (congrArg (· ∈ w) (ext_iota _ f))
theorem valuation_scaled_lt_one_iff : (scaledBoxBudget Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 :=
  (AsympMonotone.T.valuation_comap_lt_one_iff2 _ _ _).trans (iff_of_eq (congrArg (w.valuation · < 1) (ext_iota _ f)))
theorem adapted_rho_transport (u : m.IsAdaptedValuation2 V w) (a : γ ∈ m.Γ) : m.IsAdaptedValuation2 V (scaledBoxBudget (T.ρ γ) w) := u.comap2 a
theorem frob_difference_degree_and_invariant (b : encodedChartWitness s g Φ) (i l : m.κ) : T.extendedDegree (1 + p) (frobeniusCrossTerm p Φ i l) ∧ frobeniusCrossTerm p Φ i l ∈ T.fixedPoints (m.Γ ⊓ powAct g m.Γ) :=
  have z := fun i => mem_invariants_of_le2 (H := m.Γ) (A := m.Γ ⊓ powAct g m.Γ) inf_le_left (m.z_mem_invariants i)
  ⟨isHomogeneous_sub2 (degree_mul4 ((isHomogeneous_map_iff b).2 (m.hOneLeZ2 i)) (isHomogeneous_coord_pow l p)) (degree_mul4 ((isHomogeneous_map_iff b).2 (m.hOneLeZ2 l)) (isHomogeneous_coord_pow i p)), (IsTrivialOn _).sub_mem
    ((IsTrivialOn _).mul_mem (map_mem_invariants_inf_conj b (m.z_mem_invariants i)) ((IsTrivialOn _).pow_mem (z l) p)) ((IsTrivialOn _).mul_mem (map_mem_invariants_inf_conj b (m.z_mem_invariants l)) ((IsTrivialOn _).pow_mem (z i) p))⟩
theorem coord_mem_of_gaussian (u : m.IsAdaptedValuation2 V w) (i : m.κ) : T.ι (m.z i) ∈ w := (u (intCastMatrixHom m V i)).1
theorem exists_coordinate_valuation_eq_one (G : TaggedIndex m V p) (u : m.IsAdaptedValuation2 V w) : ∃ i, w.valuation (T.ι (m.z i)) = 1 := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, k, e⟩ := G.exists_monomial_valuation_one u
  exact (termModel.support_nonempty4 k).imp fun i => (termModel.valuation_monomial_eq_one_iff T.ι w (coord_mem_of_gaussian u) c).1 e i
theorem IsFrobeniusLiftAt.num2 (F : IsFrobeniusLiftAt m V p Φ w) {l : m.κ} (h : w.valuation (T.ι (m.z l)) = 1) : w.valuation (T.ι (Φ (m.z l))) = 1 := by
  obtain ⟨i, e⟩ := F.one
  have := F.fr l i
  simp only [map_sub, map_mul T.ι, map_pow T.ι] at this
  exact (valuation_eq_one_of_mul_eq_one5 (F.mem l) (pow_mem (coord_mem_of_gaussian F.hModel14 i) p) (valuation_eq_one_of_sub_lt_one (by simp [e, h]) this)).1
theorem IsFrobeniusLiftAt.frobeniusLift_map_mem (F : IsFrobeniusLiftAt m V p Φ w) : ∀ a ∈ m.A V ⊤, T.ι (Φ a) ∈ w := m.aLeM (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
  (fun c a => show T.ι (Φ _) ∈ w by rw [AlgEquiv.commutes]; exact (F.hModel14.constantLift c).2 a) F.mem
theorem IsFrobeniusLiftAt.generatorInAdjoin (ge : PrimeToPTorsionGeneration) (hInjective28 : GoodPointStatement) (G : TaggedIndex m V p) (b : encodedChartWitness s g Φ) (F : IsFrobeniusLiftAt m V p Φ w) : IsResidueIndependent m V p Φ w := by
  obtain ⟨x, k⟩ : ∃ x, m.CoordinateFamily V x := G.2.elim fun _ ⟨_, _, h⟩ => h.2.ratIndicator
  obtain ⟨I, τ, c⟩ := (hInjective28 T m V p G x).1 k
  replace hInjective28 := (hInjective28 T m V p G x).2 I τ c
  have u0 : w.valuation (T.ι (m.z (I 0))) = 1 := F.hModel14.eq_one_of_unit (a := intCastMatrixHom m V _) fun h => (termModel.exists_coordinate_polynomial k.1 h).ne (valuation_eval_first_coord_eq_one G c)
  have u1 := F.num2 u0
  let ν := T.ι (m.z (I 0)) ^ p / T.ι (Φ (m.z (I 0)))
  have hValNu : w.valuation ν = 1 := by simp [ν, u0, u1]
  let ψ := slotDegree (T.ι.comp (Φ : T.R →+* T.R)) ν
  have d : ∀ j f, T.extendedDegree j f → ψ f = ν ^ j * T.ι (Φ f) := fun j f d => (slotEval_of_homogeneous _ _ d).trans (mul_comm _ _)
  have z : ∀ i, w.valuation (ψ (m.z i) - T.ι (m.z i ^ p)) < 1 := fun i => by
    have : T.ι (Φ (m.z (I 0))) ≠ 0 := (valuation_eq_one_iff6.1 u1).1
    rw [← valuation_mul_of_valuation_eq_one u1, d 1 _ (m.hOneLeZ2 i)]
    convert F.fr i (I 0) using 2
    simp only [ν, map_sub, map_mul, map_pow]; field_simp
  have hPsiMem4 : ∀ a ∈ m.A V ⊤, ψ a ∈ w := m.aLeM (S := w.toSubring.comap ψ) (fun c a => show ψ _ ∈ w by
    rw [d 0 _ (homogeneous_algebraMap c)]; exact mul_mem (pow_mem (mem_of_valuation_eq_one2 hValNu) 0) (F.frobeniusLift_map_mem _ (m.algebraMap_mem5 a))) fun i => show ψ _ ∈ w by
    rw [d 1 _ (m.hOneLeZ2 i)]; exact mul_mem (pow_mem (mem_of_valuation_eq_one2 hValNu) 1) (F.mem i)
  let r : ∀ φ : T.R →+* T.Ω, (∀ a ∈ m.A V ⊤, φ a ∈ w) → m.A V ⊤ →+* ResidueField w := fun φ h =>
    (residue w).comp ((φ.comp (m.A V ⊤).subtype).codRestrict w fun a => h a a.2)
  have hZeroIffValLtOne : ∀ φ h a, r φ h a = 0 ↔ w.valuation (φ a.1) < 1 := fun φ h a => residue_eq_zero_iff8 _
  have r1 : ∀ a a', r ψ hPsiMem4 a = r T.ι (fun a h => (F.hModel14 ⟨a, h⟩).1) a' ↔ w.valuation (ψ a.1 - T.ι a'.1) < 1 := fun a a' =>
    sub_eq_zero.symm.trans ((iff_of_eq (congrArg (· = 0) (map_sub (residue w) _ _).symm)).trans (residue_eq_zero_iff8 _))
  have sp : m.toFamily2 V ⊤ ≤ RingHom.ker (r (T.ι.comp (Φ : T.R →+* T.R)) F.frobeniusLift_map_mem) := Ideal.span_le.2 fun a ⟨e, l, q⟩ => (hZeroIffValLtOne _ _ a).2 (by
    rw [q]; show w.valuation (T.ι (Φ _)) < 1; rw [AlgEquiv.commutes]; exact (F.hModel14.valuation_const_lt_one_iff e).2 l)
  have gb : m.IsAdaptedValuation2 V (scaledBoxBudget Φ w) := fun a => ⟨mem_scaledBoxBudget_iff.2 (F.frobeniusLift_map_mem a a.2), valuation_scaled_lt_one_iff.trans ((hZeroIffValLtOne _ F.frobeniusLift_map_mem a).symm.trans ⟨ge T m V p G _ _ (intCastMatrixHom m V ∘ I) I
      (fun _ => rfl) sp (fun P q => ?_) a, fun h => sp h⟩)⟩
  · let S := (((integralDerivationSubring V _).comap ((τ : T.R →+* productCoeff T ℂ).comp (m.A V ⊤).subtype)).map (r T.ι fun a h => (F.hModel14 ⟨a, h⟩).1)).comap (r ψ hPsiMem4)
    have S1 : m.A V ⊤ ≤ S.map (m.A V ⊤).subtype := m.aLeM (fun e a => ⟨⟨_, m.algebraMap_mem5 a⟩, ⟨⟨_, m.algebraMap_mem5 a⟩, show τ (algebraMap _ _ e) ∈ integralDerivationSubring V _ by
      rw [AlgHom.commutes]; exact C_mem_derivSubring a, ((r1 _ _).2 (by simp [d 0 _ (homogeneous_algebraMap e)])).symm⟩, rfl⟩) fun i => ⟨intCastMatrixHom m V i, ⟨intCastMatrixHom m V i ^ p,
        show τ (m.z i ^ p) ∈ integralDerivationSubring V _ by rw [map_pow]; exact pow_prime_mem_derivSubring (valuation_prime_lt_one3 G) (hInjective28 (intCastMatrixHom m V i)).1, ((r1 _ _).2 (z i)).symm⟩, rfl⟩
    refine ⟨F.hModel14, gb, _, mixedMonomial I, monomial_combination_mem_and_degree, fun j a h e i => (gb _).2.1 (valuation_scaled_lt_one_iff.2 ?_)⟩
    choose a' a1 a2 using fun i => show ∃ a' : m.A V ⊤, τ a'.1 ∈ integralDerivationSubring V _ ∧ w.valuation (ψ (a i).1 - T.ι a'.1) < 1 by
      obtain ⟨_, ⟨a', a1, a2⟩, a3⟩ := S1 (a i).2
      exact ⟨a', a1, (r1 _ _).1 (Subtype.ext a3 ▸ a2.symm)⟩
    have hValNuPow : w.valuation (ν ^ j) = 1 := by simp [hValNu]
    have := small_coeffs_of_small_combination G c _ a1 (by
      have := (hInjective28 _).2.2 ((F.hModel14 (∑ i, a' i * ⟨_, (monomial_combination_mem_and_degree (I := I) i).1⟩)).2.1 (by
        rw [← valuation_mul_of_valuation_eq_one hValNuPow] at e
        convert w.valuation.map_sub_lt e (w.valuation.map_sum_lt (s := Finset.univ) one_ne_zero fun i _ =>
          small (a2 i) (F.hModel14 ⟨_, (monomial_combination_mem_and_degree (I := I) i).1⟩).1) using 2
        simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, d j _ (h _)]
        exact Finset.sum_congr rfl fun _ _ => by ring))
      simpa using this) i
    rw [← valuation_mul_of_valuation_eq_one hValNuPow, ← d j _ (h i), ← sub_add_cancel (ψ _) (T.ι (a' i).1)]
    exact w.valuation.map_add_lt (a2 i) ((F.hModel14 _).2.2 ((hInjective28 _).2.1 this))
  have := Fact.mk G.1
  have := residue_eq_zero_iff10 G.1 (show w.valuation p < 1 by simpa using (F.hModel14.valuation_const_lt_one_iff p).2 (by simpa using valuation_prime_lt_one3 G))
  have := residue_eq_zero_iff10 G.1 (valuation_prime_lt_one3 G)
  set a := MvPolynomial.aeval (intCastMatrixHom m V ∘ I) P with ha
  have e : r ψ hPsiMem4 a = 0 := (hZeroIffValLtOne _ _ a).2 (valuation_lt_one_of_coeffs ψ fun k => by
    rw [d k _ (coeff_torusCoaction_homogeneous _ k), ← coeff_map_of_equivariant b]
    exact valuation_mul_lt_one_right (pow_mem (mem_of_valuation_eq_one2 hValNu) k) (coeff_valuation_lt_one_of_lt_one (f := Φ a.1) G F.hModel14 (fun k => by rw [coeff_map_of_equivariant b]; exact F.frobeniusLift_map_mem _ (m.coeff_torusCoaction_mem_A a.2 k)) ((hZeroIffValLtOne _ F.frobeniusLift_map_mem a).1 q) k))
  have := RingHom.congr_fun (f := (r ψ hPsiMem4).comp (MvPolynomial.aeval (intCastMatrixHom m V ∘ I)).toRingHom) (g := (frobenius _ p).comp
    ((r T.ι fun a h => (F.hModel14 ⟨a, h⟩).1).comp (MvPolynomial.aeval (intCastMatrixHom m V ∘ I)).toRingHom)) (MvPolynomial.ringHom_ext (by simp) fun i => by
      simpa [frobenius_def] using (r1 (intCastMatrixHom m V (I i)) (intCastMatrixHom m V (I i) ^ p)).2 (z _)) P
  have := (hInjective28 a).2.2 ((F.hModel14 a).2.1 ((hZeroIffValLtOne T.ι (fun a h => (F.hModel14 ⟨a, h⟩).1) a).1 (frobenius_inj _ p ((this.symm.trans e).trans (map_zero _).symm))))
  refine prime_dvd_coeff_of_shifted_aeval_zero G.1 (fun i => residue V ⟨_, k.1 (I i)⟩) P (.trans ?_ ((block_map_subtype_iff_residue_eq_zero (MvPolynomial.aeval (fun i => C ⟨_, k.1 (I i)⟩ + X i) P)).1 ?_))
  · exact RingHom.congr_fun (f := (MvPolynomial.aeval _).toRingHom) (g := (map (residue V)).comp (MvPolynomial.aeval _).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) (by simp)) P
  · exact RingHom.congr_fun (f := ((τ : T.R →+* productCoeff T ℂ).comp (m.A V ⊤).subtype).comp (MvPolynomial.aeval (intCastMatrixHom m V ∘ I)).toRingHom)
      (g := (map V.subtype).comp (MvPolynomial.aeval fun i => C ⟨_, k.1 (I i)⟩ + X i).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) fun i => by simpa [intCastMatrixHom] using c.2.2.2 i) P ▸ this

end PureShimura2.hwLe
