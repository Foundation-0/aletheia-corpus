/- Reading edition
Relates rank structure values to mixed theta functions at rational points, describes
characteristic vectors and their tails, and combines inputs to show Galois automorphisms
twist truncated theta values by roots of unity.
-/

import P.MixedShimura.T.ThetaGaloisLevelStructureStatements
import P.MixedShimura.M.MixedThetaLevelCongruences
import P.Siegel.T.ThetaLevelShiftsAndGaloisDescent
import P.Siegel.T.ThetaCharacteristicCongruences
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.IsKeyConsistent
open Matrix Complex Siegel2 Siegel2.GaloisActionOnDomainPoints Siegel2.CongruenceAndGaloisLifting MixedShimura2.Special2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex hShiftIndep2)
variable {g r M : ℕ}

theorem rankStructure_eq_scaled {T : CoordinateFamily (g + r)} (h : T.IsSymm) (a : AuxVar2 (g + r)) (N : ℚ) :
    (rankStructure T fun i => (a i : ℚ) / N) = hScaleBound11 T ((N : ℂ)⁻¹ • matrixCentralizer a) := by
  rw [show (N : ℂ)⁻¹ • matrixCentralizer a = fun i => (((a i : ℚ) / N : ℚ) : ℂ) from funext fun i => by simp [intVecToComplex_apply, div_eq_inv_mul], rankStructure,
    mixedTheta_eq_tsum2 h _ (fun n j => Fin.addCases (fun i => (n i : ℂ)) (fun _ => 0) j + -(((a (.inr j) : ℚ) / N : ℚ) : ℂ))
      (fun n => funext fun i => (congrArg (· + _) (Fin.addCases_left i)).trans (sub_eq_add_neg _ _).symm)
      fun n => funext fun i => (congrArg (· + _) (Fin.addCases_right i)).trans (zero_add _)]
  refine tsum_congr fun n => congrArg ex ((sub_eq_add_neg _ _).trans (congrArg (HAdd.hAdd _) ?_))
  rw [← neg_div, ← neg_dotProduct]
  exact congrArg₂ (fun x y : Fin (g + r) → ℂ => x ⬝ᵥ y / 2) (funext fun j => neg_neg _) rfl
theorem indexEquiv_inl (i : SymplecticIndex g) : e3 g r (.inl i) = Sum.map (Fin.castAdd r) (Fin.castAdd r) i := by cases i <;> rfl
theorem geometricPoint_apply (η : AuxVar2 g) (x : SymplecticIndex g ⊕ (Fin r ⊕ Fin r)) : toGeometricPoint3 η (e3 g r x) = Sum.elim η 0 x :=
  congrArg (Sum.elim η 0) ((e3 g r).symm_apply_apply x)
theorem restrict_geometricPoint (η : AuxVar2 g) : restrictToFirst (toGeometricPoint3 (r := r) η) = η := funext fun i => (congrArg (toGeometricPoint3 η) (indexEquiv_inl i).symm).trans (geometricPoint_apply η _)
theorem inrTail_geometricPoint (η : AuxVar2 g) : segmentProfile (toGeometricPoint3 (r := r) η) = 0 := funext fun j => geometricPoint_apply η (.inr (.inr j))
theorem inlTail_geometricPoint (η : AuxVar2 g) : lowerTailCoords (toGeometricPoint3 (r := r) η) = 0 := funext fun j => geometricPoint_apply η (.inr (.inl j))
theorem map_eq_zero_of_eq_zero {κ : Type} {a : κ → ℤ} (h : a = 0) : matrixCentralizer a = 0 := by rw [h, map_zero]
theorem rankStructure_of_inrTail_zero {T : CoordinateFamily (g + r)} (h : T.IsSymm) {a : AuxVar2 (g + r)} (e : segmentProfile a = 0) (N : ℚ) :
    (rankStructure T fun i => (a i : ℚ) / N) = exceptionRateNNReal (tau2 T) fun i => ((restrictToFirst a i : ℤ) : ℚ) / N := (rankStructure_eq_scaled h a N).trans (mixedTheta_of_tail_zero_scaled T e N)

theorem theta_value_property_holds : ThetaTorsionAxiomsStatement := by
  intro g r h h0 T hT
  have hc : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a : AuxVar2 (g + r), (rankStructure T fun i => (a i : ℚ) / (2 * h)) = hScaleBound11 T (((2 * h : ℕ) : ℂ)⁻¹ • matrixCentralizer a) := fun a =>
    (rankStructure_eq_scaled hT.1 a _).trans (by push_cast; rfl)
  have h1 : ∀ m : AuxVar2 g, restrictToFirst (matrixCentralizer (toGeometricPoint3 (r := r) m)) = matrixCentralizer m := fun m => congrArg matrixCentralizer (restrict_geometricPoint m)
  have h2 : ∀ m : AuxVar2 g, segmentProfile (matrixCentralizer (toGeometricPoint3 (r := r) m)) = 0 := fun m => map_eq_zero_of_eq_zero (inrTail_geometricPoint m)
  have h3 : ∀ m : AuxVar2 g, lowerTailCoords (matrixCentralizer (toGeometricPoint3 (r := r) m)) = 0 := fun m => map_eq_zero_of_eq_zero (inlTail_geometricPoint m)
  refine ⟨?_, fun a => ?_, fun a n => ?_, fun a j => ?_, fun a b c d y e => ?_, fun a => ?_⟩
  · simp only [rankStructure_of_inrTail_zero hT.1 (inrTail_geometricPoint _), restrict_geometricPoint]
    exact (Siegel2.IsKeyConsistent.theta_quartic_relation_holds g h h0 _ hT.2).1
  all_goals simp only [u, cellsFromWires h0]
  · rw [map_neg, smul_neg, mixedTheta_neg]
  · rw [map_add, intVecToComplex_zsmul, smul_add, smul_smul, show ((2 * h : ℕ) : ℂ)⁻¹ * ((2 * h : ℤ) : ℂ) = 1 by push_cast; field_simp,
      one_smul, mixedTheta_add_integer T _ (h1 n) (h2 n), form_smul_right, Siegel2.IsKeyConsistent.form_intCast_eq, intToComplex]
    congr 2; push_cast; field_simp; ring
  · rw [low, mixedTheta_shift_single, intToComplex]
    congr 2; push_cast; field_simp; ring
  · simp only [map_add, smul_add]
    rw [mixedTheta_riemann_relation hT.2 h1 h2 h3 (y := ((2 * h : ℕ) : ℂ)⁻¹ • matrixCentralizer y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [form_smul_left, Siegel2.IsKeyConsistent.form_intCast_eq, intToComplex]; congr 1; push_cast; field_simp; ring
  · exact exists_halfShift_mixedTheta_ne_zero hT.2 h1 h2 h3 _

theorem target_matches {T : CoordinateFamily (g + r)} (h : T.IsSymm) {N : ℕ} (h0 : 0 < N) {a b : AuxVar2 (g + r)}
    (d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ a i - b i) (e : segmentProfile a = segmentProfile b) :
    (rankStructure T fun i => (a i : ℚ) / N) = rankStructure T fun i => (b i : ℚ) / N := by
  rw [rankStructure_eq_scaled h, rankStructure_eq_scaled h, Rat.cast_natCast, mixedTheta_congr_of_dvd T h0 d e]
def charVector (k : PreservesUpper g r M) : AuxVar2 (g + r) := Sum.elim (Fin.addCases (fun i => liftToIntegerVector k.2 (.inl i)) fun _ => 0)
  (Fin.addCases (fun i => liftToIntegerVector k.2 (.inr i)) fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then -M else 0)
theorem coeff_eq_theta (h : 0 < M) (T : CoordinateFamily (g + r)) (k : PreservesUpper g r M) : MixedShimura2.co M T k = rankStructure T fun i => (charVector k i : ℚ) / M := by
  refine congrArg (rankStructure T) (funext fun i => ?_)
  obtain ⟨o, c⟩ := k
  rcases i with i | i <;> induction i using Fin.addCases <;> simp only [charVector, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left,
    Fin.addCases_right, liftToIntegerVector, Int.cast_natCast, Int.cast_zero, zero_div]
  cases o
  · simp
  · simp only [Option.elim]
    split_ifs <;> simp [h.ne']
theorem inlTail_charVector (k : PreservesUpper g r M) : lowerTailCoords (charVector k) = 0 := funext fun j => by simp [charVector]
theorem inrTail_charVector_none (c : LayeredIndex g M) : segmentProfile (charVector (r := r) (none, c)) = 0 := funext fun j => by simp [charVector]
theorem truncatedPower_eq_ratio (L : ℕ) (c₀ : LayeredIndex g M) (T : CoordinateFamily (g + r)) (a : AuxVar2 (g + r)) :
    hom_isSaturated_mono L c₀ T a = (rankStructure T fun i => (a i : ℚ) / (4 * L : ℕ)) / MixedShimura2.co M T (none, c₀) := by rw [hom_isSaturated_mono, Nat.cast_mul, Nat.cast_ofNat]

theorem exists_galois_root_twist (M0 : 0 < M) (c₀ : LayeredIndex g M) {u : ℕ → MatrixFamily (g + r) ℤ} (hu : CongruentMod (2 * M) (castBlock (u (2 * M ^ 2))) 1) :
    ∃ k : ℕ, ∀ σ T T', GaloisThetaTransport2 σ T T' u → MixedShimura2.co M T (none, c₀) ≠ 0 → (CongruentMod (2 * M ^ 2) (u (2 * M ^ 2)) 1 → Special2.seq2 M ^ k = 1) ∧
      ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → ∀ a, σ (hom_isSaturated_mono L c₀ T a) = Special2.seq2 M ^ k * hom_isSaturated_mono L c₀ T' (u N *ᵥ a) := by
  obtain ⟨n, hn⟩ := Siegel2.IsKeyConsistent.exists_shift_of_congruent_one hu (restrictToFirst (charVector (r := r) (none, c₀)))
  obtain ⟨k, hk⟩ := FrobeniusInputs.exists_pow_ex_eq_ex_div M0 (-toFamily2 n (restrictToFirst (charVector (r := r) (none, c₀))))
  refine ⟨k, fun σ T T' m n0 => ?_⟩
  obtain ⟨κ, hKappaNe4, hκ⟩ := m.val
  have e1 := hκ M _ (by positivity) dvd_rfl (charVector (none, c₀))
  rw [← coeff_eq_theta M0] at e1
  have e2 : MixedShimura2.co M T' (none, c₀) = Special2.seq2 M ^ k * rankStructure T' fun i => ((u (2 * M ^ 2) *ᵥ charVector (none, c₀)) i : ℚ) / M := by
    rw [coeff_eq_theta M0, rankStructure_of_inrTail_zero m.tgt.1 (inrTail_charVector_none _), rankStructure_of_inrTail_zero m.tgt.1 ((tail_mulVec_eq (m.row _) _).trans (inrTail_charVector_none _)),
      (restrict_mulVec_eq_submatrix (inlTail_charVector _) (inrTail_charVector_none _)).trans hn, Siegel2.IsKeyConsistent.thetaValue_shift_by_level _ _ _ M0, Special2.seq2, hk, ← mul_assoc, ← ex_add, Int.cast_neg, neg_div, neg_add_cancel, ex_zero, one_mul]
  have z0 : Special2.seq2 M ^ k ≠ 0 := pow_ne_zero _ (ex_ne_zero _)
  have n1 := right_ne_zero_of_mul (e1.symm.trans_ne ((map_ne_zero σ).2 n0))
  refine ⟨fun h => ?_, fun L N hPos13 d a => ?_⟩
  · rw [coeff_eq_theta M0, target_matches m.tgt.1 M0 (FrobeniusInputs.dvd_sub_mulVec_of_congr_one h _) (tail_mulVec_eq (m.row _) _).symm] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [truncatedPower_eq_ratio, truncatedPower_eq_ratio, map_div₀, hκ (4 * L) N hPos13 (by convert d using 1; ring), e1, e2]
    field_simp

theorem galois_transport_of_inputs2 (hAuxPrior : isBoundedMeasurable2) (hComp10 : GaloisTransportGroupoid) : ModularThetaTransformStatement := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ c₀ γ hγ hGammaCond
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := hAuxPrior g r M c 𝒯 G
  have P := ((B.mem γ).1 hγ).1
  have c2 := FrobeniusInputs.congr_one_of_mod_four ⟨32 * q, by omega⟩ hGammaCond ((B.hLiftCongr γ hγ).1.imp_right And.right)
  have hNearInt : CongruentMod 32 (castBlock γ.1) 1 := matrix_congr_of_dvd ⟨4 * q, by omega⟩ c2
  have hSymp := SymplecticGroup.mem_iff'.1 γ.2
  have row := fun j => row_eq_single_of_fixes_basis γ (P j)
  obtain ⟨k, hk⟩ := exists_galois_root_twist G.grading_rep.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨⟨hγ, hNearInt⟩, fun L => ⟨hNearInt, by rw [hSymp]; exact matrix_congr_refl _ _, fun j => ⟨row j, fun i =>
    Dvd.dvd.trans ⟨4 * q, by omega⟩ ((B.hLiftCongr γ hγ).2 i j)⟩⟩, k, fun T hT n0 L hNPos18 => ?_⟩
  have m := (hComp10 g r).2 γ P hGammaCond T hT
  obtain ⟨z, h⟩ := hk _ _ _ m n0
  have h1 : ∀ a, hom_isSaturated_mono L c₀ T a = _ := h L _ (by positivity) dvd_rfl
  refine ⟨h1, fun c => funext fun a => ?_⟩
  rw [h1, z (matrix_congr_of_dvd ⟨16 * L ^ 2, by ring⟩ c), one_mul, truncatedPower_eq_ratio, truncatedPower_eq_ratio,
    target_matches m.tgt.1 (N := 4 * L) (by omega) (FrobeniusInputs.dvd_sub_mulVec_of_congr_one (matrix_congr_of_dvd ⟨M ^ 2, by ring⟩ c) a) (tail_mulVec_eq row a).symm]

theorem galois_theta_action_of_inputs (hAuxPrior : isBoundedMeasurable2) (hgZero2 : GaloisTransportExistence) (hComp10 : GaloisTransportGroupoid) : GaloisThetaActionStatement := by
  rintro g r M ⟨⟨q, hq⟩, lw, -⟩ σ c₀ T hT T' hT' h0 hz hr
  obtain ⟨c, 𝒯, G, -⟩ := lw g (.inl rfl)
  have B := hAuxPrior g r M c 𝒯 G
  have M0 := G.grading_rep.1
  have p2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨τ₁, u₀, mk, k, hAdjoint, hkAddTwo⟩ := G.is_galois_of_algebraic_alg_closed σ _ hT.2
  have hApply := dvd_sub_one_of_ex_eq p2 (k := k) (by
    push_cast; exact hkAddTwo.symm.trans (show σ (Siegel2.seq2 M) = Siegel2.seq2 M by rw [Siegel2.IsKeyConsistent.thetaComparison_eq_pow_four, map_pow]; exact congrArg (· ^ 4) hz))
  obtain ⟨T₁, u, m, -, u1, hTFix⟩ := hgZero2 g r σ T τ₁ u₀ hT mk _ p2
  obtain ⟨s, -, hs⟩ := m.mul _ p2
  have cl := congruent_one_of_near_identity (((u1 _).trans hAdjoint).symm.subst (motive := (CongruentMod (2 * M ^ 2) · 1)) (nearInteger_diag_block hApply)) (m.row _) hTFix hs
  obtain ⟨κ, hKappaNe4, hκ⟩ := m.val
  have n1 : ∀ c, σ (MixedShimura2.co M T c) = κ * MixedShimura2.co M T₁ c := fun c => by
    rw [coeff_eq_theta M0, coeff_eq_theta M0, hκ M _ p2 dvd_rfl, target_matches m.tgt.1 M0 (cl.mul_vec_eq_of_cm_fixed_torsion (inlTail_charVector c)) (tail_mulVec_eq (m.row _) _)]
  have hCoNe2 : MixedShimura2.co M T₁ (none, c₀) ≠ 0 := right_ne_zero_of_mul ((n1 _).symm.trans_ne ((map_ne_zero σ).2 h0))
  have hCoNe : MixedShimura2.co M T' (none, c₀) ≠ 0 := fun z => by simpa [F.embed2, h0, z] using hr (none, c₀)
  obtain ⟨γ, hγ, rfl⟩ := B.sep T₁ m.tgt T' hT' ⟨_, div_ne_zero hCoNe hCoNe2, funext fun c => by
    have := hr c
    rw [F.embed2, F.embed2, map_div₀, n1, n1, mul_div_mul_left _ _ hKappaNe4] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ hCoNe]⟩
  obtain ⟨ε, e0, e1, e2, hEpsSpec⟩ : ∃ ε : SubFamily (g + r), FixesLowVectors ε ∧ CongruentMod (2 * M) (castBlock ε.1) 1 ∧ act2 γ.1 T₁ = act2 ε.1 T₁ ∧
      ∀ i j, (M : ℤ) ∣ ε.1 (e3 g r (.inl i)) (.inr (Fin.natAdd g j)) := by
    obtain a | ⟨rfl, a⟩ := (B.hLiftCongr γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl, (B.hLiftCongr γ hγ).2⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, nearInteger_neg_of_neg_one a, (action_neg2 _ _).symm, fun _ j => j.elim0⟩
  rw [e2]
  have hTransport : GaloisThetaTransport2 σ T (act2 ε.1 T₁) fun N => ε.1 * u N :=
    ((hComp10 g r).1 _ _ _ _ m).2.1 _ _ _ ((hComp10 g r).2 ε e0 (matrix_congr_of_dvd ⟨32 * q, by omega⟩ e1) T₁ m.tgt)
  have c2 : CongruentMod (2 * M) (castBlock (ε.1 * u (2 * M ^ 2))) 1 := matrix_congr_trans (matrix_congr_of_dvd (N' := 2 * M ^ 2) ⟨M, by ring⟩
    fun i j => cl.mul ε.1 (pairing2 g r i) fun x => (indexEmbed_ne_tail j x).1) e1
  obtain ⟨k, hk⟩ := exists_galois_root_twist M0 c₀ (u := fun N => ε.1 * u N) c2
  refine ⟨_, hTransport, k, fun L N hPos13 hN => ⟨fun z => ?_, (hk _ _ _ hTransport h0).2 L N hPos13 hN⟩⟩
  have hNPos18 := Nat.pos_of_dvd_of_pos hN hPos13
  have x : CongruentMod 32 (ε.1 * u N) (ε.1 * u (2 * M ^ 2)) := matrix_congr_trans (matrix_congr_symm (hTransport.action_entry_compatible _ _ hPos13 ((dvd_mul_right _ _).trans hN)))
    (hTransport.action_entry_compatible _ _ p2 ⟨4 * q * M, by rw [hq]; ring⟩)
  obtain ⟨t, s1, s2⟩ := hTransport.mul _ hNPos18
  have y := matrix_congr_symm (hTransport.action_entry_compatible _ _ hPos13 hN)
  have e : intToComplex (2 * L) 1 = ex (1 / (32 * L ^ 2 : ℕ)) := congrArg ex (by push_cast; ring)
  rw [e] at z
  have y' : CongruentMod (32 * L ^ 2) (ε.1 * u N)ᵀ (ε.1 * u (32 * L ^ 2))ᵀ := fun i j => y j i
  refine ⟨matrix_congr_trans (fun i j => x (pairing2 g r i) (pairing2 g r j)) (matrix_congr_of_dvd ⟨4 * q, by omega⟩ c2),
    matrix_congr_trans (congrMod_mul (congrMod_mul y' (matrix_congr_refl _ _)) y) (matrix_congr_trans s2 (nearInteger_smul_of_dvd (dvd_sub_one_of_ex_eq hNPos18 (s1.symm.trans z)) _)),
    fun j => ⟨hTransport.row N j, fun i => ?_⟩⟩
  obtain ⟨a, ha⟩ := x (e3 g r (.inl i)) (.inr (Fin.natAdd g j))
  obtain ⟨b, hb⟩ := cl.mul ε.1 (e3 g r (.inl i)) (x := .inr (Fin.natAdd g j)) fun _ => Sum.inr_ne_inl
  obtain ⟨d, hd⟩ := hEpsSpec i j
  rw [Matrix.sub_apply] at ha
  have hq' : (M : ℤ) = 64 * q := by omega
  push_cast at ha hb
  exact ⟨2 * a + 8 * q * M * b + 4 * q * d, by linear_combination ha + hb + hd + (2 * M * b + d) * hq'⟩

end MixedShimura2.IsKeyConsistent
