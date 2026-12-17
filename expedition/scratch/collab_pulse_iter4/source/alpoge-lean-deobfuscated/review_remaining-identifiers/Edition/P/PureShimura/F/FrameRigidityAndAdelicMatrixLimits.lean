/- Reading edition
Proves congruence-invariant frame rigidity, frame-relation congruence invariance,
existence of prime-to-p matrix limits for Galois-action sequences, denominator clearing,
and adapted valuation estimates.
-/

import P.PureShimura.F.FrobeniusFrameReductionInputs
import P.PureShimura.G.GaloisTransportOfPeriodCoordinates
import P.PureShimura.P.PAdicCloseHomomorphismTransport
import P.PureShimura.A.AdelicUnitGroupMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HeightCountStatement
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.LatticeModel.A PureShimura2.LatticeModel.Witness
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
open Transfer4 (queryKey)
variable {D : Datum2} {C : D.ThetaFamilyData} {p d : ℕ} {α β : SquareMatrix D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' : Vec2 D.n ℝ} {u : ℕ → SquareMatrix D.n ℤ}

theorem finite_growth_statement (idealUnit : FiniteGrowthAlgebra.domainAutomorphismProperties) : specializationGroupMembership := fun _ _ H s => (exists_constant2 idealUnit s).elim fun c g => ⟨c + 1, c.succ_pos, fun _ R k k' _ _ _ _ x x' a u h => by
  replace u : IsUnit (c.factorial : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial c.le_succ)) u
  have key : ∀ (k : Type) [Field k] (x : R →+* k), a.map x ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ ↔ a.map (algebraMap R (FractionRing R)) ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ :=
    fun k _ x => by
      have := RingHom.ker_isPrime x
      let L := Localization.AtPrime (RingHom.ker x)
      have u' : IsUnit (c.factorial : L) := map_natCast (algebraMap R L) _ ▸ u.map _
      have t : ∀ (k : Type) [Field k] (z : R →+* k), (∀ s : (RingHom.ker x).primeCompl, IsUnit (z s)) →
          (a.map z ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ ↔ a.map (algebraMap R L) ∈ FiniteGrowthAlgebra.G H ⊤ ⊤) := fun k _ z i => by
        rw [← IsLocalization.lift_comp (S := L) i]
        exact ⟨g.desc (IsLocalization.lift i) u' (map_ringHom2 (Λ := ⊤) ⟨h, fun _ _ _ => trivial⟩ (algebraMap R L)),
          FiniteGrowthAlgebra.map_mem_group (IsLocalization.lift i) (g.two u')⟩
      exact (t k x fun s => Ne.isUnit s.2).trans (t _ _ fun s => Ne.isUnit ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2
        (ne_zero_of_map (f := x) s.2))).symm
  exact fun m => (key k' x').2 ((key k x).1 m)⟩
theorem indicator2 (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : UnipotentGeneratedTorusAction) (hkLe3 : Wiring2) : InducedHomFamilyExists := fun D s _ H p _ _ _ _ e σ hp h3 h q ⟨f1, f2, _⟩ => by
  have := Fact.mk hp
  obtain ⟨S, s1, -⟩ := B.exists_rightInverse_intertwining (L.killing_det_ne_zero D.mem) (e ▸ σ.killingMatrix2) f1 f2
  exact (B.intertwine_unipotent_of_section s1 f2 (B.mem_localPreimage_iff.1 (B.mem_local_of_mem_levelSet h3 hAlgebra2 coordStepRel_spec (padic_mem_levelSet_of_pPower h q)))).imp fun _ v => ⟨B.U_le_G2 hkLe3 σ (e ▸ v.1), v.2⟩
theorem fixes_invariants_of_int (h : ∀ A, (∀ y ∈ D.X, LinearGroup.IsKilledByAd D y (matrixCentralizer A)) → α *ᵥ matrixCentralizer A = matrixCentralizer A) : FixesInvariantVectors D α := fun a t => by
  obtain ⟨b, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) a
  choose A e using e
  have e' : matrixCentralizer A = (b.1 : ℚ) • a := funext fun i => (e i).trans (zsmul_eq_mul _ _)
  have := h A fun y m => by
    rw [LinearGroup.IsKilledByAd, e', show countable_algebraicClosure_rat ((b.1 : ℚ) • a) = (b.1 : ℝ) • countable_algebraicClosure_rat a from funext fun i => by simp [countable_algebraicClosure_rat], mulVec_smul, t y m, smul_zero]
  rw [e', mulVec_smul] at this
  exact smul_right_injective _ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero b.2)) this
theorem congruence_positive_power {γ : IntGL D.n} (g : γ ∈ D.level2 3) (h : y ∈ D.X) : C.GaloisCompatibleData (.refl ℂ) y (act2 γ y) fun _ => γ.1 :=
  (C.one y h _ _).2 ⟨γ, g, rfl, fun _ _ _ _ => by simp⟩
theorem congruence_invariant_frame_rigidity : congruenceInvariantFrameRigidity := fun D C => have X := mem_connectedComponentIn D.mem
  ⟨fun γ g => fixes_invariants_of_int fun A t => funext fun i => ((Int.castRingHom ℚ).map_mulVec _ A i).symm.trans (congrArg Int.cast (sub_eq_zero.1
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (((C.wf _ _ _ _ (congruence_positive_power g X)).2.2.2.2 _ (Nat.succ_pos _) A).2 t i) (Nat.lt_succ_self _)))),
  fun s y E d d' α β f h h' t t' q => mulVec_injective (funext fun x => by
    by_contra n
    rw [← sub_eq_zero] at n
    set w := α *ᵥ x - β *ᵥ x with hw
    have m : ∀ α : SquareMatrix D.n ℚ, Rat.castHom ℂ ∘ (α *ᵥ x) = ratMatrixToComplex α *ᵥ (Rat.castHom ℂ ∘ x) := fun α => (map_mulVec_comp3 _ α x).symm
    have z : ∀ y ∈ D.X, LinearGroup.IsKilledByAd D y w := fun y c => funext fun i => Complex.ofReal_injective (by
      have := congrFun ((f.2.2.1 (Rat.castHom ℂ ∘ (α *ᵥ x) - Rat.castHom ℂ ∘ (β *ᵥ x))).1 (by
        rw [m, m, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show E * ratMatrixToComplex α = E * ratMatrixToComplex β from q, sub_self]) y c) i
      simpa [Datum2.complexAdjoint, ad, mulVec, dotProduct, Matrix.sum_apply, permutationTags, countable_algebraicClosure_rat, w] using this)
    have k : ∀ {d α}, IsBoundedIsogeny D D d α → FixesInvariantVectors D α → (α *ᵥ x) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ w = x ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ w := fun {_ α} h t => by
      conv_lhs => rw [← t w z, ← vecMul_transpose α x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, L.harm.killingMatrix2 h.2.1.1 (admissible_mul_inv h)]
    have o : w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ w = 0 := (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((k h t).trans (k h' t').symm))
    have := D.mem.2.dotProduct_mulVec_pos (x := countable_algebraicClosure_rat w) fun c => n (funext fun i => Rat.cast_eq_zero.1 (congrFun c i))
    rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ X, mulVec_zero, smul_zero, add_zero, one_mulVec,
      dotProduct_neg, neg_pos] at this
    exact this.ne (by simpa [mulVec, dotProduct, killingMatrix2, countable_algebraicClosure_rat] using congrArg (Rat.cast : ℚ → ℝ) o))⟩
theorem frame_relation_congruence_invariance : frameRelationCongruenceInvariance := fun D C p v α y X γ g h σ y' u f m M j c => by
  have x : ∀ γ ∈ D.level2 3, ∀ y ∈ D.X, act2 γ y ∈ D.X := fun γ g y X => mulVec_castInt_eq γ y ▸ (height_of_mem_congruence g).2.1.2 y X
  obtain ⟨γ₁, g₁, a, ⟨k, A, b⟩, o⟩ := h σ y' _ f (C.mul _ _ _ _ _ _ _ (congruence_positive_power (inv_mem g) (x γ g y X)) ((inv_action_action2 γ y).symm ▸ m)) M j c
  have e : ∀ U, queryKey γ₁.1 * (α * queryKey γ.1) - queryKey U = (queryKey γ₁.1 * α - queryKey (U * γ⁻¹.1)) * queryKey γ.1 := fun U => by
    rw [sub_mul, ← castIntMatrix_mul, Units.inv_mul_cancel_right, mul_assoc]
  refine ⟨γ₁, g₁, ((rational_action_mul α _ y).trans (congrArg _ (mulVec_castInt_eq γ y))).symm ▸ a, ⟨k, A * γ.1, (congrArg _ (e _)).trans ?_⟩, fun z i t => ?_⟩
  · exact (smul_mul_assoc _ _ _).symm.trans ((congrArg (· * _) b).trans ((smul_mul_assoc _ _ _).trans (congrArg _ (castIntMatrix_mul _ _).symm)))
  · rw [show normProduct.queryKey γ₁.1 * (α * normProduct.queryKey γ.1) - normProduct.queryKey (u _) = _ from e _, rat_cast_int_matrix_mulVec, ← mulVec_mulVec]
    refine o _ (fun i' => show ∑ l, ratMatrixToComplex (queryKey γ.1) i' l * z l ∈ v.V from sum_mem fun l _ => mul_mem (by simp [queryKey]) (i l)) fun y X => ?_
    have := congrArg (· *ᵥ z) (B.isHom_intMatrixToReal (Rat.castHom ℂ) (height_of_mem_congruence g).2.1.1 (permutationTags (act2 γ⁻¹ y)))
    simp only [← mulVec_mulVec, show ad D.L ℂ _ *ᵥ z = 0 from t _ (x _ (inv_mem g) y X), mulVec_zero] at this
    rw [← inv_action_action2 γ⁻¹ y, inv_inv, Datum2.complexAdjoint]
    refine (congrArg (ad D.L ℂ · *ᵥ _) (funext fun i => ?_)).trans this.symm
    simp [permutationTags, act2, castMap2, mulVec, dotProduct]
variable [Fact p.Prime] (h3 : 3 < p)
include h3
omit h3 in
theorem exists_tagged_matrix_limit (m : C.GaloisCompatibleData σ y y' u) : ∃ a : SquareMatrix D.n (HasBoundedProjectiveCoords p), HasTaggedMatrixLimit u a :=
  ultralimitFiltration fact_prime (fun M => auxWidth p (queryKey (u M))) fun M M' c _ d => congruentMod_of_sameValueAt ((C.wf _ _ _ _ m).2.2.2.1 M M' c d)
theorem fixes_invariants_of_tagged_limit (m : C.GaloisCompatibleData σ y y' u) (l : HasTaggedMatrixLimit u (auxWidth p β)) : FixesInvariantVectors D β := fixes_invariants_of_int fun A t => funext fun i =>
  have k : HasTaggedMatrixLimit (fun _ => of fun i _ => A i) (auxWidth p (queryKey (of fun i _ => A i))) := fun _ _ _ => congr_refl2
  congrFun₂ (ratVecEmbed_injective ((adelic_map_mul _ _).trans (taggedLimit_unique h3 (taggedLimit_mul l k)
    (taggedLimit_of_sameValue k fun N n i _ => ((C.wf _ _ _ _ m).2.2.2.2 N n A).2 t i)))) i i
omit h3 in
theorem exists_int_eq_prime_smul_of_limit (c : d.Coprime p) (l : HasTaggedMatrixLimit u (auxWidth p β)) (h : ∃ A, queryKey A = ((d * p * d : ℕ) : ℚ) • β) : ∃ A, queryKey A = (p : ℚ) • β := by
  obtain ⟨k, A, e⟩ := eqv_of_congr one_pos (l 1 one_pos (Nat.coprime_one_left p))
  obtain ⟨B, b⟩ := h
  obtain ⟨s, t, q⟩ := Nat.isCoprime_iff_coprime.2 ((c.mul_left c).pow_right k)
  refine ⟨s • B + (t * p) • ((p : ℤ) ^ k • u 1 - A), Matrix.ext fun i j => ?_⟩
  have e := congrFun₂ e i j
  have b := congrFun₂ b i j
  have q := congrArg (Int.cast : ℤ → ℚ) q
  simp only [queryKey, map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at e b ⊢
  push_cast at e b q ⊢
  linear_combination s * b + t * p * e + p * β i j * q
omit h3
omit [Fact p.Prime] in
theorem relfinrank_bounds_of_orbit_card (fn : GaloisTransportOfHomomorphisms) : AdaptedValuationEstimates := fun D C p v r m c 𝔱 δ σ u hp h3 s hd f fx mk => by
  have := Fact.mk hp
  have l : HasTaggedMatrixLimit u (auxWidth p δ) := fun M M0 k => by
    obtain ⟨γ, g, a, b, -⟩ := s.hLiftCongr.1 σ c u f mk M 0 k
    rw [fx] at a
    have t := congr_mul_right (fun _ => int_matrix_entries_norm_le_one (u (3 * M))) (congruent_one_of_mem_congruence (inv_mem (((s.expTower M 0 k).1 c c (chartClose_refl (inChart_of_chartClose (chartClose_symm a)))).2 γ g a).1) hp)
    have t' := congruentMod_mul_left (fun _ => entry_bound_one_castInt γ⁻¹) (congruentMod_of_eqv hp b)
    rw [← adelic_map_mul, ← mul_assoc, ← show castMap2 _ = _ * normProduct.queryKey _ from castGL_mul _ γ, inv_mul_cancel, intMatrix_cast_one, one_mul] at t'
    rw [one_mul] at t
    exact sameValueAt_trans (congruentMod_of_sameValueAt ((C.wf _ _ _ _ mk).2.2.2.1 M (3 * M) (by omega) (Dvd.intro_left 3 rfl)))
      (congr_of_dvd4 (Dvd.intro_left 3 rfl) (sameValueAt_symm (sameValueAt_trans t' t)))
  refine ⟨fixes_invariants_of_tagged_limit h3 mk l, fun d α k hk => ?_⟩
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := absoluteHeight_iff.1 hk
  obtain ⟨z, u', m', -⟩ := (C.ex 3 σ three_pos dvd_rfl (s.fix σ (.inl f)).1).1 _ (h1.2 c (C.wf _ _ _ _ mk).1)
  obtain ⟨a, l'⟩ := exists_tagged_matrix_limit (p := p) m'
  obtain ⟨α', g, t, rfl⟩ := fn D D C C σ α c c z u u' h1 mk m'
  obtain ⟨β', g', t', -⟩ := fn D D C C σ α⁻¹ _ _ c u' u h2 m' (show C.GaloisCompatibleData σ (translateWitt α⁻¹ (translateWitt α c)) c u by
    rwa [← rational_action_mul, admissible_inv_mul hk, rational_action_one])
  have q := intertwine_of_shared_interval h3 t l l'
  have i : β' * α' = 1 := ratVecEmbed_injective (right_cancel_of_mem_units h3 (mem_gen_of_admissible hd) (by
    rw [adelic_map_mul, mul_assoc, q, ← mul_assoc, intertwine_of_shared_interval h3 t' l' l, mul_assoc, padic_inv_mul_of_admissible hk, adelic_map_one, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  have hk' := absoluteHeight_iff.2 ⟨d0, mul_eq_one_comm.1 i, g, g', exists_integral_scaling3 t mk h4, exists_integral_scaling3 t' m' h5⟩
  obtain rfl : auxWidth p (α' * δ * α⁻¹) = a := by rw [adelic_map_mul, adelic_map_mul, q, mul_assoc, padic_mul_inv_of_admissible hk, mul_one]
  have hb := isogeny_trans (isogeny_trans hk' hd) (admissible_inv hk)
  obtain ⟨-, hScaledNBound, hTagCapacity, hFirstIndexCardBound, hFirstCostLeSize, hFirstSizeBound⟩ := absoluteHeight_iff.1 hb
  obtain ⟨w, hWMem, hw⟩ := C.inv _ _ _ _ m'
  obtain ⟨b, lb⟩ := exists_tagged_matrix_limit (p := p) hWMem
  obtain rfl : b = _ := (inv_eq_left_inv (taggedLimit_unique h3 (taggedLimit_mul lb l') fun M M0 _ => by
    rw [← adelic_map_one, ← castIntMatrix_one]; exact congruentMod_of_sameValueAt (hw M M0))).symm.trans (padic_inv_eq_of_admissible hb)
  have e : α' * δ * α⁻¹ * α = α' * δ := by rw [mul_assoc, admissible_inv_mul hk, mul_one]
  exact ⟨α', _, u', hk', m', t, e, ⟨absoluteHeight_iff.2 ⟨hp.pos, hScaledNBound, hTagCapacity, hFirstIndexCardBound, exists_int_eq_prime_smul_of_limit k l' hFirstCostLeSize, exists_int_eq_prime_smul_of_limit k lb hFirstSizeBound⟩, castIntMatrix_one ▸ eqv_of_congr three_pos
    (sameValueAt_trans (sameValueAt_symm (l' 3 three_pos (finiteness_branch_of_auxiliary_results h3))) (congruentMod_of_sameValueAt (C.wf _ _ _ _ m').2.2.1)), d, α, α', k, hk, hk', e⟩, fixes_invariants_of_tagged_limit h3 m' l'⟩

end PureShimura2.HeightCountStatement
