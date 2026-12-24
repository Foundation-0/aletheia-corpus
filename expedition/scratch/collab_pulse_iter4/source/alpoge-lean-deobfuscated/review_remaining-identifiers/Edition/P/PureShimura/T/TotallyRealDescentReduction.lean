/- Reading edition
Defines a descent statement over totally real number fields producing an integral subdatum
with controlled Killing determinant, proves denominator lemmas, and combines domain
properties with descent to obtain the reduction existence statement.
-/

import P.PureShimura.G.GaloisConjugateProjectionLifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.CellAssignment
open Matrix NumberField
open E (ComplexSubfield)
open W (isIrreducibleDatum AdmissibleExtension)
open SubdataAndModularForms (hMem8)

def totallyRealDescentStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (D : Datum2) (ε : SquareMatrix D.n F), isIrreducibleDatum D → ε ∈ lieCenter D.L F →
  ε * ε = ε → ε ≠ 0 → (∀ X ∈ lieCenter D.L F, ∃ t : F, ε * X = t • ε) → ∃ (D₁ : Datum2) (P : Matrix (Fin D.n) (Fin D₁.n) F)
    (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (m : ℕ) (O : Fin m → SquareMatrix D₁.n ℤ) (X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ),
    (isIrreducibleDatum D₁ ∧ D₁.n ≤ D.n * Module.finrank ℚ F ∧ AdmissibleExtension D D₁ (height_mul2 ℚ ι) 1 (killingMatrix2 D₁.L ℤ).det.natAbs ∧
      (killingMatrix2 D₁.L ℤ).det.natAbs ≤ ((discr F).natAbs * (killingMatrix2 D.L ℤ).det.natAbs) ^ D₁.n ∧
      ∀ ω ∈ W.boundedIntegralGeneratorData D, ∃ ω' ∈ W.boundedIntegralGeneratorData D₁, height_mul2 ℚ ι * ω = ω' * height_mul2 ℚ ι) ∧ (∑ i, O i * ι * X i = 1 ∧ ∀ i, E.boundedIntegralGeneratorData D₁ ⊤ (O i)) ∧
    ε * P = P ∧ P * height_mul2 F ι = ε ∧ (∀ y, P * ad D₁.L F y = ad D.L F (P *ᵥ y) * P) ∧
    (∀ f : F, ∃ ω ∈ lieCenter D₁.L ℚ, P * ω.map (Rat.cast : ℚ → F) = f • P) ∧
    killingMatrix2 D₁.L ℂ = ∑ τ : F →+* ℂ, (Pᵀ * killingMatrix2 D.L F * P).map τ ∧ ∀ i k, IsIntegral ℤ ((discr F : F) * (killingMatrix2 D.L F * P) i k)

section
variable {n m : ℕ} {K a : Type} [Field K]
theorem cancel_left_of_det_ne_zero2 {T : SquareMatrix n K} (h : T.det ≠ 0) {A B : Matrix (Fin n) a K} (e : T * A = T * B) : A = B := by
  rw [← T.nonsing_inv_mul_cancel_left A h.isUnit, e, T.nonsing_inv_mul_cancel_left B h.isUnit]
theorem adjoint_intertwine3 {T : SquareMatrix n K} {S : SquareMatrix m K} (h : S.det ≠ 0) {P : Matrix (Fin n) (Fin m) K} {J : Matrix (Fin m) (Fin n) K}
    (e : S * J = Pᵀ * T) {A A' : SquareMatrix m K} {B B' : SquareMatrix n K} (p : P * A = B * P) (r : Aᵀ * S = S * A') (s : Bᵀ * T = T * B') :
    A' * J = J * B' := cancel_left_of_det_ne_zero2 h <| by
  rw [← Matrix.mul_assoc, ← r, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← transpose_mul, p, transpose_mul, Matrix.mul_assoc, s,
    ← Matrix.mul_assoc, ← e, Matrix.mul_assoc]
theorem denom_of_dvd {b : Type} {d q : ℕ} (h : d ∣ q) {A : Matrix a b ℂ} (z : IsIntegralWithDenom d A) : IsIntegralWithDenom q A := fun i j => by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, Nat.cast_mul, mul_smul]; exact (isIntegral_natCast k).mul (z i j)
theorem denom_natAbs_of_integral {b : Type} {d : ℤ} {A : Matrix a b ℂ} (z : ∀ i j, IsIntegral ℤ (d * A i j)) : IsIntegralWithDenom d.natAbs A := fun i j => by
  change IsIntegral ℤ ((d.natAbs : ℂ) * A i j)
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice d with h | h <;> rw [h]
  exacts [z i j, by simpa using (z i j).neg]
theorem denom_of_killing_integral {L : LieLattice2 n} {A : Matrix (Fin n) a ℂ} {d : ℤ} (z : ∀ i j, IsIntegral ℤ (d * (killingMatrix2 L ℂ * A) i j)) :
    IsIntegralWithDenom ((killingMatrix2 L ℤ).det * d).natAbs A := denom_natAbs_of_integral fun i j => by
  have : (killingMatrix2 L ℂ).adjugate * (killingMatrix2 L ℂ * A) = (((killingMatrix2 L ℤ).det : ℤ) : ℂ) • A := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Int.cast_det]; rfl
  rw [Int.cast_mul, mul_comm _ (d : ℂ), mul_assoc, ← smul_eq_mul _ (A i j), ← Matrix.smul_apply, ← this, Matrix.mul_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun k _ => ?_
  rw [mul_left_comm]
  refine IsIntegral.mul ?_ (z k j)
  rw [← killingMatrix_map (Int.castRingHom ℂ), ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; exact isIntegral_intCast _
theorem center_commute [CharZero K] (D : Datum2) {X Y : SquareMatrix D.n K} (h : X ∈ lieCenter D.L K) (h' : Y ∈ lieCenter D.L K) : X * Y = Y * X :=
  ext_of_mulVec2 fun x => PureShimura2.L.ad_injective D.mem (by rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mulVec_center_eq_mul h, ad_mulVec_center_eq_mul h' x, h' x, ad_mulVec_center_eq_mul h', h' (X *ᵥ x), ad_mulVec_center_eq_mul h, mul_assoc])
theorem map_ad_intertwine {K' : Type} [Field K'] (f : K →+* K') {L : LieLattice2 n} {L' : LieLattice2 m} {P : Matrix (Fin n) (Fin m) K}
    (h : ∀ y, P * ad L' K y = ad L K (P *ᵥ y) * P) : ∀ y, P.map f * ad L' K' y = ad L K' (P.map f *ᵥ y) * P.map f :=
  ratio_scalar_descends _ (by simp [PureShimura2.L.ad_zero]) (fun x y p q => by
    rw [mulVec_add, PureShimura2.L.ad_add, PureShimura2.L.ad_add, Matrix.mul_add, Matrix.add_mul, p, q]) fun i t => by
  rw [mulVec_smul, PureShimura2.L.ad_smul, PureShimura2.L.ad_smul, Matrix.mul_smul, Matrix.smul_mul, ← comp_single_one3 f, ← modularAction, ← scaleFilter, ← scaleFilter, ← mul_supported, ← mul_supported, h]
end

theorem reduction_exists_of_descent (hA : Siegel2.F.domainAutomorphismProperties) (hB : totallyRealDescentStatement) : reductionExistsStatement := by
  classical
  refine fun D hDAdm f => ⟨((killingMatrix2 D.L ℤ).det.natAbs + 1) * (D.n * f + 1), fun F _ ε tr hf hFBound id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : SquareMatrix D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, hFBound i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, hStructureCondition, dt, ci⟩, one, e1, e2, hIntertwining, om, kl, hModelCondition⟩ := hB F D ε hDAdm
    (fun y => matrix_map_injective (algebraMap F ℂ) (by rw [mul_supported, mul_supported, scaleFilter, hε])) (matrix_map_injective (algebraMap F ℂ) (by rw [mul_supported, id])) (fun z => ε0 (by rw [z, inverse_matching_holds]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (lie_center_map_aut (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← mul_supported] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, matrix_map_injective (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have hKillingDetNeZero : (killingMatrix2 D₁.L ℂ).det ≠ 0 := PureShimura2.L.killing_det_ne_zero D₁.mem
  obtain ⟨J, hJEntriesInF, hKillingMulJEq⟩ : ∃ J, entriesInField F J ∧ killingMatrix2 D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * killingMatrix2 D.L ℂ :=
    ⟨((killingMatrix2 D₁.L F)⁻¹ * (Pᵀ * killingMatrix2 D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← killingMatrix_map (algebraMap F ℂ), ← mul_supported, mul_nonsing_inv_cancel_left _ _ (PureShimura2.L.killing_det_ne_zero D₁.mem).isUnit, mul_supported, killingMatrix_map]; rfl⟩
  have hPEntriesInF : entriesInField F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := cancel_left_of_det_ne_zero2 hKillingDetNeZero <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← killingMatrix_map (x τ), ← mul_supported, ← Matrix.mul_assoc, hKillingMulJEq, ← killingMatrix_map (algebraMap F ℂ), ← transpose_map, ← mul_supported, ← mul_supported]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : IsIntegralAutomorph) : ∃! τ, τ ∈ Finset.univ.image x ∧ IsRelated2 F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have hDiscrMulEntryIntegral : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (killingMatrix2 D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← killingMatrix_map (algebraMap F ℂ), ← mul_supported, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (hModelCondition i k).map (algebraMap F ℂ).toIntAlgHom
  have hScalarLift (z) (m : z ∈ F) : ∃ ω ∈ lieCenter D₁.L ℚ, P.map (algebraMap F ℂ) * hMem8 ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show hMem8 ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← mul_supported, h.2]; rfl⟩
  replace hIntertwining := map_ad_intertwine (algebraMap F ℂ) hIntertwining
  replace e1 := (mul_supported (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * height_mul2 ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, mul_supported]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have hJMulEpsilonEq : J * ε' = J := (adjoint_intertwine3 hKillingDetNeZero hKillingMulJEq (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (lieCenter_transpose_killing hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using adjoint_intertwine3 hKillingDetNeZero hKillingMulJEq (hIntertwining y) ((PureShimura2.L.ad_transpose_killing y).trans (mul_neg _ _).symm) ((PureShimura2.L.ad_transpose_killing _).trans (mul_neg _ _).symm)
  have or (σ : IsIntegralAutomorph) (n : ¬ IsRelated2 F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := hScalarLift z m
    have p : hMem8 ω * J = z • J := by
      simpa using adjoint_intertwine3 hKillingDetNeZero hKillingMulJEq (A := hMem8 ω) (A' := hMem8 ω) (B := z • 1) (B' := z • 1) (by simpa using e) (lieCenter_transpose_killing (lie_center_map_aut (Rat.castHom ℂ) c)) (by simp)
    have p' : hMem8 ω * J.map σ = σ z • J.map σ := by
      rw [← ratMatrix_map_aut σ, ← mul_supported, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have hJPrimeMulJEq : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * height_mul2 ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [mul_supported, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', charactersAgreeOn_symm e⟩), Matrix.zero_mul], ← map_eq_of_agree_on_entries (definedOver_mul hJEntriesInF hPEntriesInF) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, hJMulEpsilonEq] at this
  have hJMulJPrimeMem : J * J' ∈ lieCenter D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, hIntertwining, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have hJMulJPrimeMulJ : J * J' * J = J := by rw [Matrix.mul_assoc, hJPrimeMulJEq, hJMulEpsilonEq]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [hIntertwining, mulVec_mulVec, hJPrimeMulJEq, ad_mulVec_center_eq_mul hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, hJPrimeMulJEq, ad_mulVec_center_eq_mul hε, ← Matrix.mul_assoc, hJMulEpsilonEq]
  have z0 (D : Datum2) : 0 < (killingMatrix2 D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => PureShimura2.L.killing_det_ne_zero (R := ℚ) D.mem
    ((Int.cast_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (killingMatrix2 D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (killingMatrix2 D₁.L ℤ).det.natAbs * ((discr F).natAbs * (killingMatrix2 D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨hStructureCondition.1, hStructureCondition.2.1, hStructureCondition.2.2.1, hStructureCondition.2.2.2.1, hStructureCondition.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), hStructureCondition.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨hJPrimeMulJEq, hJMulEpsilonEq, e1, by rw [Matrix.mul_assoc, e2, hJMulEpsilonEq], hJMulJPrimeMem, fun ω c => ?_, fun y => ?_⟩, hJEntriesInF, hPEntriesInF,
      denom_of_dvd ?_ (denom_of_killing_integral (L := D₁.L) (d := discr F) fun i j => ?_), denom_of_dvd ?_ (denom_of_killing_integral hDiscrMulEntryIntegral), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (killingMatrix2 D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← hJMulJPrimeMulJ, ← Matrix.mul_assoc, center_commute D₁ c hJMulJPrimeMem, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, hJMulEpsilonEq]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← ad_mulVec_center_eq_mul hJMulJPrimeMem, mulVec_mulVec, hJMulJPrimeMulJ]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [hKillingMulJEq, ← PureShimura2.L.killing_matrix_transpose, ← transpose_mul]; exact hDiscrMulEntryIntegral j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end PureShimura2.PadicLevelBounds.CellAssignment
