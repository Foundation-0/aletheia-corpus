/- Reading edition
Reduces existence of valuation frames over ℚ to an integral Jacobian bound and a matrix
normalization principle, using derivation extension along algebraic extensions and
integrality inside valuation rings.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.Hypersurfaces.V.ValuationFramesFromLogDerivatives
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.K.FrameReduction2
open Matrix IntermediateField Set SmoothHypersurfaces2 SmoothHypersurfaces2.LogDerivativeFrames DerivationHeights.Frame2.J
open Coordinates4 (Qbar)

theorem up {k K L ι κ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Fintype ι] [Fintype κ] (a x : ι → K) (b y : κ → K) (h : ∀ D : Derivation k K K, ∑ i, a i * D (x i) = ∑ i, b i * (D (y i) / y i))
    (D : Derivation k L L) : ∑ i, algebraMap K L (a i) * D (algebraMap K L (x i)) =
      ∑ i, algebraMap K L (b i) * (D (algebraMap K L (y i)) / algebraMap K L (y i)) := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 fun l => ?_)
  have := h (l.compDer (D.compAlgebraMap K))
  simp only [div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, map_sub, map_sum, map_smul, smul_eq_mul] at this ⊢
  exact sub_eq_zero.2 this
theorem exists_derivation_over_algebraic (hDerivationCriteria : DerivationCriteria) {k Q K : Type} [Field k] [CharZero k] [Field Q] [Field K] [Algebra k Q] [Algebra k K] [Algebra Q K]
    [IsScalarTower k Q K] [Algebra.IsAlgebraic k Q] (D : Derivation k K K) : ∃ D' : Derivation Q K K, ∀ x, D' x = D x := by
  have : ∀ c, D (algebraMap Q K c) = 0 := fun c => ((hDerivationCriteria k K).1 ∅ _).1
    (((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap (A := K)).tower_top _) D fun _ h => h.elim
  exact ⟨Derivation.mk' { toFun := D, map_add' := D.map_add, map_smul' := fun c x => by simp [Algebra.smul_def, this] } D.leibniz,
    fun _ => rfl⟩
theorem mem_of_isIntegral_of_algebraMap_mem {A L : Type} [CommRing A] [Field L] [Algebra A L] (O : ValuationSubring L) (h : ∀ a, algebraMap A L a ∈ O) {x : L}
    (hx : IsIntegral A x) : x ∈ O := by
  letI : Algebra A O := ((algebraMap A L).codRestrict O h).toAlgebra
  have : IsScalarTower A O L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  exact y.2
theorem valuation_eq_one_iff_mem_and_inv_mem4 {L : Type} [Field L] (O : ValuationSubring L) {z : L} (h : z ≠ 0) : O.valuation z = 1 ↔ z ∈ O ∧ z⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h)), le_antisymm_iff]

theorem exists_frame_with_integral_scaling (o : ImportedAssumptions) (hIntegrality7 : UniformIntegralityBound) (hMatrixReduction : ∀ {L : Type} [Field L] (O : ValuationSubring L) {p q : ℕ} (T : Matrix (Fin p) (Fin q) L)
      (S : Matrix (Fin q) (Fin p) L), T * S = 1 → ∃ (I : Fin p → Fin q) (M : Matrix (Fin p) (Fin p) L),
        M * T.submatrix id I = 1 ∧ ∀ b i, (M * T) b i ∈ O)
    (k K K' : Type) [Field k] [CharZero k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra k Qbar] [Algebra Qbar K']
    [Algebra K K'] [Algebra K' (AlgebraicClosure K)] [IsScalarTower k Qbar K'] [IsScalarTower k K K']
    [IsScalarTower k K' (AlgebraicClosure K)] [IsScalarTower K K' (AlgebraicClosure K)] [Algebra.IsAlgebraic k Qbar]
    (top : adjoin Qbar (range (algebraMap K K')) = ⊤) (p m : ℕ) (𝒯 : Set (Set K)) (τ : Fin p → K) (π : (Fin m → Fin p) → K)
    (fg : UniformBounds2.FinitelyGeneratedExtension k K) (fin : 𝒯.Finite) (hT : ∀ T ∈ 𝒯, T.Finite ∧ adjoin k T = ⊤) (hIndep80 : AlgebraicIndependent k τ) (hPiNe11 : π ≠ 0)
    (fr : ∀ O : ValuationSubring K, Over k O → hasIntegralLogTensorExpansion k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π) :
    ∃ (M : ℕ) (f : K), f ≠ 0 ∧ ∀ O : ValuationSubring K, Over k O →
      ∃ ρ, Frame k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * one2 τ i * ρ ^ M ∈ O := by
  classical
  have hDerivationCriteria := o.latticeInput
  have gen : ∀ (S : Set K) (S' : Set K'), adjoin k S = ⊤ → algebraMap K K' '' S ⊆ S' → adjoin Qbar S' = ⊤ := fun S S' h l =>
    top_le_iff.1 (top ▸ adjoin_le_iff.2 (by
      rintro _ ⟨x, rfl⟩
      exact (adjoin_le_iff (T := ((adjoin Qbar S').restrictScalars k).comap (IsScalarTower.toAlgHom k K K'))).2
        (fun s q => subset_adjoin Qbar S' (l ⟨s, q, rfl⟩)) (h ▸ mem_top : x ∈ adjoin k S)))
  choose q P A z D h1 h2 using fun T : 𝒯 => o.chartChoice k K T (hT _ T.2).1 (hT _ T.2).2
  have := fin.fintype
  let e := (Fintype.equivFin (Σ T : 𝒯, Fin (q T))).symm
  let B := fun x : Σ T : 𝒯, Fin (q T) => Algebra.adjoin Qbar (algebraMap K K' '' A x.1 x.2)
  have hFracRing : ∀ x, IsFractionRing (B x) K' := fun x => IsFractionRing.of_field _ _ fun y => by
    obtain ⟨a, p, b, q, rfl⟩ := (mem_adjoin_iff_div).1
      (gen _ _ (hT _ x.1.2).2 (image_mono (h1 x.1 x.2).2.1) ▸ mem_top : y ∈ adjoin Qbar (algebraMap K K' '' A x.1 x.2))
    exact ⟨⟨a, p⟩, ⟨b, q⟩, rfl⟩
  obtain ⟨M, f, M0, hf, c1, c2⟩ := hIntegrality7 K' p m _ (fun ν => B (e ν)) (fun a => algebraMap K K' (τ a)) (fun I => algebraMap K K' (π I))
    (by
      obtain ⟨S, h⟩ := fg
      exact ⟨S.image (algebraMap K K'), gen S _ h (Finset.coe_image).ge⟩)
    (fun ν => by
      obtain ⟨S, h⟩ := (h1 (e ν).1 (e ν).2).1
      refine ⟨S.image (algebraMap K K'), le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)⟩
      · rw [Finset.coe_image, ← h]
        exact image_mono Algebra.subset_adjoin
      · rintro _ ⟨x, hx, rfl⟩
        rw [Finset.coe_image]
        exact Algebra.adjoin_le (S := ((Algebra.adjoin Qbar (algebraMap K K' '' S)).restrictScalars k).comap
          (IsScalarTower.toAlgHom k K K')) (fun s q => Algebra.subset_adjoin (R := Qbar) ⟨s, q, rfl⟩) (h ▸ hx : x ∈ Algebra.adjoin k S))
    ((hIndep80.map' (f := IsScalarTower.toAlgHom k K K') (algebraMap K K').injective).extendScalars Qbar)
    (fun h => hPiNe11 (funext fun I => (map_eq_zero _).1 (congrFun h I))) fun O hOMem4 => by
      obtain ⟨q', y, t, a1, a2, a3⟩ := fr (O.comap (algebraMap K K')) fun a => by
        rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k Qbar K']
        exact hOMem4 _
      refine ⟨q', fun i => algebraMap K K' (y i), fun a i => algebraMap K K' (t a i), fun i => ⟨(map_ne_zero _).2 (a1 i).1,
        fun ⟨ν, h⟩ => ?_⟩, fun D a => ?_, fun i I => ?_⟩
      · have := (valuation_eq_one_iff_mem_and_inv_mem4 _ (a1 i).1).1 ((a1 i).2 ⟨_, (e ν).1.2, fun s r => h (Algebra.subset_adjoin ⟨s, (h1 _ _).2.1 r, rfl⟩)⟩)
        exact (valuation_eq_one_iff_mem_and_inv_mem4 _ ((map_ne_zero _).2 (a1 i).1)).2 ⟨this.1, map_inv₀ (algebraMap K K') (y i) ▸ this.2⟩
      · simpa using up (fun _ : Unit => 1) (fun _ => τ a) (t a) y (fun D => by simpa using a2 D a) (D.restrictScalars k)
      · have := a3 i I
        rw [ValuationSubring.mem_comap] at this
        simpa [multilinearContract, one_algebra_map] using this
  have hTower := IsScalarTower.algebraMap_apply K K' (AlgebraicClosure K)
  simp only [one_algebra_map] at c1 c2
  obtain ⟨r, g, hg, hn⟩ := o.radiusInput k K p M τ (algebraMap K' _ f) M0 ((map_ne_zero _).2 hf) hIndep80.ne_zero
  refine ⟨r, g, hg, fun O hOMem4 => hn O _ ?_⟩
  rintro O' rfl i
  have hOver : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact hOMem4 a
  have hOverComap : Over Qbar (O'.comap (algebraMap K' _)) := fun a => mem_of_isIntegral_of_algebraMap_mem (A := k) _ (fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hOver c) ((Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap (A := K')).isIntegral
  by_cases c : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨T, t1, t2⟩ := c
    obtain ⟨ν, hν⟩ := h2 ⟨T, t1⟩ _ hOMem4 t2
    obtain ⟨-, -, hTLeft, hTRight⟩ := h1 ⟨T, t1⟩ ν
    have hC2 := c2 (e.symm ⟨⟨T, t1⟩, ν⟩)
    rw [e.apply_symm_apply] at hC2
    simp only [B] at hC2
    generalize z ⟨T, t1⟩ ν = z, D ⟨T, t1⟩ ν = D at hTLeft hTRight
    obtain ⟨δ, hδ⟩ := (hDerivationCriteria k K).2.1 p τ hIndep80
    obtain ⟨I, N, e1, e2⟩ := hMatrixReduction O' (of fun a i => algebraMap K _ (D i (τ a))) (of fun i b => algebraMap K _ (δ b (z i))) (by
      ext a b
      have := congrArg (algebraMap K (AlgebraicClosure K)) (((hDerivationCriteria k K).2.2 K).2 _ z D hTLeft.tb hTLeft.dual (δ b) (τ a))
      simpa [hδ, mul_apply, one_apply, apply_ite (algebraMap K (AlgebraicClosure K)), eq_comm] using this)
    have ex : ∀ b, ∃ D' : Derivation Qbar K' K', ∀ x, D' (algebraMap K K' x) = algebraMap K K' (D (I b) x) := fun b => by
      obtain ⟨D₁, h⟩ := ((hDerivationCriteria k K').2.2 K).1 (D (I b))
      obtain ⟨D₂, h'⟩ := exists_derivation_over_algebraic (Q := Qbar) hDerivationCriteria D₁
      exact ⟨D₂, fun x => (h' _).trans (h x)⟩
    choose D' hD using ex
    have w := mem_of_isIntegral_of_algebraMap_mem (O'.comap (algebraMap K' _)) (fun ⟨a, h⟩ => by
      show a ∈ _
      induction h using Algebra.adjoin_induction with
      | mem x h =>
        obtain ⟨x, h, rfl⟩ := h
        rw [ValuationSubring.mem_comap, ← hTower]
        exact hν h
      | algebraMap c => exact hOverComap c
      | add x y _ _ u v => exact add_mem u v
      | mul x y _ _ u v => exact mul_mem u v) (hC2 D' (fun b a h => by
      induction h using Algebra.adjoin_induction with
      | mem x h =>
        obtain ⟨x, h, rfl⟩ := h
        exact Algebra.subset_adjoin ⟨_, (hTRight _).2.2 x h, (hD b x).symm⟩
      | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
      | add x y _ _ u v => rw [map_add]; exact add_mem u v
      | mul x y s t u v => rw [Derivation.leibniz]; exact add_mem (mul_mem s v) (mul_mem t u)) i)
    refine has_log_derivative_frame_of_fintype z (fun b i => _ * algebraMap K _ (z i)) N (fun i => ⟨hTLeft.tb.1.ne_zero i, fun _ =>
      (valuation_eq_one_iff_mem_and_inv_mem4 _ (hTLeft.tb.1.ne_zero i)).2 ⟨hν (hTRight i).1, hν (hTRight i).2.1⟩⟩) (fun b i => mul_mem (e2 b i) (hν (hTRight i).1)) (fun D₁ b => ?_) ?_
    · simp only [((hDerivationCriteria k _).2.2 K).2 _ z D hTLeft.tb hTLeft.dual D₁ (τ _), mul_assoc, mul_apply, of_apply, Finset.mul_sum, Finset.sum_mul,
        mul_div_cancel₀ _ ((map_ne_zero (algebraMap K (AlgebraicClosure K))).2 (hTLeft.tb.1.ne_zero _))]
      exact Finset.sum_comm
    · rw [← map_pow]
      refine (O'.valuation_le_iff _ _).2 ⟨⟨_, w⟩, ?_⟩
      have d := congrArg det e1
      rw [det_mul, det_one, ← det_transpose (submatrix _ _ _), mul_comm] at d
      have d' : algebraMap K' (AlgebraicClosure K) (map_log_jacobian_det D' fun a => algebraMap K K' (τ a)) * N.det = 1 := by
        rw [← d, map_log_jacobian_det, RingHom.map_det]
        congr 2
        ext a b
        simp [hD, ← hTower]
      simp only [map_mul, map_pow, ← hTower]
      rw [mul_assoc, ← mul_pow, d', one_pow, mul_one]
  · obtain ⟨y, N, v2, v1⟩ := c1 _ hOverComap
    choose q' z c' c1 hC2 using fun b => o.valuationResult k K O' (algebraMap K' _ (y b)) hOver
    refine has_log_derivative_frame_of_fintype (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c' x.1 x.2 else 0)
      (N.map (algebraMap K' _)) (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h c⟩) (fun b x => ?_)
      (fun D b => (Eq.trans ?_ (hC2 b D)).trans (sum_eq_sigma_sum_of_row c' (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) ?_
    · split_ifs
      · exact (c1 x.1 x.2).2
      · exact O'.zero_mem
    · simpa [← hTower] using up (N b) (fun a => algebraMap K K' (τ a)) (fun _ : Unit => 1) (fun _ => y b) (fun D => by
        obtain ⟨D₂, h⟩ := exists_derivation_over_algebraic (Q := Qbar) hDerivationCriteria D
        simpa [h] using (v2 b).2 D₂) D
    · have := v1 i
      rw [← map_pow] at this ⊢
      obtain ⟨x, hx⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 this
      refine (O'.valuation_le_iff _ _).2 ⟨⟨_, x.2⟩, ?_⟩
      have := congrArg (algebraMap K' (AlgebraicClosure K)) hx
      rw [map_mul, map_mul, map_pow, RingHom.map_det, ← hTower] at this
      exact this

theorem top (o : ImportedAssumptions) (hIntegrality7 : UniformIntegralityBound) (hMatrixReduction : ∀ {L : Type} [Field L] (O : ValuationSubring L) {p q : ℕ} (T : Matrix (Fin p) (Fin q) L)
      (S : Matrix (Fin q) (Fin p) L), T * S = 1 → ∃ (I : Fin p → Fin q) (M : Matrix (Fin p) (Fin p) L),
        M * T.submatrix id I = 1 ∧ ∀ b i, (M * T) b i ∈ O) : RationalFrameIntegrality := by
  intro K _ _
  have al : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  letI : Algebra Qbar (AlgebraicClosure K) := (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := AlgebraicClosure K)).toRingHom.toAlgebra
  let K' := adjoin Qbar (range (algebraMap K (AlgebraicClosure K)))
  letI : Algebra K K' := ((algebraMap K (AlgebraicClosure K)).codRestrict K' fun x => subset_adjoin _ _ ⟨x, rfl⟩).toAlgebra
  letI : Algebra ℚ K' := ((algebraMap K K').comp (algebraMap ℚ K)).toAlgebra
  exact @exists_frame_with_integral_scaling o hIntegrality7 hMatrixReduction ℚ K K' _ _ _ _ _ _ _ _ _ _ (IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _))
    (IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)) (IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _))
    (IsScalarTower.of_algebraMap_eq fun _ => rfl) al (lift_injective K' (by
      rw [lift_adjoin, lift_top, ← range_comp]
      rfl))
end ProjectiveVarieties2.K.FrameReduction2
