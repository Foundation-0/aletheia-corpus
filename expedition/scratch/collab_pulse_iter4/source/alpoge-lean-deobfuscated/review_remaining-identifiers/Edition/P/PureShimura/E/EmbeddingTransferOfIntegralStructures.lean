/- Reading edition
Shows how an embedding between lattice data transports framework membership, denominator
divisibility and bounded denominators along intertwined matrices, and produces a ring
homomorphism intertwining the two centralizer representations.
-/

import P.PureShimura.C.CongruenceIntertwiningBoxSpans
import P.PureShimura.P.PullbackFormTransfer
import P.PureShimura.T.TotallyRealCentralizerFieldAndCongruence
import P.PureShimura.T.TotallyRealScalarRestriction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryField
open Matrix NumberField PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A PureShimura2.SubdataAndModularForms.U PureShimura2.ModularFunctionBounds PureShimura2.ModularFunctionBounds.GaloisTransferData PureShimura2.ModularFunctionBounds.SameWeightHeightLe Submodule
open scaleFactor5.SpanProjection (basePoint_mem)
open E.Estimates31 (ad_mulVec_of_mem mem_centralizer_iff3)
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector FrameworkConditions)
open NormedSpace (exp)
open scoped N.NilpotentOrbitDegeneration

variable {D' D E : Datum2} {K' K : Type} [Field K'] [Field K] [NumberField K'] [NumberField K] {ρ' : K' →+* SquareMatrix D'.n ℚ} {ρ : K →+* SquareMatrix D.n ℚ}
  {ω : K →+* SquareMatrix E.n ℚ} {j : K' →+* K} {α : Matrix (Fin D.n) (Fin D'.n) ℚ} {ι : Matrix (Fin E.n) (Fin D'.n) ℚ} {N X N' X' : ℕ}
  {β : SquareMatrix D'.n ℚ} {g : SquareMatrix E.n ℚ}
theorem comp_basisChange (b : AdmissibleExtension D' E ι N X) (i : D'.EquivariantBasisChanges D' β) (d : hasBoundedDenominator N' β) : AdmissibleExtension D' E (ι * β) (N * N') X :=
  ⟨denomBound_mul b.1 d, (rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 (scaleParameter.1 i.1))).trans b.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc], fun y m => by
    change realMatrix (ι * β) *ᵥ y ∈ _
    rw [ratMatrixToReal_mul, ← mulVec_mulVec]; exact b.2.2.2.1 _ (i.2.2.2 y m), b.2.2.2.2.1, b.2.2.2.2.2.trans (span_mono fun _ ⟨w, x, c, e⟩ =>
      ⟨w, β⁻¹ *ᵥ x, c, by rw [mulVec_mulVec _ (ι * β), Matrix.mul_assoc, mul_inv_cancel2 i, Matrix.mul_one, e]⟩)⟩
theorem framework_mem_of_intertwine (b : AdmissibleExtension D' E ι N X) (x : Intertwines3 ι g β) (m : realSquareMatrix β ∈ FrameworkConditions D') : realSquareMatrix g ∈ FrameworkConditions E := by
  obtain ⟨k, k1_2, k2⟩ := induction_on_exp_ad (P := fun h => ∃ k ∈ FrameworkConditions E, ∀ v, k *ᵥ realMatrix ι *ᵥ v = realMatrix ι *ᵥ h *ᵥ v) ⟨1, one_mem_component, by simp⟩
    (fun h u ⟨k, p, q⟩ => ⟨_, mul_mem_component p (exp_ad_mem_component (realMatrix ι *ᵥ u)), fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_exp_intertwine (realMatrix_ad_intertwine b.2.2.1 u), q]⟩) _ m
  refine (congrArg (· ∈ FrameworkConditions E) (show k = realMatrix g from hqMem3 fun v => (realSpan_le_iff (U := ⊤) (W := LinearMap.eqLocus k.mulVecLin (realMatrix g).mulVecLin)).2 (fun v _ =>
    gen b (P := ((LinearMap.eqLocus k.mulVecLin (realMatrix g).mulVecLin).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _))
      (fun w c u => ?_) v) mem_realSpan_top)).mp k1_2
  change k *ᵥ countable_algebraicClosure_rat _ = realMatrix g *ᵥ countable_algebraicClosure_rat _
  rw [realMatrix_mulVec_cast, x.modularAction c, ← realMatrix_mulVec_cast w, ← realMatrix_mulVec_cast w, mulVec_mulVec, ← commute_of_mem_framework k1_2 (centralizer_cast_slot c), ← mulVec_mulVec, ← realMatrix_mulVec_cast ι, k2, ← realMatrix_mulVec_cast ι, ← realMatrix_mulVec_cast β]
  rfl
theorem exists_power_transfer (w : boundedBasisAndDisplacement) (z : boundedIntegralKernelStatement) (n : ℕ) : ∃ c, ∀ (D' E : Datum2) ι X W y, withinBounds n W D' → withinBounds n W E → AdmissibleExtension D' E ι 1 X → PureShimura2.W.SubFamily D' W y →
    PureShimura2.W.SubFamily E (W ^ c) (reindexRat ι y) := by
  obtain ⟨c, p⟩ := exists_fixed_commuting_spanning_set w z n
  obtain ⟨d, q⟩ := subfamily_of_commuting_span w z n
  refine ⟨(n + c + 1) * d, fun D' E ι X W y o' o b s => ?_⟩
  obtain ⟨S, s1, s2, hSCondition⟩ := p D' W y (queryKey 1) o' s (mem_congruence_eq_one_add (M := 3) (one_mem _)).1 (denomBound_mono (denomBound_intCast _) (one_le_two.trans o.2.2.2))
    (by simp [reindexRat, queryKey])
  obtain ⟨A, rfl⟩ := exists_int_matrix_of_integral b.1
  have m := b.2.2.2.1 y s.1.1
  rw [pow_mul]
  refine q E _ _ ((realMatrix (height_mul2 A)).mulVecLin '' S) (o.mono (Nat.le_self_pow (by omega) W)) m ?_ ?_ ((span_image (realMatrix (height_mul2 A)).mulVecLin).ge (mem_map_of_mem hSCondition))
  · rintro _ ⟨a, h, rfl⟩
    obtain ⟨⟨u, rfl⟩, t⟩ := s1 h
    refine ⟨⟨A *ᵥ u, (castVec_mulVec2 A u).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm))⟩, ?_⟩
    rw [← domainPairMatrix_eq_quadForm] at t ⊢
    refine (le_mul_of_one_le_left (domainPairMatrix_nonneg m _) (Nat.one_le_cast.2 (hNormLeR o'.2.1))).trans ((pairForm_scaled_transport o'.2.1 o.2.1 b y _).trans_le ?_)
    rw [Nat.cast_pow]
    exact (mul_le_pow_add5 o.eq_zero_of_zsmul_eq_zero (natCast_le_pow2 o.1 o.eq_zero_of_zsmul_eq_zero) t (domainPairMatrix_nonneg s.1.1 _)).trans (pow_le_pow_of_le6 o.eq_zero_of_zsmul_eq_zero (Nat.le_succ _))
  · rintro _ ⟨a, h, rfl⟩ _ ⟨a', h', rfl⟩
    exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (realMatrix_ad_intertwine b.2.2.1 a).symm).trans ((mulVec_mulVec _ _ _).symm.trans
      ((congrArg _ ((s2 a h).2 a' h')).trans (mulVec_zero _))))
variable (ω ι) in
def GeneratesLattice : Prop := Set.range matrixCentralizer = (span ℤ {v | ∃ (b : 𝓞 K) (x : Vec2 D'.n ℤ), v = ω b *ᵥ ι *ᵥ matrixCentralizer x} : Set (Vec2 E.n ℚ))
theorem den_dvd_of_intertwine (r : Set.range ω = boundedIntegralGeneratorData E) (l : GeneratesLattice ω ι) (x : Intertwines3 ι g β) {q : ℕ} (d : ∀ i k, (β i k).den ∣ q) : ∀ i k, (g i k).den ∣ q :=
  localShiftPoint (fun x => l.le ⟨x, rfl⟩) (by
    rintro _ ⟨b, u, rfl⟩
    obtain ⟨y, e⟩ := coordWeight d u
    rw [x.modularAction (r.le ⟨_, rfl⟩), ← mulVec_smul, ← mulVec_smul]
    exact l.ge (subset_span ⟨b, y, congrArg (_ *ᵥ ι *ᵥ ·) e.symm⟩))
theorem boundedDenominator_of_intertwine (r : Set.range ω = boundedIntegralGeneratorData E) (l : GeneratesLattice ω ι) (x : Intertwines3 ι g β) (d : hasBoundedDenominator N β) : hasBoundedDenominator N g :=
  d.imp fun _ k => ⟨k.1, k.2.1, den_dvd_of_intertwine r l x k.2.2⟩
variable (s : isIrreducibleDatum D') (r' : Set.range ρ' = boundedIntegralGeneratorData D')
include s r'
theorem coordinateVector2 (r : Set.range ρ = boundedIntegralGeneratorData D) (b : AdmissibleExtension D' D α N X) (h : ∀ x, α * ρ' x = ρ (j x) * α) : IsGeneratingEquivariantEmbedding ρ' ρ j α :=
  ⟨growthRate.1 b.2.1, h, fun _ p => gen b fun w c x => by obtain ⟨f, rfl⟩ := r.ge c; exact p f x, fun t p =>
    let ⟨_, k⟩ := GaloisTransferData.ext s (s := t) fun w c => by obtain ⟨f, rfl⟩ := r'.ge c; exact p f
    (k D α N X b).imp fun _ q => ⟨q.1, fun f => q.2.1 _ (r.le ⟨f, rfl⟩)⟩⟩
theorem exists_ring_hom_conj (r : Set.range ρ = boundedIntegralGeneratorData D) (b : AdmissibleExtension D' D α N X) : ∃ j : K' →+* K, ∀ x, α * ρ' x = ρ (j x) * α :=
  have : Nonempty (Fin D'.n) := ⟨⟨0, hNormLeR s⟩⟩
  copyIndex (v := 1) (fun z => one_ne_zero (growthRate.1 b.2.1 (z.trans (mulVec_zero α).symm))) fun x => by
    obtain ⟨w, c, e⟩ := exists_centralizer_transport s b (r'.le ⟨x, rfl⟩)
    obtain ⟨f, rfl⟩ := r.ge c
    exact ⟨f, e⟩
variable (q : Set.range ω = boundedIntegralGeneratorData E) (b : AdmissibleExtension D' E ι N X) (h : ∀ x, ι * ρ' x = ω (j x) * ι)
include q b h
theorem etaOfScale (r : Set.range ρ = boundedIntegralGeneratorData D) (a : AdmissibleExtension D' D α N' X') (k : ∀ x, α * ρ' x = ρ (j x) * α) :
    ∃ η, E.EquivariantBasisChanges D η ∧ η * ι = α ∧ ∀ f, η * ω f = ρ f * η := by
  have B := coordinateVector2 s r' q b h
  obtain ⟨η, e1, e2, rfl, hEstimate12⟩ := exists_intertwiner B (coordinateVector2 s r' r a k)
  have c : ∀ f, ω f ∈ boundedIntegralGeneratorData E := fun f => q.le ⟨f, rfl⟩
  have c' : ∀ f, ρ f ∈ boundedIntegralGeneratorData D := fun f => r.le ⟨f, rfl⟩
  have m : ∀ x, η * ad E.L ℚ x = ad D.L ℚ (η *ᵥ x) * η := B.gen (LinearMap.eqLocus (mulLinearMap ℚ η ∘ₗ adLinear E.L ℚ)
    ((mulLinearMap ℚ).flip η ∘ₗ adLinear D.L ℚ ∘ₗ η.mulVecLin)) fun f u => show η * ad E.L ℚ _ = ad D.L ℚ (η *ᵥ _) * η by
      rw [ad_mulVec_of_mem (mem_centralizer_iff3.2 (c f)), mulVec_mulVec _ η, hEstimate12, ← mulVec_mulVec, ad_mulVec_of_mem (mem_centralizer_iff3.2 (c' f)), ← Matrix.mul_assoc, hEstimate12,
        Matrix.mul_assoc, Matrix.mul_assoc, mulVec_mulVec]
      refine congrArg _ (B.ext fun g => ?_)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (ω g), ← c g, Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc η, hEstimate12, Matrix.mul_assoc,
        ← Matrix.mul_assoc η, a.2.2.1, ← Matrix.mul_assoc, c' g, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc η, hEstimate12,
        Matrix.mul_assoc]
  refine ⟨η, ⟨growthRate.2 e1, by simpa using e2, m, fun x p => ?_⟩, rfl, hEstimate12⟩
  obtain ⟨v, -, rfl, -⟩ := exists_nonzero_coeff (b.2.2.2.1 _ basePoint_mem) p
  refine (congrArg (· ∈ D.X) (mulVec_exp_intertwine (realMatrix_ad_intertwine m v) _)).mpr (exp_ad_mem_hermitianDomain _ ?_)
  exact (congrArg (· ∈ D.X) ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) (ratMatrixToReal_mul η ι).symm))).mpr (a.2.2.2.1 _ basePoint_mem)
theorem exists_int_lift_of_reduction (i : D'.EquivariantBasisChanges D' β) (d : hasBoundedDenominator N' β) (c : ∀ w ∈ boundedIntegralGeneratorData D', w * β = β * w) : ∃ g, E.EquivariantBasisChanges E g ∧ Intertwines3 ι g β :=
  (etaOfScale s r' q b h q (comp_basisChange b i d) fun x => by rw [Matrix.mul_assoc, ← c _ (r'.le ⟨x, rfl⟩), ← Matrix.mul_assoc, h, Matrix.mul_assoc]).imp
    fun g p => ⟨p.1, p.2.1, fun w m => by obtain ⟨f, rfl⟩ := q.ge m; exact (p.2.2 f).symm⟩
theorem grading_rep (l : GeneratesLattice ω ι) {M : ℕ} (m0 : 0 < M) (d : 3 ∣ M) : ∀ γ' ∈ D'.level2 M, ∃ γ ∈ E.level2 M, queryKey γ * ι = ι * queryKey γ' := fun γ m => by
  obtain ⟨i, B, e⟩ := mem_congruence_eq_one_add m
  obtain ⟨g, g1, g2⟩ := exists_int_lift_of_reduction s r' q b h i (denomBound_intCast _) (congruence_commutes_with_centralizer d m)
  obtain ⟨g', -, hComp10⟩ := exists_int_lift_of_reduction s r' q b h (mem_congruence_eq_one_add (inv_mem m)).1 (denomBound_intCast _) (congruence_commutes_with_centralizer d (inv_mem m))
  have z : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨γ₁, p, rfl⟩ := exists_congruence_elem_of_eq (M := M) g1.2.2 (Intertwines3.eq b (g2.mul hComp10) .one2 (mul_inv_cast γ).1) (boundedDenominator_of_intertwine q l hComp10 (denomBound_intCast _))
    (boundedDenominator_of_intertwine q l ((g2.sub2 .one2).smul (M : ℚ)⁻¹) (by rw [e, add_sub_cancel_left, inv_smul_smul₀ z]; exact denomBound_intCast B))
    (by rw [smul_inv_smul₀ z, add_sub_cancel])
  exact ⟨γ₁, p, g2.1⟩
theorem leftLeaf (l : GeneratesLattice ω ι) {t' l' t} {B : ℕ} (e : t * ι = ι * t') (f : HasCompatibleGaloisLift D' B t' l') : ∃ l, HasCompatibleGaloisLift E B t l ∧ l * ι = ι * l' := by
  obtain ⟨β, ⟨i, m, d⟩, f⟩ := f
  obtain ⟨g, g1, g2⟩ := exists_int_lift_of_reduction s r' q b h i d (commute_of_cast_mem m)
  have u : g * t * g⁻¹ * g = g * t := by rw [Matrix.mul_assoc, mul_eq_one_comm.1 (mul_inv_cancel2 g1), Matrix.mul_one]
  refine ⟨_, ⟨g, ⟨g1, framework_mem_of_intertwine b g2 m, boundedDenominator_of_intertwine q l g2 d⟩, u⟩, ?_⟩
  rw [← Matrix.mul_one l', ← mul_inv_cancel2 i, ← Matrix.mul_assoc l', f, ← Matrix.mul_assoc ι, ← Matrix.mul_assoc ι, ← g2.1, Matrix.mul_assoc g ι,
    ← e, ← Matrix.mul_assoc g t]
  conv_rhs => rw [← u, Matrix.mul_assoc _ g, g2.1, Matrix.mul_assoc, Matrix.mul_assoc ι, mul_inv_cancel2 i, Matrix.mul_one]
omit s r' q b h
theorem branchSelector (w : boundedBasisAndDisplacement) (z : boundedIntegralKernelStatement) (saturation5 : PullbackFormTransfer) : SubdataAndModularForms.embeddingFactorizationBound := fun n => by
  classical
  obtain ⟨c, sp⟩ := exists_power_transfer w z n
  refine ⟨((n + 1) * n + 1) * (c + 1), fun D D' X l s s' k' => ?_⟩
  by_cases ne : ¬ ∃ α N, AdmissibleExtension D' D α N X
  · exact ⟨∅, 1, 1, Nat.zero_le _, one_pos, Nat.one_le_pow _ _ (by omega), one_pos, (hNormLeR s).trans_le l,
      fun α N b => (ne ⟨α, N, b⟩).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨α₀, N₀, b₀⟩ := not_not.1 ne
  have l' : D'.n ≤ D.n := b₀.2.1.ge.trans (rank_le_height _)
  obtain ⟨K, _, _, _, ρ, r, k1_2, k2, hLower, hFirstTerm⟩ := kerFixedField s
  obtain ⟨K', _, _, -, ρ', r', hChartBounds, -⟩ := kerFixedField s'
  have : Nonempty (Fin D'.n) := ⟨⟨0, hNormLeR s'⟩⟩
  have hInvFunLeftInverse := Function.leftInverse_invFun ρ'.injective
  choose E ι Y ω e1 _ e2 e3 hEstimate12 hRelBound hBounded19 using fun j : K' →+* K => E.Estimates31.exists_reduction_data s' (j ∘ Function.invFun ρ')
    (by rw [← ρ'.map_one, Function.comp, hInvFunLeftInverse, map_one]) fun a p a' p' => by
      obtain ⟨x, rfl⟩ := r'.ge p
      obtain ⟨x', rfl⟩ := r'.ge p'
      simp only [← map_add, ← map_mul, Function.comp, hInvFunLeftInverse _, and_self]
  replace hRelBound : ∀ j x, ι j * ρ' x = ω j (j x) * ι j := fun j x => by simpa only [Function.comp, hInvFunLeftInverse _] using hRelBound j _ (r'.le ⟨x, rfl⟩)
  obtain ⟨_, cd⟩ := card_ringHom_le_finrank2 K' K
  have hNatAbsLe : ∀ {a : ℤ}, |a| ≤ X → a.natAbs ≤ X + 2 := fun p => by rw [Int.abs_eq_natAbs] at p; omega
  have up : ∀ {W a b : ℕ}, a ≤ b → (W + 2) ^ a ≤ (W + 2) ^ b := Nat.pow_le_pow_right (by omega)
  have u1 : ∀ W a : ℕ, W + 2 ≤ (W + 2) ^ (a + 1) := fun W a => Nat.le_self_pow (by omega) _
  have hPowLeScaledPow : ∀ W : ℕ, (W + 2) ^ ((n + 1) * n + 1) ≤ (W + 2) ^ (((n + 1) * n + 1) * (c + 1)) := fun W => up (Nat.le_mul_of_pos_right _ c.succ_pos)
  refine ⟨(Finset.univ.filter fun j => (E j).n = D.n).image fun j => ⟨E j, ι j⟩, (killingMatrix2 D.L ℤ).det.natAbs, D.n / D'.n,
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans (cd.trans (hChartBounds.trans (l'.trans l)))), Int.natAbs_pos.2 hLower,
    (hNatAbsLe b₀.2.2.2.2.1).trans ((u1 _ _).trans (hPowLeScaledPow X)), Nat.div_pos l' (hNormLeR s'), (Nat.div_le_self _ _).trans l, fun α N b d => ?_, fun p m => ?_⟩
  · obtain ⟨j, hj⟩ := exists_ring_hom_conj s' r' r b
    obtain ⟨η, i, rfl, t⟩ := etaOfScale s' r' (hEstimate12 j) (e2 j) (hRelBound j) r b hj
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, i.2.1⟩), η, i, rfl, localShiftPoint (fun x => (hBounded19 j).le ⟨x, rfl⟩) ?_⟩
    rintro _ ⟨a, x, rfl⟩
    obtain ⟨y, e⟩ := coordWeight d x
    obtain ⟨A, f⟩ := hFirstTerm _ ((killingMatrix2 D.L ℤ).det.sign • a).isIntegral_coe
    refine ⟨A *ᵥ y, (map_comp_mulVec2 (Int.castRingHom ℚ) A y).trans ((congrArg₂ _ f e).trans ?_)⟩
    rw [mulVec_mulVec _ η, t, ← mulVec_mulVec _ (ρ _) η, mulVec_mulVec _ η, map_zsmul (algebraMap _ K), smul_smul, Int.mul_sign_self, map_zsmul,
      smul_mulVec, mulVec_smul, Nat.cast_mul, mul_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul ℚ (Int.natAbs _)]
    rfl
  obtain ⟨j, m', rfl⟩ := Finset.mem_image.1 m
  replace m := (Finset.mem_filter.1 m').2
  have hAbsDetLe : ∀ B, |(killingMatrix2 (E j).L ℤ).det| ≤ ((X + B + 2) ^ ((n + 1) * n + 1) : ℕ) := fun B => (e2 j).2.2.2.2.1.trans (Nat.cast_le.2 ((e3 j).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul (k2.trans ((Nat.pow_le_pow_left (hNatAbsLe b₀.2.2.2.2.1) _).trans (up (k1_2.trans l)))) (hNatAbsLe k')) _).trans
      ((pow_mul (X + 2) (n + 1) _).ge.trans ((up ((Nat.mul_le_mul_left _ (m.trans_le l)).trans (Nat.le_succ _))).trans
        (Nat.pow_le_pow_left (by omega) _))))))
  rw [show D.n / D'.n = (E j).n / D'.n by rw [m]]
  refine ⟨e1 j, m, ⟨(e2 j).1, (e2 j).2.1, (e2 j).2.2.1, (e2 j).2.2.2.1, (hAbsDetLe 0).trans (Nat.cast_le.2 (hPowLeScaledPow X)), (e2 j).2.2.2.2.2⟩,
    fun t' t B l₀ y x f e p => ?_, (saturation5 _ D' _ 1 _ (e1 j) s' (e2 j)).imp fun J p => ⟨p.1, fun M k r z Δ a =>
      ⟨fun i => p.2.1 M M k _ a.pos.2.2.1 (grading_rep s' r' (hEstimate12 j) (e2 j) (hRelBound j) (hBounded19 j) a.pos.2.1 a.pos.2.2.1) (a.coordForm i),
        fun M' k' f => p.2.2 M k r z Δ M' k' f a⟩⟩⟩
  obtain ⟨l₁, ⟨g, ⟨g1, g2, hComp10⟩, hGWitness⟩, hLeafBound⟩ := leftLeaf s' r' (hEstimate12 j) (e2 j) (hRelBound j) (hBounded19 j) (x 0).1 f
  have t := u1 (X + B) ((n + 1) * n)
  refine ⟨l₁, ⟨g, ⟨g1, g2, denomBound_mono hComp10 (le_trans (by omega) (hPowLeScaledPow _))⟩, hGWitness⟩, ?_, mono27 (sp D' _ _ _ _ y
    ⟨l'.trans l, s', k'.trans (Nat.cast_le.2 (by omega)), by omega⟩ ⟨m.trans_le l, e1 j, hAbsDetLe B, by omega⟩ (e2 j) (mono27 p (by omega)))
    ((pow_mul _ _ _).ge.trans (up (Nat.mul_le_mul_left _ c.le_succ)))⟩
  change realMatrix l₁ *ᵥ realMatrix (ι j) *ᵥ y = _
  rw [mulVec_mulVec, ← ratMatrixToReal_mul, hLeafBound, ratMatrixToReal_mul, ← mulVec_mulVec]
  exact congrArg _ e

end PureShimura2.BinaryField
