/- Reading edition
Combines logarithmic derivative equations with polynomial size and height estimates to
control specialization of nonzero integer linear combinations of normalized solution
coordinates.
-/

module
public import P.Vojta.C.ContactFrameAtlasStatements
public import P.Vojta.C.CutWeightAndSizedElementBasics

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AtlasAssembly.CutWeightBasics
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

private theorem val_eq_of_mem4 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by simp [RationalPoint2.val, hx]

private theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_of_mem4 z z.A.zero_mem]; exact z.φ.map_zero

private theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_of_mem4 z z.A.one_mem]; exact z.φ.map_one

private theorem val_add10 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_of_mem4 z hx, val_eq_of_mem4 z hy, val_eq_of_mem4 z (z.A.add_mem hx hy)]
  exact z.φ.map_add ⟨x, hx⟩ ⟨y, hy⟩

private theorem val_mul22 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_of_mem4 z hx, val_eq_of_mem4 z hy, val_eq_of_mem4 z (z.A.mul_mem hx hy)]
  exact z.φ.map_mul ⟨x, hx⟩ ⟨y, hy⟩

private theorem val_intCast2 (n : ℤ) : z.val (n : K) = n := by
  rw [val_eq_of_mem4 z (intCast_mem z.A n), show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from
    Subtype.ext (by simp)]
  exact map_intCast z.φ n

private theorem val_sum3 {ι : Type} (s : Finset ι) (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_zero2 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      val_add10 z (hx i) (z.A.sum_mem fun j _ => hx j), ih]

private theorem val_inv11 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [val_zero2]
  have h := val_mul22 z hx hx'
  rw [mul_inv_cancel₀ h0, val_one2] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem det_mem_and_val_det5 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K)
    (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M' : Matrix κ κ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = z.A.subtype M'.det := by rw [RingHom.map_det]; rfl
  have h2 : z.φ.mapMatrix M' = M.map z.val := by
    ext i j; exact (val_eq_of_mem4 z (hM i j)).symm
  refine ⟨h1 ▸ (M'.det).2, ?_⟩
  rw [val_eq_of_mem4 z (h1 ▸ (M'.det).2), ← h2, ← RingHom.map_det]
  congr 1; exact Subtype.ext h1

private theorem derivation_sum_apply5 {ι : Type} [CharZero K] (s : Finset ι)
    (D : ι → Derivation ℚ K K) (x : K) : (∑ b ∈ s, D b) x = ∑ b ∈ s, D b x := by
  rw [show ⇑(∑ b ∈ s, D b) = ∑ b ∈ s, ⇑(D b) from map_sum Derivation.coeFnAddMonoidHom D s,
    Finset.sum_apply]
end Values

section TranscendenceBasisAlgSize
variable {σ : Type}

private theorem coeff_l1_norm_eq_sum_of_support_subset3 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    coeffNatAbsSum5 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem coeffL1Norm_add_le (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum5 (P + Q) ≤ coeffNatAbsSum5 P + coeffNatAbsSum5 Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset3 (MvPolynomial.support_add (p := P) (q := Q)),
    coeff_l1_norm_eq_sum_of_support_subset3 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_l1_norm_eq_sum_of_support_subset3 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le _ _

private theorem coeffL1Norm_sum_le {ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, coeffNatAbsSum5 (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNatAbsSum5]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffL1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_l1_norm_monomial_le (m : σ →₀ ℕ) (c : ℤ) : coeffNatAbsSum5 (monomial m c) ≤ c.natAbs := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset3 (MvPolynomial.support_monomial_subset (s := m) (a := c))]
  simp

private theorem small_sum_quadratic_monomials {ι : Type} [Fintype ι] (p q : ι → σ) (c : ι → ℤ) {X N : ℕ}
    (hN : 2 ≤ N) (hc : ∑ i, (c i).natAbs ≤ X ^ N) :
    Small2 X N (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i _ => (totalDegree_monomial_le _ _).trans ?_), ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simpa using hN
  · exact (coeffL1Norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => coeff_l1_norm_monomial_le _ _).trans hc)

private theorem aeval_sum_quadratic_monomials {K ι : Type} [CommRing K] [Fintype ι] (p q : ι → σ) (c : ι → ℤ)
    (y : σ → K) :
    aeval y (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) =
      ∑ i, (c i : K) * (y (p i) * y (q i)) := by
  simp [aeval_monomial, Finsupp.prod_add_index', pow_add]

private theorem add_self_le_two_pow2 (n : ℕ) : n + n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega

private theorem add_self_le_size (n : ℕ) : n + n ≤ size n := by
  exact (add_self_le_two_pow2 n).trans (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private theorem mul_self_le_pow_size {a L X : ℕ} (ha : a ≤ L) (hX : 2 ≤ X) : a * a ≤ X ^ size L := by
  calc a * a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + a) := (pow_add _ _ _).symm
    _ ≤ 2 ^ size L :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.add_le_add ha ha).trans (add_self_le_size L))
    _ ≤ X ^ size L := Nat.pow_le_pow_left hX _

private theorem endpoint_cut_weight_four_bound (a : ℕ) : endpointCutWeight a 3 + 3 * endpointCutWeight a 1 + 1 ≤ endpointCutWeight a 4 := by
  simp only [endpointCutWeight]
  have hc : 1000 ≤ 1000 * (a + 1) := by omega
  have h3 : 1000 * (a + 1) ≤ (1000 * (a + 1)) ^ 3 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h5 : (1000 * (a + 1)) ^ 3 * 1000 ≤ (1000 * (a + 1)) ^ 3 * (1000 * (a + 1)) :=
    Nat.mul_le_mul_left _ hc
  rw [pow_one, pow_succ _ 3]
  linarith
end TranscendenceBasisAlgSize

section Laws
variable {𝒢 : Germ ℚ}

private theorem locallyRealizable_mono2 {a X L k L' k' : ℕ} (h : 𝒢.Admissible4 a X L k) (ha : a ≤ L')
    (hle : L' + endpointCutWeight a k' ≤ L + endpointCutWeight a k) : 𝒢.Admissible4 a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  refine ⟨hs, ha, hX, fun H hHCond hS => hH H hHCond ⟨hS.1.trans (size_mono12 hle), hS.2.trans ?_⟩⟩
  exact Nat.pow_le_pow_right (by omega) (size_mono12 hle)

private theorem weightedSimplex_aeval (hGerm8 : GermBasicProperties) {a X L : ℕ} {ι : Type} [Fintype ι] {y : ι → 𝒢.K}
    {P : MvPolynomial ι ℤ} (hr : 𝒢.Admissible4 a X L 0) (hι : card ι ≤ 2 ^ a) (hy : ∀ l, 𝒢.weightedSimplex X L (y l))
    (hP : Small2 X (size L) P) : 𝒢.weightedSimplex X (L + endpointCutWeight a 1) (aeval y P) :=
  (hGerm8 ℚ 𝒢 a X L).2.2.2.1 ι y P hr.1 hr.2.1 hr.2.2.1 hι hy hP

private theorem weightedSimplex_inv (hGerm8 : GermBasicProperties) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.Admissible4 a X L 0)
    (hf : 𝒢.weightedSimplex X L f) :
    𝒢.weightedSimplex X (L + endpointCutWeight a 1) f⁻¹ :=
  weighted_simplex_mono (by have := hr.2.2.1; omega) le_rfl (by have := one_le_endpoint_cut_weight a 1; omega)
    ((hGerm8 ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).2

private theorem val_ne_zero_of_weightedSimplex (hGerm8 : GermBasicProperties) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.Admissible4 a X L 0)
    (hf : 𝒢.weightedSimplex X L f) (h0 : f ≠ 0) : 𝒢.z.val f ≠ 0 :=
  ((hGerm8 ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).1 h0
end Laws

private theorem log_height_normalized_sum_le {κ : Type} [Fintype κ] (y : κ → ℚ) (R : ℕ) (l : κ) (e : κ → ℤ)
    (he : ∀ i, |e i| ≤ R) (hNonzero : ∑ i, (e i : ℚ) * (y i / y l) ≠ 0) :
    logHeight₁ (∑ i, (e i : ℚ) * (y i / y l)) ≤ logHeight y + card κ * R := by
  classical
  have hR : 1 ≤ R := by
    by_contra h
    refine hNonzero (Finset.sum_eq_zero fun i _ => ?_)
    have := he i
    have : e i = 0 := abs_nonpos_iff.mp (by omega)
    simp [this]
  have hsum : ∑ i, (e i : ℚ) * (y i / y l) = (∑ i, (e i : ℚ) * y i) / y l := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  let A : Fin 2 × κ → ℤ := fun p => if p.1 = 0 then e p.2 else if p.2 = l then 1 else 0
  have hVecEq : ![∑ i, (e i : ℚ) * y i, y l] = fun j => ∑ i, ((Int.cast ∘ A) (j, i) : ℚ) * y i := by
    funext j; fin_cases j <;> simp [A]
  have hA1 : A (1, l) = 1 := by simp [A]
  have hgcd : Finset.univ.gcd A = 1 :=
    Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
      (hA1 ▸ Finset.gcd_dvd (Finset.mem_univ _))
  have : Nonempty κ := ⟨l⟩
  have hsup : (⨆ p, |A p|) ≤ R := ciSup_le fun p => by
    simp only [A]; split_ifs
    · exact he _
    · rw [abs_one]; exact_mod_cast hR
    · simp
  have hOneLeSup : 1 ≤ ⨆ p, |A p| := by
    have := le_ciSup (Set.finite_range fun p => |A p|).bddAbove (1, l)
    simpa [hA1] using this
  have hκ : 1 ≤ card κ := Fintype.card_pos
  have hLogHeightLe : logHeight (Int.cast ∘ A : Fin 2 × κ → ℚ) ≤ Real.log R := by
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd]
    exact Real.log_le_log (by exact_mod_cast (by omega : (0 : ℤ) < ⨆ p, |A p|))
      (by exact_mod_cast hsup)
  rw [hsum, logHeight₁_div_eq_logHeight, hVecEq]
  refine (logHeight_linearMap_apply_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.card_eq_fintype_card]
  have hpos : (0 : ℝ) < card κ * R := by positivity
  have hLogLe := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_mul (by positivity) (by positivity)] at hLogLe
  push_cast
  linarith

section Frame
variable {𝒢 : Germ ℚ} {a X L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {f : ι → 𝒢.K}
  {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {g : κ → 𝒢.K}

private theorem card_le_of_log_deriv_det_ne_zero {I : κ → ι}
    (hI : (ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I).det ≠ 0) :
    card κ ≤ card ι := by
  refine Fintype.card_le_of_injective I fun i j hij => ?_
  by_contra hNonzero
  exact hI (det_zero_of_column_eq hNonzero fun k => by simp [ratioMinorMatrix, hij])

private theorem exists_bounded_log_pairing_solution (hGerm8 : GermBasicProperties) (hDF : DualFrameNormalization) (hr : 𝒢.Admissible4 a X L 4)
    (hf : 𝒢.NonexceptionalSUnitValuationBound a X L f) (hWitness : 𝒢.GridBoundary X L v) (hg : ∀ i, 𝒢.weightedSimplex X L (g i)) (I : κ → ι)
    (hI : (ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I).det ≠ 0) :
    ∃ γ : κ → 𝒢.K, (∀ i, 𝒢.weightedSimplex X (L + endpointCutWeight a 3 + endpointCutWeight a 1) (γ i)) ∧
      𝒢.z.val ∘ γ = (ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
      ∀ i, logDerivPairing (f ∘ I) γ (v i) = g i := by
  have hX : 2 ≤ X := hr.2.2.1
  have hκ : card κ ≤ a := (card_le_of_log_deriv_det_ne_zero hI).trans hf.1
  have hmem : ∀ l, f l ∈ 𝒢.z.A := fun l => (hf.2 l).1.1
  have hInvMem : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.isLocal _ (hmem l) (hf.2 l).2
  have hNonzero : ∀ l, f l ≠ 0 := fun l h0 => (hf.2 l).2 (by rw [h0]; exact val_zero2 _)
  have hRegTwo : 𝒢.Admissible4 a X L 2 :=
    locallyRealizable_mono2 hr hr.2.1 (by have := endpoint_cut_weight_mono_right3 a (by norm_num : 2 ≤ 4); omega)
  have hvf : ∀ b l, v b (f l) ∈ 𝒢.z.A := fun b l =>
    ((hGerm8 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v b) hRegTwo (hf.2 l).1 fun i => hWitness.2 b i).1
  let M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (f (I k)) / f (I k)
  have hEntryMem : ∀ b k, M b k ∈ 𝒢.z.A := fun b k => by
    simp only [M, Matrix.of_apply, div_eq_mul_inv]; exact 𝒢.z.A.mul_mem (hvf b _) (hInvMem _)
  have hMapEq : M.map 𝒢.z.val = ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I := by
    ext b k
    simp only [M, Matrix.map_apply, Matrix.of_apply, ratioMinorMatrix, Germ.derivationEvalMatrix, Function.comp_apply,
      div_eq_mul_inv]
    rw [val_mul22 _ (hvf b _) (hInvMem _), val_inv11 _ (hmem _) (hInvMem _)]
  have hDetNe : logJacobianDet v (f ∘ I) ≠ 0 := by
    intro h0
    have h := (det_mem_and_val_det5 𝒢.z M hEntryMem).2
    rw [show M.det = logJacobianDet v (f ∘ I) from rfl, h0, val_zero2, hMapEq] at h
    exact hI h.symm
  obtain ⟨P, hP⟩ := hDF ℚ 𝒢 a X L κ (f ∘ I) v
    (locallyRealizable_mono2 hr hr.2.1 (by have := endpoint_cut_weight_mono_right3 a (by norm_num : 3 ≤ 4); omega))
    ⟨hκ, fun i => hf.2 (I i)⟩ hWitness hDetNe
  obtain ⟨hPMem, hMProp, -, -, hPCond, -⟩ := hP
  have hPMulM : P * M = 1 := by
    ext i k
    have h := hPCond i k
    simp only [Function.comp_apply, derivation_sum_apply5, Derivation.smul_apply, smul_eq_mul] at h
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← mul_div_assoc,
      ← Finset.sum_div, h]
    split_ifs <;> simp [hNonzero]
  have hMMulP : M * P = 1 := mul_eq_one_comm.mp hPMulM
  refine ⟨P *ᵥ g, fun i => ?_, ?_, fun j => ?_⟩
  · have hc : card (κ ⊕ κ) ≤ 2 ^ a := by
      rw [Fintype.card_sum]; exact (Nat.add_le_add hκ hκ).trans (add_self_le_two_pow2 a)
    have hL : L ≤ L + endpointCutWeight a 3 := Nat.le_add_right _ _
    have h := weightedSimplex_aeval hGerm8 (ι := κ ⊕ κ) (y := Sum.elim (P i) g)
      (P := ∑ b, monomial (Finsupp.single (Sum.inl b) 1 + Finsupp.single (Sum.inr b) 1) (1 : ℤ))
      (locallyRealizable_mono2 hr (hr.2.1.trans hL) (by have := endpoint_cut_weight_four_bound a; rw [endpoint_cut_weight_zero]; omega)) hc
      (fun o => by
        cases o with
        | inl b => exact hPMem i b
        | inr b => exact weighted_simplex_mono (by omega) le_rfl hL (hg b))
      (small_sum_quadratic_monomials _ _ _ (two_le_size5 _) ?_)
    · rw [aeval_sum_quadratic_monomials] at h
      simpa [Matrix.mulVec, dotProduct] using h
    · simpa using hκ.trans ((Nat.le_mul_self a).trans (mul_self_le_pow_size (hr.2.1.trans hL) hX))
  · funext i
    have hInvMap : P.map 𝒢.z.val = (ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.derivationEvalMatrix v f) I)⁻¹ := hMProp
    rw [← hInvMap]
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [val_sum3 _ _ _ fun b => 𝒢.z.A.mul_mem (hPMem i b).1 (hg b).1]
    exact Finset.sum_congr rfl fun b _ => val_mul22 _ (hPMem i b).1 (hg b).1
  · have h := congrFun (show M *ᵥ (P *ᵥ g) = g by rw [mulVec_mulVec, hMMulP, one_mulVec]) j
    simpa [logDerivPairing, M, Matrix.mulVec, dotProduct, mul_comm] using h

omit [DecidableEq κ] in
private theorem specialize_normalized_integer_sum (hGerm8 : GermBasicProperties) {R : ℕ} (hr : 𝒢.Admissible4 a X L 4) (hκ : card κ ≤ a)
    (hR : R ≤ a) {γ : κ → 𝒢.K} (hγ : ∀ i, 𝒢.weightedSimplex X (L + endpointCutWeight a 3 + endpointCutWeight a 1) (γ i)) (l : κ)
    (e : κ → ℤ) (he : ∀ i, |e i| ≤ R)
    (hNonzero : ∑ i, (e i : 𝒢.K) * (γ i / γ l) ≠ 0) :
    𝒢.weightedSimplex X (L + endpointCutWeight a 4) (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ≠ 0 ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) =
        ∑ i, (e i : ℚ) * (𝒢.z.val (γ i) / 𝒢.z.val (γ l)) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hc := endpoint_cut_weight_four_bound a
  have h1 := one_le_endpoint_cut_weight a 1
  set L₂ := L + endpointCutWeight a 3 + endpointCutWeight a 1
  have ha : a ≤ L₂ := hr.2.1.trans (by omega)
  have hinv := weightedSimplex_inv hGerm8 (locallyRealizable_mono2 hr ha (by rw [endpoint_cut_weight_zero]; omega)) (hγ l)
  have hy : ∀ o : Option κ, 𝒢.weightedSimplex X (L₂ + endpointCutWeight a 1) (o.elim (γ l)⁻¹ γ) := fun o => by
    cases o with
    | none => exact hinv
    | some i => exact weighted_simplex_mono (by omega) le_rfl (Nat.le_add_right _ _) (hγ i)
  have hs : Small2 X (size (L₂ + endpointCutWeight a 1))
      (∑ i, monomial (Finsupp.single (some i) 1 + Finsupp.single none 1) (e i)) := by
    refine small_sum_quadratic_monomials _ _ _ (two_le_size5 _) ?_
    refine le_trans ?_ (mul_self_le_pow_size (ha.trans (Nat.le_add_right _ _)) hX)
    calc ∑ i, (e i).natAbs ≤ ∑ _i : κ, R := Finset.sum_le_sum fun i _ => by
            have := he i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      _ = card κ * R := by simp
      _ ≤ a * a := Nat.mul_le_mul hκ hR
  have hreg := weightedSimplex_aeval hGerm8
    (locallyRealizable_mono2 hr (ha.trans (Nat.le_add_right _ _)) (by rw [endpoint_cut_weight_zero]; omega))
    (by rw [Fintype.card_option]; exact Nat.lt_two_pow_self.trans_le' (by omega)) hy hs
  rw [aeval_sum_quadratic_monomials] at hreg
  simp only [Option.elim] at hreg
  have heq : ∑ i, (e i : 𝒢.K) * (γ i * (γ l)⁻¹) = ∑ i, (e i : 𝒢.K) * (γ i / γ l) := by
    simp [div_eq_mul_inv]
  rw [heq] at hreg
  refine ⟨weighted_simplex_mono (by omega) le_rfl (by omega) hreg,
    val_ne_zero_of_weightedSimplex hGerm8 (locallyRealizable_mono2 hr (ha.trans (by omega)) (by rw [endpoint_cut_weight_zero]; omega)) hreg hNonzero, ?_⟩
  have hm : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1
  simp only [div_eq_mul_inv]
  rw [val_sum3 _ _ _ fun i => 𝒢.z.A.mul_mem (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_mul22 _ (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1), val_intCast2,
    val_mul22 _ (hm i) hinv.1, val_inv11 _ (hm l) hinv.1]
end Frame

theorem log_pairing_specialization_assembly : InverseJacobianHeightReduction := by
  intro hGerm8 hDF 𝒢 a X L R h ι κ _ _ _ f v g x V hr hR hf hWitness hg hH
  classical
  have key : ∀ I : κ → ι, (ratioMinorMatrix x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
      (∀ i, 𝒢.weightedSimplex X (L + endpointCutWeight a 3 + endpointCutWeight a 1) (γ i)) ∧
        𝒢.z.val ∘ γ = (ratioMinorMatrix x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
        ∀ i, logDerivPairing (f ∘ I) γ (v i) = g i :=
    fun I hI => exists_bounded_log_pairing_solution hGerm8 hDF hr hf hWitness hg I hI
  let Γ : (κ → ι) → κ → 𝒢.K := fun I =>
    if hI : (ratioMinorMatrix x V I).det ≠ 0 then (key I hI).choose else 0
  have hΓ : ∀ I (hI : (ratioMinorMatrix x V I).det ≠ 0), Γ I = (key I hI).choose := fun I hI => by
    simp [Γ, hI]
  let E := Finset.Icc (-(R : ℤ)) R
  let evalMap : (κ → ι) × κ × (κ → E) → 𝒢.K := fun t =>
    ∑ i, (((t.2.2 i : ℤ)) : 𝒢.K) * (Γ t.1 i / Γ t.1 t.2.1)
  let T := {t : (κ → ι) × κ × (κ → E) // (ratioMinorMatrix x V t.1).det ≠ 0 ∧ evalMap t ≠ 0}
  have hX : 2 ≤ X := hr.2.2.1
  have hE : ∀ (t : (κ → ι) × κ × (κ → E)) i, |((t.2.2 i : ℤ))| ≤ R := fun t i =>
    abs_le.mpr (Finset.mem_Icc.mp (t.2.2 i).2)
  have hnew : ∀ t : T, 𝒢.weightedSimplex X (L + endpointCutWeight a 4) (evalMap t.1) ∧ 𝒢.z.val (evalMap t.1) ≠ 0 ∧
      logHeight₁ (𝒢.z.val (evalMap t.1)) ≤ h + card κ * R := by
    intro ⟨⟨I, l, e⟩, hI, hNonzero⟩
    have hs := (key I hI).choose_spec
    have hκ : card κ ≤ a := (card_le_of_log_deriv_det_ne_zero hI).trans hf.1
    simp only [evalMap, hΓ I hI] at hNonzero ⊢
    obtain ⟨hreg, hRegBound, hRegEq⟩ :=
      specialize_normalized_integer_sum hGerm8 hr hκ hR hs.1 l (fun i => e i) (fun i => hE (I, l, e) i) hNonzero
    refine ⟨hreg, hRegBound, ?_⟩
    rw [hRegEq] at hRegBound ⊢
    have hy : 𝒢.z.val ∘ (key I hI).choose = _ := hs.2.1
    refine (log_height_normalized_sum_le (𝒢.z.val ∘ (key I hI).choose) R l (fun i => e i)
      (fun i => hE (I, l, e) i) hRegBound).trans ?_
    rw [hy]
    linarith [hH I hI]
  refine ⟨card T, fun k => evalMap ((Fintype.equivFin T).symm k).1, ⟨?_, fun k => ?_⟩, fun k => ?_,
    fun I hI => ?_⟩
  · rw [Fintype.card_fin]
    refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, E, Int.card_Icc]
    rw [show (R + 1 - -R : ℤ).toNat = 2 * R + 1 by omega, mul_pow]
    ring
  · exact ⟨(hnew _).1, (hnew _).2.1⟩
  · exact (hnew _).2.2
  · have hs := (key I hI).choose_spec
    refine ⟨(key I hI).choose, fun i => weighted_simplex_mono (by omega) le_rfl ?_ (hs.1 i), hs.2.1, hs.2.2, ?_⟩
    · have := endpoint_cut_weight_four_bound a; omega
    intro l e he
    by_cases hz : ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) = 0
    · exact Or.inl hz
    right
    let e' : κ → E := fun i => ⟨e i, Finset.mem_Icc.mpr (abs_le.mp (he i))⟩
    have hc : evalMap (I, l, e') = ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) := by
      simp [evalMap, e', hΓ I hI]
    refine ⟨Fintype.equivFin T ⟨(I, l, e'), hI, hc ▸ hz⟩, ?_⟩
    simp [hc]

end ArithmeticCore.V.AtlasAssembly
