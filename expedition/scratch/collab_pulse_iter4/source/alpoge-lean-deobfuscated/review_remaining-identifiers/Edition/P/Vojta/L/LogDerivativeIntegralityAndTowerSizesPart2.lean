/- Reading edition
Proves integrality of log-derivative combinations in valuation subrings, an elimination
identity for log-derivative determinants, row independence facts, and elementary
inequalities for an iterated tower size function.
-/

module
import P.Vojta.E.EndpointWeightAndGermBasicsPart2
public import P.Vojta.L.LogDerivativeCorrectionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.LogDerivativeIntegrality
open Matrix ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly
open Fintype (card)
open ArithmeticCore.UniformSelection.PolyNorms (Small2)

theorem sum_smul_derivation_apply6 {A : Type} [Field A] [CharZero A] {ι : Type} [Fintype ι]
    (c : ι → A)
    (d : ι → Derivation ℚ A A) (x : A) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := A) (M := A))
    (fun i => c i • d i) Finset.univ) x
  simpa only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply,
    smul_eq_mul] using h

def trivialValuationCharData {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (n : ℕ)
    (hValNat4 : ∀ j : ℕ, 0 < j → j ≤ n → O.valuation (j : Ω) = 1) : ValuationCharData O n where
  H := {x | x ≠ 0}
  ch := fun _ => 0
  ne_zero := fun h => h rfl
  unit := fun y hy => ⟨fun h => by simp [show y = 0 from h] at hy, by simp⟩
  mul := fun y hy y' hy' => ⟨mul_ne_zero hy hy', by simp⟩
  inv := fun y hy => inv_ne_zero hy
  root := fun y j hj _ hy h => hy (by simp [h, zero_pow hj.ne'])
  integral := fun _ _ => O.zero_mem
  nat := hValNat4

theorem logDeriv_residual_mem_valuationSubring {F : Type} [Field F] (𝒢 : Germ F) {b r N : ℕ} {γ ι : Type}
    {y : γ → 𝒢.K} {t : Fin r → 𝒢.K} {ξ : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K}
    {f : Fin N → 𝒢.K} (hRelated3 : 𝒢.ControlsDerivationCorrections b y t ξ v f) (hξ : ∀ l, ξ l ≠ 0)
    (hlift : TensorValuationExtension.DerivationStatement) (D : Derivation ℚ 𝒢.K 𝒢.K) (I' : Fin r → ι)
    (W : Fin r → ι → 𝒢.K) (hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (I' k)) / ξ (I' k) * W k l)
    (O : ValuationSubring (AlgebraicClosure 𝒢.K))
    (hValNat4 : ∀ j : ℕ, 0 < j → j ≤ b → O.valuation (j : AlgebraicClosure 𝒢.K) = 1)
    (hf : ∀ m, algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (D (f m) / f m) ∈ O)
    (hWMem20 : ∀ k l, algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (W k l) ∈ O) (l : ι) :
    algebraMap 𝒢.K (AlgebraicClosure 𝒢.K)
      (D (ξ l) / ξ l - ∑ k, D (ξ (I' k)) / ξ (I' k) * W k l) ∈ O := by
  classical
  set φ := algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) with hφ
  obtain ⟨D', hD'⟩ := hlift 𝒢.K D
  choose v' hv' using fun i => hlift 𝒢.K (v i)
  simp only [← hφ] at hD' hv'
  by_contra hg
  set g := φ (D (ξ l) / ξ l - ∑ k, D (ξ (I' k)) / ξ (I' k) * W k l) with hgDef
  have hg0 : g ≠ 0 := fun h => hg (h ▸ O.zero_mem)
  have hπ : O.valuation g⁻¹ < 1 := by
    have h1 : ¬ O.valuation g ≤ 1 := fun h => hg ((O.valuation_le_one_iff g).mp h)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge h1)
  have hValLt : ∀ x : 𝒢.K, φ x ∈ O → O.valuation (g⁻¹ * φ x) < 1 := fun x hx => by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hπ ((O.valuation_le_one_iff _).mpr hx)
  obtain ⟨c, hc⟩ := hRelated3 v' (fun i x => hv' i x) O (trivialValuationCharData O b hValNat4) (g⁻¹ • D')
    (fun P _ => eq_or_ne _ _) (fun m => by
      by_cases h0 : f m = 0
      · left; simp [h0]
      · right
        refine ⟨(map_ne_zero φ).mpr h0, ?_⟩
        have e : (g⁻¹ • D') (φ (f m)) / φ (f m) - (trivialValuationCharData O b hValNat4).ch (φ (f m)) =
            g⁻¹ * φ (D (f m) / f m) := by
          simp [trivialValuationCharData, hD', map_div₀, mul_div_assoc]
        rw [e]
        exact hValLt _ (hf m))
  set e : ι → AlgebraicClosure 𝒢.K := fun l' =>
    g⁻¹ * φ (D (ξ l') / ξ l') + ∑ i, c i * φ (v i (ξ l') / ξ l') with heDef
  have he : ∀ l', O.valuation (e l') < 1 := fun l' => by
    rcases hc l' with h | ⟨_, h⟩
    · exact absurd ((map_eq_zero φ).mp h) (hξ l')
    · convert h using 2
      simp only [heDef, trivialValuationCharData, sub_zero, ← hφ, Derivation.add_apply, Derivation.smul_apply,
        sum_smul_derivation_apply6, smul_eq_mul, hD', hv', map_div₀, add_div,
        Finset.sum_div, mul_div_assoc]
  have key : g⁻¹ * g = e l - ∑ k, e (I' k) * φ (W k l) := by
    have hPhiSum : ∀ i, φ (v i (ξ l) / ξ l) = ∑ k, φ (v i (ξ (I' k)) / ξ (I' k)) * φ (W k l) :=
      fun i => by rw [hW i l]; simp [map_sum, map_mul]
    simp only [hgDef, heDef, map_sub, map_sum, map_mul, hPhiSum, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_sub]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k i => c i * φ (v i (ξ (I' k)) / ξ (I' k)) * φ (W k l))]
    simp only [mul_assoc]
    ring
  have h1 : O.valuation (g⁻¹ * g) < 1 := by
    rw [key]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (he l) ?_)
    refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le (he _) ((O.valuation_le_one_iff _).mpr (hWMem20 k l))
  rw [inv_mul_cancel₀ hg0, map_one] at h1
  exact lt_irrefl _ h1

theorem isIntegral_of_mem_all_valuationSubrings {K : Type} [Field K] [CharZero K] {μ : Type}
    (y : μ → K) (h : K)
    (H : ∀ O : ValuationSubring (AlgebraicClosure K), (∀ q : ℚ, (q : AlgebraicClosure K) ∈ O) →
      (∀ m, algebraMap K (AlgebraicClosure K) (y m) ∈ O) →
        algebraMap K (AlgebraicClosure K) h ∈ O) :
    IsIntegral (Algebra.adjoin ℚ (Set.range y)) h := by
  set R := Algebra.adjoin ℚ (Set.range y)
  let φ : K →ₐ[ℚ] AlgebraicClosure K := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  let s : Set (AlgebraicClosure K) :=
    Set.range (fun m => algebraMap K (AlgebraicClosure K) (y m)) ∪
      Set.range (fun q : ℚ => (q : AlgebraicClosure K))
  have h1 : algebraMap K (AlgebraicClosure K) h ∈
      (integralClosure (Subring.closure s) (AlgebraicClosure K)).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    apply H V.1
    · intro q; exact V.2 (Or.inr ⟨q, rfl⟩)
    · intro m; exact V.2 (Or.inl ⟨m, rfl⟩)
  have h2 : IsIntegral (Subring.closure s) (algebraMap K (AlgebraicClosure K) h) := h1
  have hle : Subring.closure s ≤ (R.map φ).toSubring := by
    rw [Subring.closure_le]
    rintro x (⟨m, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨y m, Algebra.subset_adjoin ⟨m, rfl⟩, rfl⟩
    · have := (R.map φ).algebraMap_mem q
      simpa using this
  let e := Subalgebra.equivMapOfInjective R φ hφ
  let g : Subring.closure s →+* R :=
    { toFun := fun x => e.symm ⟨x.1, hle x.2⟩
      map_one' := by
        rw [← map_one e.symm]; rfl
      map_mul' := fun x x' => by
        rw [← map_mul e.symm]; rfl
      map_zero' := by
        rw [← map_zero e.symm]; rfl
      map_add' := fun x x' => by
        rw [← map_add e.symm]; rfl }
  have hg : ∀ x : Subring.closure s, φ (g x : K) = x := by
    intro x
    calc φ (g x : K) = ((e (g x) : R.map φ) : AlgebraicClosure K) := rfl
      _ = x := congrArg Subtype.val (e.apply_symm_apply ⟨x.1, hle x.2⟩)
  obtain ⟨p, hp, he⟩ := h2
  refine ⟨p.map g, hp.map g, ?_⟩
  apply hφ
  rw [map_zero, Polynomial.eval₂_map]
  have key : (φ : K →+* AlgebraicClosure K).comp ((algebraMap R K).comp g) =
      algebraMap (Subring.closure s) (AlgebraicClosure K) := by
    ext x; exact hg x
  have := Polynomial.hom_eval₂ p ((algebraMap R K).comp g) (φ : K →+* AlgebraicClosure K) h
  rw [key] at this
  rw [show φ (Polynomial.eval₂ ((algebraMap R K).comp g) h p) =
    (φ : K →+* AlgebraicClosure K) (Polynomial.eval₂ ((algebraMap R K).comp g) h p) from rfl, this]
  exact he

theorem logDeriv_elimination_identity {F β ι μ κ : Type} [Field F] [Fintype β] [DecidableEq β] [Fintype κ]
    [DecidableEq κ] (muVec : μ → F) (xi : ι → F) (matA2 : Matrix β μ F) (coeffMatrix4 : Matrix β ι F)
    (weightedWittMinor : Matrix κ ι F) (If : β → μ) (xiIndices : κ → ι) (hu : (ratioMinorMatrix muVec matA2 If).det ≠ 0) (C : β → F)
    (l : ι) :
    ((-((fun k => (C ᵥ* coeffMatrix4) (xiIndices k) / xi (xiIndices k)) ᵥ* (ratioMinorMatrix xi weightedWittMinor xiIndices)⁻¹)) ᵥ* weightedWittMinor + C ᵥ* coeffMatrix4) l /
        xi l =
      ∑ a, (C ᵥ* matA2) (If a) / muVec (If a) * (((ratioMinorMatrix muVec matA2 If)⁻¹ * coeffMatrix4) a l / xi l -
        ∑ k, ((ratioMinorMatrix muVec matA2 If)⁻¹ * coeffMatrix4) a (xiIndices k) / xi (xiIndices k) *
          (((ratioMinorMatrix xi weightedWittMinor xiIndices)⁻¹ * weightedWittMinor) k l / xi l)) := by
  set logDerivA := ratioMinorMatrix muVec matA2 If
  set logDerivB := ratioMinorMatrix xi weightedWittMinor xiIndices
  set c : β → F := fun a => (C ᵥ* matA2) (If a) / muVec (If a) with hcEq
  have hc : C ᵥ* logDerivA = c := by
    ext a
    simp only [logDerivA, c, ratioMinorMatrix, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_div,
      mul_div_assoc]
  have hC : C = c ᵥ* logDerivA⁻¹ := by
    rw [← hc, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),
      Matrix.vecMul_one]
  have hVecMulEq2 : C ᵥ* coeffMatrix4 = c ᵥ* (logDerivA⁻¹ * coeffMatrix4) := by rw [← Matrix.vecMul_vecMul, ← hC]
  change _ = ∑ a, c a * _
  rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul, hVecMulEq2]
  simp only [Pi.add_apply, Pi.neg_apply, Matrix.vecMul, dotProduct]
  rw [neg_add_eq_sub, sub_div, Finset.sum_div, Finset.sum_div]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring


theorem div_mem_and_val_div3 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)
    (hz : ArithmeticCore.V.Main7.InvMemOfValNeZero z) {g x : K} (hg : g ∈ z.A) (hx : x ∈ z.A)
    (hx0 : z.val x ≠ 0) : g / x ∈ z.A ∧ z.val (g / x) = z.val g / z.val x := by
  have hxi : x⁻¹ ∈ z.A := hz x hx hx0
  have hx' : x ≠ 0 := fun h => hx0 (by rw [h]; exact val_zero2 z)
  have hinv : z.val x⁻¹ = (z.val x)⁻¹ := by
    have h1 := mem_and_val_mul z hx hxi
    rw [mul_inv_cancel₀ hx', val_one2] at h1
    exact (inv_eq_of_mul_eq_one_right h1.symm).symm
  rw [div_eq_mul_inv]
  exact ⟨z.A.mul_mem hg hxi, by rw [mem_and_val_mul z hg hxi, hinv, div_eq_mul_inv]⟩

theorem wronskian_ne_zero_of_specialized_det {F : Type} [Field F] (𝒢 : Germ F) {κ ι : Type} [Fintype κ]
    [DecidableEq κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (x : ι → 𝒢.K) (I : κ → ι)
    (hx : ∀ l, x l ∈ 𝒢.z.A ∧ 𝒢.z.val (x l) ≠ 0) (hvx : ∀ a l, v a (x l) ∈ 𝒢.z.A)
    (h : (ratioMinorMatrix (𝒢.z.val ∘ x) (𝒢.derivationEvalMatrix v x) I).det ≠ 0) : logJacobianDet v (x ∘ I) ≠ 0 := by
  intro h0
  have hd := det_mem_and_val_det4 𝒢.z (Matrix.of fun a i => v a ((x ∘ I) i) / (x ∘ I) i)
    (fun a i => (div_mem_and_val_div3 𝒢.z 𝒢.isLocal (hvx a (I i)) (hx (I i)).1 (hx (I i)).2).1)
  have hm : (Matrix.of fun a i => v a ((x ∘ I) i) / (x ∘ I) i).map 𝒢.z.val =
      ratioMinorMatrix (𝒢.z.val ∘ x) (𝒢.derivationEvalMatrix v x) I := by
    ext a i
    simp only [Matrix.map_apply, Matrix.of_apply, Function.comp_apply, ratioMinorMatrix, Germ.derivationEvalMatrix]
    exact (div_mem_and_val_div3 𝒢.z 𝒢.isLocal (hvx a (I i)) (hx (I i)).1 (hx (I i)).2).2
  apply h
  rw [← hm, ← hd.2]
  unfold logJacobianDet at h0
  rw [h0, val_zero2]

theorem linear_independent_rows_of_log_det_ne_zero {F : Type} [Field F] [CharZero F] (𝒢 : Germ F)
    (hChainRule6 : PerturbationStabilityStatement) {a X L r : ℕ} (hRealizable6 : 𝒢.Admissible4 a X L 2) {ι : Type} [Fintype ι]
    (hι : card ι ≤ a) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (ξ : ι → 𝒢.K) (I : Fin r → ι)
    (hreg : ∀ i l, 𝒢.weightedSimplex X L (v i (ξ l))) (hDetNe43 : logJacobianDet v (ξ ∘ I) ≠ 0) :
    LinearIndependent F (𝒢.derivationEvalMatrix v ξ).row := by
  classical
  set M : Matrix (Fin r) ι 𝒢.K := Matrix.of fun i l => v i (ξ l) with hM
  have hRowIndep : LinearIndependent 𝒢.K M.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hMulZero : g ᵥ* (Matrix.of fun a i => v a ((ξ ∘ I) i) / (ξ ∘ I) i) = 0 := by
      ext j
      have := congrFun hg (I j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, hM, Matrix.of_apply,
        Pi.zero_apply] at this
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply,
        ← mul_div_assoc, ← Finset.sum_div, this, zero_div]
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hDetNe43 hMulZero)
  have h1 := (hChainRule6 F 𝒢 a X L hRealizable6).1 (Fin r) ι M hι fun i j => hreg i j
  have h2 : M.map 𝒢.z.val = 𝒢.derivationEvalMatrix v ξ := by ext i l; rfl
  rw [h2, hRowIndep.rank_matrix, Matrix.rank_eq_finrank_span_row] at h1
  exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank]; exact h1.symm)


theorem sq_le_towerSize (r a : ℕ) : a * a ≤ elimSizeBound r a := by
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : 2 * (Nat.log 2 a + 1) ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    Nat.mul_le_mul ((by norm_num : 2 ≤ 32).trans (Nat.le_self_pow (by omega) 32)) (by omega)
  calc a * a ≤ 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 a + 1) := Nat.mul_le_mul h1.le h1.le
    _ = 2 ^ (2 * (Nat.log 2 a + 1)) := by rw [← pow_add]; ring_nf
    _ ≤ elimSizeBound r a := Nat.pow_le_pow_right (by norm_num) h2

theorem four_le_towerSize (r a : ℕ) : 4 ≤ elimSizeBound r a := by
  have h2 : 2 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    (by omega : 2 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ elimSizeBound r a     := Nat.pow_le_pow_right (by norm_num) h2

theorem le_elim_size_bound (r a : ℕ) : a ≤ elimSizeBound r a := by
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : Nat.log 2 a + 1 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) := by
    have : 1 ≤ 32 ^ (r + 2) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)

theorem towerSize_le_of_sq_le {r a a' : ℕ} (ha' : elimSizeBound r a ^ 2 ≤ a') :
    elimSizeBound r a ≤ a' := by
  have := four_le_towerSize r a
  nlinarith

theorem one_le_of_towerSize_sq_le {r a a' : ℕ} (ha' : elimSizeBound r a ^ 2 ≤ a') : 1 ≤ a' := by
  have := four_le_towerSize r a
  have := towerSize_le_of_sq_le ha'
  omega

theorem add_mul_le_of_towerSize_sq_le {a a' r N n : ℕ} (hN : N ≤ 2 * elimSizeBound r a)
    (hn : n ≤ a) (hr : r ≤ a) (ha' : elimSizeBound r a ^ 2 ≤ a') : N + r * n ≤ a' := by
  have h1 := sq_le_towerSize r a
  have h2 := four_le_towerSize r a
  have h3 : r * n ≤ a * a := Nat.mul_le_mul hr hn
  have h4 : 3 * elimSizeBound r a ≤ elimSizeBound r a ^ 2 := by nlinarith
  omega

theorem cut_weight_sum_le (a' L r : ℕ) (hr : r ≤ a') :
    L + endpointCutWeight a' 1 + endpointCutWeight a' 3 + endpointCutWeight a' 2 + (r + 6) * endpointCutWeight a' 1 + endpointCutWeight a' 4 + 1 ≤
      L + endpointCutWeight a' 6 := by
  simp only [endpointCutWeight, pow_one]
  set c := 1000 * (a' + 1) with hc
  have hc1 : 1000 ≤ c := by omega
  have hrc : r + 6 ≤ c := by omega
  have hc0 : 0 < c := by omega
  have e1 : c ≤ c ^ 5 := by
    calc c = c ^ 1 := (pow_one c).symm
      _ ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have e2 : c ^ 2 ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have hCPowThree : c ^ 3 ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have hCPowFour : c ^ 4 ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have e0 : 1 ≤ c ^ 5 := Nat.one_le_pow _ _ hc0
  have hMulLeSq : (r + 6) * c ≤ c ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right c hrc
  have hSixMulLe : 6 * c ^ 5 ≤ c ^ 6 := by
    rw [pow_succ, mul_comm 6]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem two_mul_size_le_size_succ (L : ℕ) : 2 * size L ≤ size (L + 1) := by
  have h := two_le_size3 L
  have e : size (L + 1) = size L * size L := by
    unfold size
    rw [pow_succ, pow_mul, sq]
  rw [e]
  exact Nat.mul_le_mul_right _ h

theorem le_pow_size_of_le {n X L : ℕ} (hX : 2 ≤ X) (h : n ≤ L) : n ≤ X ^ size L :=
  calc n ≤ L := h
    _ ≤ size L := le_size L
    _ ≤ 2 ^ size L := Nat.lt_two_pow_self.le
    _ ≤ X ^ size L := Nat.pow_le_pow_left hX _


theorem logDeriv_expand_in_dual_basis {K : Type} [Field K] [CharZero K] {r : ℕ} {ι : Type}
    (v : Fin r → Derivation ℚ K K) (P : Matrix (Fin r) (Fin r) K) (ξ : ι → K) (I : Fin r → ι)
    (hξ : ∀ l, ξ l ≠ 0)
    (hDual : ∀ i k, (∑ b, P i b • v b) (ξ (I k)) = if i = k then ξ (I k) else 0) (i : Fin r)
    (l : ι) :
    v i (ξ l) / ξ l = ∑ k, v i (ξ (I k)) / ξ (I k) * ((∑ b, P k b • v b) (ξ l) / ξ l) := by
  set G : Matrix (Fin r) (Fin r) K := Matrix.of fun i k => v i (ξ (I k)) / ξ (I k) with hG
  have hPG : P * G = 1 := by
    ext i k
    have h := hDual i k
    rw [sum_smul_derivation_apply6] at h
    simp only [Matrix.mul_apply, hG, Matrix.of_apply, Matrix.one_apply, ← mul_div_assoc,
      ← Finset.sum_div, h]
    split_ifs <;> simp [hξ]
  have hGPInv : G * P = 1 := mul_eq_one_comm.mp hPG
  have e : ∀ b, ∑ k, G i k * P k b = if i = b then 1 else 0 := fun b => by
    have h := congrFun (congrFun hGPInv i) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc v i (ξ l) / ξ l = ∑ b, (∑ k, G i k * P k b) * (v b (ξ l) / ξ l) := by
        simp [e]
    _ = ∑ k, ∑ b, G i k * P k b * (v b (ξ l) / ξ l) := by
        rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ k, v i (ξ (I k)) / ξ (I k) * ((∑ b, P k b • v b) (ξ l) / ξ l) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sum_smul_derivation_apply6, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hG, Matrix.of_apply]
        ring

theorem nonarch_sum_le_one2 {F : Type} [Field F] {κ : Type}
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (s : Finset κ) (x : κ → F)
    (hx : ∀ i ∈ s, w (x i) ≤ 1) : w (∑ i ∈ s, x i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hw _ _).trans (max_le (hx i (Finset.mem_insert_self i s))
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj)))


theorem weighted_simplex_sum_of_aeval_bound {F : Type} [Field F] (𝒢 : Germ F) {a X : ℕ}
    (hIndep74 : ∀ L : ℕ, ∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a →
      a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a → (∀ l, 𝒢.weightedSimplex X L (y l)) → Small2 X (size L) P →
        𝒢.weightedSimplex X (L + endpointCutWeight a 1) (MvPolynomial.aeval y P))
    (hs : 𝒢.s ≤ a) (ha : 0 < a) (hX : 2 ≤ X) {κ : Type} (g : κ → 𝒢.K) (t : Finset κ) :
    ∀ L : ℕ, a ≤ L → (∀ k ∈ t, 𝒢.weightedSimplex X L (g k)) →
      𝒢.weightedSimplex X (L + (t.card + 1) * endpointCutWeight a 1) (∑ k ∈ t, g k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro L hStage9 _
    have h := hIndep74 L (Fin 0) Fin.elim0 (MvPolynomial.C 0) hs hStage9 hX (by simp)
      (fun l => l.elim0) (small_C (size_pos L) 0 (by simp))
    simpa using h
  | insert i t hi ih =>
    intro L hStage9 hg
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h1 := ih L hStage9 fun k hk => hg k (Finset.mem_insert_of_mem hk)
    have h2 : 𝒢.weightedSimplex X (L + (t.card + 1) * endpointCutWeight a 1) (g i) :=
      𝒢.weightedSimplex_mono2 (by omega) le_rfl (by omega) (hg i (Finset.mem_insert_self i t))
    have h3 := weighted_add 𝒢 (hIndep74 _) hs ha (by omega) hX h2 h1
    rw [show L + (t.card + 1 + 1) * endpointCutWeight a 1 = L + (t.card + 1) * endpointCutWeight a 1 + endpointCutWeight a 1 by ring]
    exact h3


end ArithmeticCore.V.AtlasAssembly.LogDerivativeIntegrality
