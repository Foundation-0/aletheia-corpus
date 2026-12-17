/- Reading edition
Decomposes adjoint action into root projections, builds torus scaling elements with
valuation control on uᵏ − 1, analyzes Galois sums of retractions, and assembles height
bounds from uniform inputs.
-/

import P.PureShimura.M.ModularImageFiniteIndexAssembly
import P.PureShimura.G.GaloisFieldCompositumLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.HeightsFromUniform
open Matrix Finset LiftedCellExistence ModularImageIndex PureShimura2.L
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8)
section
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {a y : Vec2 n K} {c : ℕ} {i : ℤ}
theorem mem_wt_iff2 : y ∈ wt L a i ↔ ad L K a *ᵥ y = (i : K) • y := Module.End.mem_eigenspace_iff
theorem addHom_ext_of_weightSpaces (z : residualTerm2 L c a) {M : Type} [AddCommGroup M] {f g : Vec2 n K →+ M}
    (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, f y = g y) (y : Vec2 n K) : f y = g y := by
  have m : y ∈ ⨆ i : Set.Icc (-c : ℤ) c, wt L a i := by rw [iSup_subtype]; exact z.ge trivial
  exact Submodule.iSup_induction _ (motive := fun y => f y = g y) m (fun i => h i (abs_le.2 i.2)) (by simp)
    fun x y p q => by rw [map_add, map_add, p, q]
theorem ext_of_mulVec_single2 {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ j, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1) : A = B :=
  ext fun i j => by simpa using congrFun (h j) i
theorem ext_of_weightSpaces (z : residualTerm2 L c a) {m : ℕ} {A B : Matrix (Fin m) (Fin n) K} (h : ∀ i : ℤ, |i| ≤ c → ∀ y ∈ wt L a i, A *ᵥ y = B *ᵥ y) :
    A = B := ext_of_mulVec_single2 fun _ => addHom_ext_of_weightSpaces z (f := A.mulVecLin.toAddMonoidHom) (g := B.mulVecLin.toAddMonoidHom) h _
theorem mulVec_mem_wt_of_commute {A : SquareMatrix n K} (h : A * ad L K a = ad L K a * A) (m : y ∈ wt L a i) : A *ᵥ y ∈ wt L a i := mem_wt_iff2.2 (by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, mem_wt_iff2.1 m, mulVec_smul])
theorem commute_of_weight_scalar (z : residualTerm2 L c a) {g A : SquareMatrix n K} {f : ℤ → K} (k : ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = f i • y)
    (h : A * ad L K a = ad L K a * A) : A * g = g * A := ext_of_weightSpaces z fun i _ y m => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, k i y m, k i _ (mulVec_mem_wt_of_commute h m), mulVec_smul]
theorem ad_center_mulVec4 {e : SquareMatrix n K} (h : e ∈ lieCenter L K) (a : Vec2 n K) : ad L K (e *ᵥ a) = e * ad L K a := ext_of_mulVec_single2 fun j => by
  rw [ad_mul_vec_antisymm, mulVec_mulVec, ← h, ← mulVec_mulVec, ad_mul_vec_antisymm, mulVec_neg, neg_neg, mulVec_mulVec]
variable {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T)
theorem ad_eq_sum_root_proj (h : a ∈ T) (y : Vec2 n K) : ad L K a *ᵥ y = ∑ j, R.α j a • R.π j *ᵥ y := by
  have := (R.norm_charpoly_root_le a h).1 _ (R.dec y).1
  rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
  refine this.trans (sum_congr rfl fun j _ => ?_)
  obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
  rw [← e, mulVec_smul, ((R.norm_charpoly_root_le a h).2 j).1, smul_comm]
theorem proj_zero_or_root_eq_weight (h : a ∈ T) (m : y ∈ wt L a i) (j : Fin R.m) : R.π j *ᵥ y = 0 ∨ R.α j a = i := by
  have := congrArg (R.π j *ᵥ ·) ((ad_eq_sum_root_proj R h y).symm.trans (mem_wt_iff2.1 m))
  simp only [mulVec_sum, mulVec_smul] at this
  rw [sum_eq_single j (fun k _ d => ?_) (by simp)] at this
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 j)
    rw [show R.π j *ᵥ R.π j *ᵥ y = R.π j *ᵥ y by rw [← e, mulVec_smul, (R.consequence_of_common_and_shared j).2.1], ← sub_eq_zero, ← sub_smul,
      smul_eq_zero, sub_eq_zero] at this
    exact this.symm
  · obtain ⟨t, e⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
    rw [← e, mulVec_smul, (R.consequence_of_common_and_shared k).2.2.1 j d.symm, smul_zero, smul_zero]
theorem root_value_bounded_int (h : a ∈ T) (z : residualTerm2 L c a) (j : Fin R.m) : ∃ k : ℤ, |k| ≤ c ∧ R.α j a = k := by_contra fun d => (R.consequence_of_common_and_shared j).1 (by
  rw [← (R.consequence_of_common_and_shared j).2.1, ext_of_weightSpaces z (B := 0) fun i b y m => ((proj_zero_or_root_eq_weight R h m j).resolve_right fun e => d ⟨i, b, e⟩).trans
    (zero_mulVec _).symm, zero_mulVec])
end
section
variable {n : ℕ} {L : LieLattice2 n} {a : Vec2 n ℂ} {c : ℕ} {u u' : ℂ} {g g' : SquareMatrix n ℂ}
theorem finiteCoords_mul (h : FiniteCoords L a u g) (h' : FiniteCoords L a u' g') : FiniteCoords L a (u * u') (g * g') := fun i y m => by
  rw [← mulVec_mulVec, h' i y m, mulVec_smul, h i y m, smul_smul, mul_zpow, mul_comm]
theorem finiteCoords_unique (z : residualTerm2 L c a) (h : FiniteCoords L a u g) (h' : FiniteCoords L a u g') : g = g' := ext_of_weightSpaces z fun i _ y m => (h i y m).trans (h' i y m).symm
theorem homogeneous_of_torus_scaling (z : residualTerm2 L c a) (u0 : u ≠ 0) (h : FiniteCoords L a u g) : harm L g := fun x =>
  addHom_ext_of_weightSpaces z (f := (AddMonoidHom.mulLeft g).comp (adLinear L ℂ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight g).comp (adLinear L ℂ ∘ₗ mulVecLin g).toAddMonoidHom) (fun i _ x m => ext_of_weightSpaces z fun j _ y m' => by
      change (g * ad L ℂ x) *ᵥ y = (ad L ℂ (g *ᵥ x) * g) *ᵥ y
      rw [← mulVec_mulVec, ← mulVec_mulVec, h (i + j) _ (mem_wt_iff2.2 (by
        rw [base_scale_input, mem_wt_iff2.1 m, mem_wt_iff2.1 m', ad_smul, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])), h i x m, h j y m', ad_smul,
        smul_mulVec, mulVec_smul, smul_smul, zpow_add₀ u0]) x
end
section
variable (v : Val ℂ) {r : ℝ} {u : ℂ}
theorem val_zpow_sub_one_le_pow (r1 : 1 ≤ r) (a : v.ν u ≤ r) (b : v.ν u⁻¹ ≤ r) {c : ℕ} {k : ℤ} (h : |k| ≤ c) : v.ν (u ^ k - 1) ≤ r ^ c := by
  refine (sub_eq_add_neg _ (1 : ℂ) ▸ v.add7 _ _).trans (max_le ?_ (by simpa using one_le_pow₀ r1))
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) a _).trans (pow_le_pow_right₀ r1 (by simpa using h))
  · rw [← _root_.inv_zpow', zpow_natCast, map_pow]
    exact (pow_le_pow_left₀ (v.ν.nonneg _) b _).trans (pow_le_pow_right₀ r1 (by simpa using h))
theorem val_pow_sub_one_le (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (m : ℕ) : v.ν (u ^ m - 1) ≤ r := by
  induction m with
  | zero => simpa using (v.ν.nonneg _).trans a
  | succ m h =>
    rw [show u ^ (m + 1) - 1 = (u ^ m - 1) * (u - 1) + ((u ^ m - 1) + (u - 1)) by ring]
    exact (v.add7 _ _).trans (max_le ((map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) (a.trans r1)).trans h))
      ((v.add7 _ _).trans (max_le h a)))
theorem val_zpow_sub_one_le (r1 : r ≤ 1) (a : v.ν (u - 1) ≤ r) (b : v.ν (u⁻¹ - 1) ≤ r) (k : ℤ) : v.ν (u ^ k - 1) ≤ r := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact zpow_natCast u m ▸ val_pow_sub_one_le v r1 a m
  · rw [← _root_.inv_zpow', zpow_natCast]; exact val_pow_sub_one_le v r1 b m
variable (pl : BoundedSplitPrimeForPairs) {q : ℕ} (q0 : 0 < q) (σ : ℂ ≃+* ℂ)
include pl q0
theorem valuation_conj_le_inv_of_isIntegral (h : IsIntegral ℤ (q * u)) : v.ν (σ u) ≤ (v.ν q)⁻¹ := by
  have := (pl 2).2.1 v _ (map_isIntegral_int σ h)
  rw [map_mul, map_natCast, map_mul] at this
  exact (le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne'))).2 this |>.trans_eq (mul_one _)
theorem bounded_map_of_denominator {a b : Type} {A : Matrix a b ℂ} (h : IsIntegralWithDenom q A) : RationalPeriodMap v (v.ν q)⁻¹ (A.map σ) := fun i j => valuation_conj_le_inv_of_isIntegral v pl q0 σ (h i j)
theorem one_le_inv_valuation_natCast : 1 ≤ (v.ν q)⁻¹ := by simpa using valuation_conj_le_inv_of_isIntegral v pl q0 (.refl ℂ) (u := 1) (by simpa using isIntegral_natCast q)
end
theorem tor (pl : BoundedSplitPrimeForPairs) {D : Datum2} {x : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} {δ : SquareMatrix D.n ℚ} {R : RootDecomposition D.L (degreeBlock 𝔱)} {L : ComplexSubfield} {q q₁ c : ℕ}
    (mem_roots_map_of_eval_eq_zero : firstRadius x δ R L q) (d : q ∣ q₁) (q0 : 0 < q₁) {a : Vec2 D.n ℂ} (h : a ∈ degreeBlock 𝔱)
    (z : residualTerm2 D.L c a) : ∃ g : ℂ → SquareMatrix D.n ℂ, ∀ u, u ≠ 0 → FiniteCoords D.L a u (g u) ∧ (∀ s ∈ degreeBlock 𝔱, g u *ᵥ s = s) ∧
      (∃ k ∈ G D.L ℂ, k.1 = g u ∧ k⁻¹.1 = g u⁻¹) ∧ ((∃ k : _ → ℤ, g u = 1 + ∑ j, (u ^ k j - 1) • R.π j) ∧ ∀ F, IsTotallyRealGaloisNumberField F →
        (∀ z ∈ L, star z = z → z ∈ F) → u ∈ L ⊔ F → u * star u = 1 → entriesInField F (g u)) ∧ ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) r,
        0 ≤ r → (∀ k : ℤ, |k| ≤ c → v.ν (σ u ^ k - 1) ≤ r) → RationalPeriodMap v (r * (v.ν q₁)⁻¹) ((g u - 1).map σ) := by
  choose k k1_2 k2 using root_value_bounded_int R h z
  have co : ∀ u, FiniteCoords D.L a u (1 + ∑ j, (u ^ k j - 1) • R.π j) := fun u i y m => by
    have e : ∀ f : ℤ → ℂ, ∑ j, f (k j) • R.π j *ᵥ y = f i • ∑ j, R.π j *ᵥ y := fun f => by
      rw [smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rcases proj_zero_or_root_eq_weight R h m j with e | e
      · rw [e, smul_zero, smul_zero]
      · rw [Int.cast_injective ((k2 j).symm.trans e)]
    have e' := (mem_wt_iff2.1 m).symm.trans (ad_eq_sum_root_proj R h y)
    simp only [k2, e Int.cast] at e'
    simp only [add_mulVec, one_mulVec, sum_mulVec, smul_mulVec, e fun j => u ^ j - 1]
    rcases eq_or_ne i 0 with rfl | i0
    · simp
    · rw [← smul_right_injective _ (Int.cast_ne_zero.2 i0) e', sub_smul, one_smul, add_sub_cancel]
  refine ⟨_, fun u u0 => ⟨co u, fun s m => by simp [add_mulVec, sum_mulVec, smul_mulVec, fun j => (R.consequence_of_common_and_shared j).2.2.2 s m], ?_,
    ⟨⟨k, rfl⟩, fun F t r m e i j => CayleyChart.real_mem_of_mem_sup mem_roots_map_of_eval_eq_zero.pt.2.2 t r ?_ ?_⟩, fun v σ r realZero b i j => ?_⟩⟩
  · have e := finiteCoords_unique z (finiteCoords_mul (co u) (co u⁻¹)) (g' := 1) fun i y _ => by rw [mul_inv_cancel₀ u0, _root_.one_zpow, one_smul, one_mulVec]
    exact ⟨⟨_, _, e, mul_eq_one_comm.1 e⟩, ⟨⟨homogeneous_of_torus_scaling z u0 (co _), homogeneous_of_torus_scaling z (inv_ne_zero u0) (co _)⟩,
      mem_centralizer_iff8.2 fun w m => commute_of_weight_scalar z (co u) (m a)⟩, rfl, rfl⟩
  · rw [Matrix.add_apply, Matrix.sum_apply, one_apply]
    exact add_mem (by split_ifs; exacts [one_mem _, zero_mem _]) (sum_mem fun l _ => mul_mem (sub_mem (zpow_mem m _) (one_mem _))
      ((le_sup_left : L ≤ _) ((mem_roots_map_of_eval_eq_zero.pr l).2.2.1 i j)))
  · have inv : Function.Involutive R.conjIndex2 := fun l => R.inj _ _ fun s m => by rw [((R.norm_charpoly_root_le s m).2 _).2, ((R.norm_charpoly_root_le s m).2 _).2, neg_neg]
    rw [Matrix.add_apply, Matrix.sum_apply, star_add, star_sum, ← inv.bijective.sum_comp fun l => ((u ^ k l - 1) • R.π l) i j]
    congr 1
    · rw [one_apply]; split_ifs <;> simp
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, ← (mem_roots_map_of_eval_eq_zero.pr l).2.2.2.2.1, show k (R.conjIndex2 l) = -k l from Int.cast_injective (α := ℂ) (by
      rw [Int.cast_neg, ← k2, ← k2, ((R.norm_charpoly_root_le a h).2 _).2]), star_smul, star_sub, star_one, star_zpow₀,
      eq_inv_of_mul_eq_one_right e, _root_.inv_zpow', map_apply]
  · simp only [add_sub_cancel_left, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_sub,
      map_zpow₀, map_one]
    exact nu_sum_le _ (mul_nonneg realZero (inv_nonneg.2 (v.ν.nonneg _))) fun l _ => (map_mul _ _ _).trans_le
      (mul_le_mul (b _ (k1_2 l)) (bounded_map_of_denominator v pl q0 σ (of_dvd7 (mem_roots_map_of_eval_eq_zero.pr l).2.1 d) i j) (v.ν.nonneg _) realZero)
section
variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q) {m : Type}
theorem complexMatrix_map_ringEquiv3 {a b : Type} (A : Matrix a b ℚ) (σ : ℂ ≃+* ℂ) : (hMem8 A).map σ = hMem8 A := ext fun _ _ => map_ratCast σ _
theorem complexMatrix_mul {a b c : Type} [Fintype b] (A : Matrix a b ℚ) (B : Matrix b c ℚ) : hMem8 (A * B) = hMem8 A * hMem8 B :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem complexMatrix_one {n : ℕ} : hMem8 (1 : SquareMatrix n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem sum_galois_retract_eq (A : Matrix (Fin D₁.n) m ℂ) : A = ∑ σ ∈ b.s, b.J.map σ * (b.J'.map σ * A) := by
  simp only [← Matrix.mul_assoc, ← Matrix.map_mul]
  rw [← Matrix.sum_mul, b.rat.2.2.2.2.2, Matrix.one_mul]
theorem rat_eq_of_retract_eq {A B : Matrix (Fin D₁.n) m ℚ} (h : b.J' * hMem8 A = b.J' * hMem8 B) : A = B :=
  Matrix.map_injective (Rat.cast_injective (α := ℂ)) ((sum_galois_retract_eq b (hMem8 A)).trans ((sum_congr rfl fun σ _ => by
    rw [← complexMatrix_map_ringEquiv3 A σ, ← complexMatrix_map_ringEquiv3 B σ, ← Matrix.map_mul, h, Matrix.map_mul]).trans (sum_galois_retract_eq b (hMem8 B)).symm))
theorem retract_mul_embedding_eq_idem : b.J' * hMem8 (height_mul2 ℚ b.ι) = ε := by
  have := congrArg (b.J' * ·) b.conj_mul_eq2.2.2.2.1
  simp only [← Matrix.mul_assoc, b.conj_mul_eq2.1, b.conj_mul_eq2.2.2.1] at this
  exact (congrArg _ (ext fun _ _ => Rat.cast_intCast _)).trans this
theorem retract_mul_ad_comm (e : ε ∈ lieCenter D.L ℂ) (y : Vec2 D₁.n ℂ) : b.J' * ad D₁.L ℂ y = ad D.L ℂ (b.J' *ᵥ y) * b.J' := by
  have := congrArg (b.J' * ·) ((ad_center_mulVec4 b.conj_mul_eq2.2.2.2.2.1 y).symm.trans ((congrArg _ (mulVec_mulVec _ _ _).symm).trans (b.conj_mul_eq2.2.2.2.2.2.2 _)))
  simp only [← Matrix.mul_assoc, b.conj_mul_eq2.1, b.conj_mul_eq2.2.2.1] at this
  rw [this, e, Matrix.mul_assoc, b.conj_mul_eq2.2.2.1]
theorem swapLabel {X : GL (Fin D₁.n) ℂ} {Y : GL (Fin D.n) ℂ} {J : Matrix (Fin D.n) (Fin D₁.n) ℂ} (h : J * X.1 = Y.1 * J) :
    J * X⁻¹.1 = Y⁻¹.1 * J := by
  rw [← Matrix.one_mul (J * _), ← Y.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Y.1, ← h, Matrix.mul_assoc, X.mul_inv, Matrix.mul_one]
theorem composeLeft (pl : BoundedSplitPrimeForPairs) {l : pairConsistencyIndicator} (v : Place2 l) {r : ℝ} (realZero : 0 ≤ r) {X : SquareMatrix D₁.n ℚ_[l]} (h : ∀ σ : ℂ ≃+* ℂ, ∃ Y : SquareMatrix D.n ℂ,
    b.J'.map σ * X.map v.κ = Y * b.J'.map σ ∧ RationalPeriodMap v.toVal r (Y - 1)) : RationalPeriodMap (padicVal l) (max ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) 1) X := by
  have p := inv_nonneg.2 (v.ν.nonneg q)
  have : RationalPeriodMap v.toVal ((v.ν q)⁻¹ * (r * (v.ν q)⁻¹)) (X.map v.κ - 1) := fun i j => by
    rw [sum_galois_retract_eq b (_ - 1), Matrix.sum_apply]
    refine nu_sum_le _ (by positivity) fun σ _ => (bounded_map_of_denominator _ pl b.quarterMin.2.1 σ b.rat.2.2.1).mul ?_ p (by positivity) i j
    obtain ⟨Y, e, k⟩ := h σ
    simpa only [Matrix.mul_sub, Matrix.sub_mul, e, Matrix.mul_one, Matrix.one_mul] using
      k.mul (bounded_map_of_denominator _ pl b.quarterMin.2.1 σ b.rat.2.2.2.1) realZero p
  exact fun i j => (v.nm _).ge.trans (by
    simpa using (mono46 this (le_max_left _ _)).add (mono46 entryBound_one (le_max_right _ _)) i j)
end
end PureShimura2.PadicLevelBounds.HeightsFromUniform
