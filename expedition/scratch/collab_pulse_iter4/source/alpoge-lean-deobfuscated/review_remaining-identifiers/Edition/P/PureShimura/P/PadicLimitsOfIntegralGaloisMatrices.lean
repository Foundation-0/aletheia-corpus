/- Reading edition
Defines ℓ-adic limits of integer matrix sequences with successive congruences and shows
the resulting Galois image set is a group of integral automorphisms whose Lie algebra is
stable and idealized.
-/

import P.PureShimura.L.LinearFormsIdealizersAndSemisimplicity
import P.PureShimura.D.DiscriminantBoundFromHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E.Estimates31 PureShimura2.Top.U Module Filter Topology PureShimura2.LinearGroup
open PureShimura2.E.TorsionApproximation hiding ad_map_ringHom mapMatrix_mulVec
open scoped PureShimura2.E.TorsionApproximation
open E (ComplexSubfield absoluteGaloisGroup FormAlgebra toPadicSquareMatrix)
variable {l : ℕ} [Fact l.Prime] {n m r : ℕ} {L : LieLattice2 n}
abbrev intMatrixCastLinearMap (l : ℕ) [Fact l.Prime] (A : weights5 m n ℤ) : weights5 m n ℚ_[l] := A.map Int.cast
def HasAdicLimit (x : ℕ → weights5 m n ℤ) (a : weights5 m n ℚ_[l]) : Prop := Tendsto (fun j => intMatrixCastLinearMap l (x j)) atTop (𝓝 a)
theorem integerLogHeight (j : ℕ) : 0 < l ^ j := pow_pos (Fact.out : l.Prime).pos j
theorem padicCast_mul (A : weights5 m n ℤ) (B : weights5 n r ℤ) : intMatrixCastLinearMap l (A * B) = intMatrixCastLinearMap l A * intMatrixCastLinearMap l B := Matrix.map_mul (f := Int.castRingHom ℚ_[l])
theorem castLinearMap_one : intMatrixCastLinearMap l (1 : SquareMatrix n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem ratCast_intMap_eq_padicCast (A : weights5 m n ℤ) : hqMem3 ℚ_[l] (A.map (Int.cast : ℤ → ℚ)) = intMatrixCastLinearMap l A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem norm_padicCast_entry_le_one (A : weights5 m n ℤ) (i j) : ‖intMatrixCastLinearMap l A i j‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ _
theorem congr_pow_iff_norm_sub_le {j : ℕ} {A B : weights5 m n ℤ} : sameValueAt (l ^ j) A B ↔ ∀ p q, ‖(intMatrixCastLinearMap l A - intMatrixCastLinearMap l B) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  forall₂_congr fun p q => by
    rw [show (intMatrixCastLinearMap l A - intMatrixCastLinearMap l B) p q = ((A - B) p q : ℤ) from (Int.cast_sub _ _).symm, Nat.cast_pow]
    refine ⟨fun ⟨c, e⟩ => ?_, coordWeight⟩
    rw [e, Int.cast_mul, norm_mul, Int.cast_pow, norm_pow, Int.cast_natCast]
    exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_intCast_le_one _ _)
variable {x x' : ℕ → weights5 m n ℤ} {a b : weights5 m n ℚ_[l]}
theorem partitionEntropy {f : ℕ → weights5 m n ℚ_[l]} (h : Tendsto f atTop (𝓝 a)) (p q) : Tendsto (fun j => f j p q) atTop (𝓝 (a p q)) :=
  tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) q
theorem tendsto_mul {K : Type} [NormedField K] {f : ℕ → weights5 m n K} {g : ℕ → weights5 n r K} {a : weights5 m n K} {b : weights5 n r K} (h : Tendsto f atTop (𝓝 a))
    (h' : Tendsto g atTop (𝓝 b)) : Tendsto (fun j => f j * g j) atTop (𝓝 (a * b)) :=
  tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => by
    simp only [Matrix.mul_apply]
    exact tendsto_finset_sum _ fun i _ =>
      (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h' i) q)
theorem tendsto_mulVec {K : Type} [NormedField K] {f : ℕ → weights5 m n K} {a : weights5 m n K} (h : Tendsto f atTop (𝓝 a)) (v : Vec2 n K) :
    Tendsto (fun j => f j *ᵥ v) atTop (𝓝 (a *ᵥ v)) :=
  tendsto_pi_nhds.2 fun p => by
    simp only [mulVec, dotProduct]
    exact tendsto_finset_sum _ fun i _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h p) i).mul_const _
theorem HasAdicLimit.const (A : weights5 m n ℤ) : HasAdicLimit (fun _ => A) (intMatrixCastLinearMap l A) := tendsto_const_nhds
theorem HasAdicLimit.mul {y : ℕ → weights5 n r ℤ} {c : weights5 n r ℚ_[l]} (h : HasAdicLimit x a) (h' : HasAdicLimit y c) : HasAdicLimit (fun j => x j * y j) (a * c) :=
  (tendsto_mul h h').congr fun _ => (padicCast_mul _ _).symm
theorem HasAdicLimit.eq (h : HasAdicLimit x a) (h' : HasAdicLimit x' b) (c : ∀ j, sameValueAt (l ^ j) (x j) (x' j)) : a = b := sub_eq_zero.1 (Matrix.ext fun p q =>
  norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' (partitionEntropy (h.sub h') p q).norm mem_roots_map_of_eval_eq_zero fun j => congr_pow_iff_norm_sub_le.1 (c j) p q))
theorem HasAdicLimit.controlled_approx_of_same_point (h : HasAdicLimit x a) {A : weights5 m n ℤ} {j : ℕ} (c : ∀ i ≥ j, sameValueAt (l ^ j) (x i) A) (p q) :
    ‖(a - intMatrixCastLinearMap l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  le_of_tendsto (partitionEntropy (h.sub_const _) p q).norm (eventually_atTop.2 ⟨j, fun i u => congr_pow_iff_norm_sub_le.1 (c i u) p q⟩)
theorem HasAdicLimit.rowSchedule (h : HasAdicLimit x a) (p q) : ‖a p q‖ ≤ 1 := le_of_tendsto' (partitionEntropy h p q).norm fun _ => norm_padicCast_entry_le_one _ p q
theorem exists_limit_of_successive_congr (c : ∀ j, sameValueAt (l ^ j) (x j) (x (j + 1))) : ∃ a : weights5 m n ℚ_[l], HasAdicLimit x a := by
  choose a e using fun p q => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ 1 (trace_duality_and_real_span (l := l))
    (f := fun j => intMatrixCastLinearMap l (x j) p q) fun j => by rw [dist_eq_norm, one_mul]; exact congr_pow_iff_norm_sub_le.1 (c j) p q)
  exact ⟨Matrix.of a, tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 (e p)⟩
theorem congr_of_successive_congr (c : ∀ j, sameValueAt (l ^ j) (x j) (x (j + 1))) (j : ℕ) : ∀ i ≥ j, sameValueAt (l ^ j) (x i) (x j) := fun i u => by
  induction i, u using Nat.le_induction with
  | base => exact congr_refl2
  | succ i u ih => exact sameValueAt_trans (sameValueAt_symm (sameValueAt_of_dvd (pow_dvd_pow l u) (c i))) ih
theorem continuous_ad {K : Type} [NormedField K] : Continuous (ad L K) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem HasAdicLimit.smooth_hypersurfaces_result {x : ℕ → SquareMatrix n ℤ} {g : SquareMatrix n ℚ_[l]} (h : HasAdicLimit x g)
    (c : ∀ j a, sameValueAt (l ^ j) (x j * ad L ℤ a) (ad L ℤ (x j *ᵥ a) * x j)) : harm L g := fun y => by
  have e : ∀ i, g * adLinear L ℚ_[l] (Pi.single i 1) = adLinear L ℚ_[l] (g *ᵥ Pi.single i 1) * g := fun i => by
    have s : Int.castRingHom ℚ_[l] ∘ Pi.single i 1 = Pi.single i 1 :=
      funext fun a => by by_cases q : a = i <;> simp [Pi.single_apply, q]
    have := (h.mul (.const _)).eq (HasAdicLimit.mul (a := ad L ℚ_[l] (g *ᵥ Pi.single i 1)) (((continuous_ad.tendsto _).comp (tendsto_mulVec h _)).congr fun j =>
      ((ad_map_ringHom (Int.castRingHom ℚ_[l]) (x j *ᵥ Pi.single i 1)).trans (by rw [mapMatrix_mulVec, s]; rfl)).symm) h) fun j => c j (Pi.single i 1)
    rwa [show intMatrixCastLinearMap l (ad L ℤ (Pi.single i 1)) = _ from ad_map_ringHom (Int.castRingHom ℚ_[l]) (Pi.single i 1), s] at this
  rw [ad_eq_ad_linear, ad_eq_ad_linear, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem submodule_isClosed {K : Type} [NormedField K] (V : Submodule K (Vec2 n K)) : IsClosed (V : Set (Vec2 n K)) := by
  rw [show (V : Set (Vec2 n K)) = ⋂ φ ∈ V.dualAnnihilator, φ ⁻¹' {0} from Set.ext fun v => by
    rw [Set.mem_iInter₂]; exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V v).symm]
  exact isClosed_biInter fun φ _ => isClosed_singleton.preimage φ.continuous_on_pi
theorem limit_mulVec_mem_of_scaled_diff {K : Type} [NormedField K] {V : Submodule K (Vec2 n K)} {t : ℕ → K} {g : ℕ → SquareMatrix n K} {A : SquareMatrix n K}
    (h : Tendsto (fun j => t j • (g j - 1)) atTop (𝓝 A)) {v : Vec2 n K} (k : ∀ j, g j *ᵥ v - v ∈ V) : A *ᵥ v ∈ V :=
  (submodule_isClosed V).mem_of_tendsto (tendsto_mulVec h v) (.of_forall fun j => by
    rw [smul_mulVec, sub_mulVec, one_mulVec]; exact V.smul_mem _ (k j))

section
variable {g s s' : SquareMatrix n ℚ_[l]} {a v : Vec2 n ℚ_[l]} {V : centralizerSet n ℚ_[l]}
theorem logLimit_mem_idealizer (h : BoxInputIndex L g a) (k : ∀ v ∈ V, g *ᵥ v ∈ V) : a ∈ lieNormalizer L V := compat_iff.2 fun v u => h.elim fun _ h => limit_mulVec_mem_of_scaled_diff h.2 fun j =>
  sub_mem (mulVec_mem_of_mem_adjoin (S := {g}) (fun _ e => e ▸ k) (pow_mem (Algebra.self_mem_adjoin_singleton _ g) _) v u) u
theorem ad_mulVec_eq_zero_of_fixed3 (h : BoxInputIndex L g a) (k : g *ᵥ v = v) : ad L ℚ_[l] a *ᵥ v = 0 :=
  h.elim fun _ h => limit_mulVec_mem_of_scaled_diff (V := ⊥) h.2 fun j => sub_eq_zero.2 (pow_mulVec_eq_of_fixed k _)
theorem logLimit_conj (h : BoxInputIndex L g a) (p : harm L s) (i : s * s' = 1) : BoxInputIndex L (s * g * s') (s *ᵥ a) := h.imp fun m h => ⟨h.1, by
  rw [p.ad_mulVec_eq_conj i]
  refine (tendsto_mul (tendsto_mul tendsto_const_nhds h.2) tendsto_const_nhds).congr fun j => ?_
  rw [conj_pow3 i (mul_eq_one_comm.1 i), mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, i]⟩
theorem of_pow3 {k : ℕ} (z : 0 < k) (h : BoxInputIndex L (g ^ k) a) : BoxInputIndex L g a :=
  h.elim fun m h => ⟨k * m, Nat.mul_pos z h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
theorem exists_boxInput_transport {L₁ : LieLattice2 m} {J} (p : J ∈ periodPoints2 L₁) {φ : weights5 n m ℚ_[l]} {ψ : weights5 m n ℚ_[l]} (i : ψ * φ = 1) {g₁ : SquareMatrix m ℚ_[l]} (q : harm L₁ g₁) (e : g * φ = φ * g₁)
    (h : BoxInputIndex L g a) : ∃ a₁, BoxInputIndex L₁ g₁ a₁ ∧ ad L ℚ_[l] a * φ = φ * ad L₁ ℚ_[l] a₁ := by
  obtain ⟨k, z, h⟩ := h
  have e1 : ∀ (t : ℚ_[l]) j, t • (g ^ j - 1) * φ = φ * t • (g₁ ^ j - 1) := fun t j => by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    congr 2
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have h1 := (tendsto_mul h (tendsto_const_nhds (x := φ))).congr fun j => e1 _ _
  have h2 := (tendsto_mul (tendsto_const_nhds (x := ψ)) h1).congr fun j => (Matrix.mul_assoc _ _ _).symm.trans (by rw [i, Matrix.one_mul])
  obtain ⟨a₁, e2⟩ := E.LevelThreeApproximation.shiftDerivation p _ _ _ (fun j => ⟨pow_ne_zero j relativeMass, by
    rw [smul_inv_smul₀ (pow_ne_zero j relativeMass), add_sub_cancel]; exact isAut_pow q _⟩) tendsto_pow_prime_zero h2
  rw [e2] at h2
  exact ⟨a₁, ⟨k, z, h2⟩, tendsto_nhds_unique h1 (tendsto_mul tendsto_const_nhds h2)⟩
theorem heightAux_of_inverse (p : harm L g) (i : s * g = 1) (b : EntriesBounded2 1 g) (b' : EntriesBounded2 1 s) : hHeightAux4 L g :=
  ⟨⟨.of_mul_eq_one _ (mul_eq_one_comm.1 i), p⟩, b, by rwa [inv_eq_left_inv i]⟩
theorem formAlgebra_of_norm_le {j : ℕ} (h : ∀ p q, ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 2)) : FormAlgebra (l : ℝ)⁻¹ g 1 := fun p q =>
  (h p q).trans_lt ((pow_lt_self_of_lt_one₀ hrZeroCond trace_duality_and_real_span (by omega)).trans_eq Padic.norm_p)
end

variable {D : Datum2} {C : D.ThetaFamilyData} {k k' : ComplexSubfield} {y y' : Vec2 D.n ℝ} {σ : ℂ ≃+* ℂ} {u : ℕ → SquareMatrix D.n ℤ} {g g' : SquareMatrix D.n ℚ_[l]}
theorem exists_padic_limit_of_galois_action (h : C.GaloisCompatibleData σ y y' u) : ∃ g : SquareMatrix D.n ℚ_[l], HasTaggedMatrixLimit u g :=
  exists_limit_of_successive_congr fun j => (C.wf _ _ _ _ h).2.2.2.1 _ _ (integerLogHeight _) (pow_dvd_pow l j.le_succ)
theorem limit_close_of_congr_at_level (h : C.GaloisCompatibleData σ y y' u) (t : HasTaggedMatrixLimit u g) {j N : ℕ} (z : 0 < N) (d : l ^ j ∣ N) {A} (c : sameValueAt N (u N) A) (p q) :
    ‖(g - intMatrixCastLinearMap l A) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j :=
  have w := (C.wf _ _ _ _ h).2.2.2.1
  HasAdicLimit.controlled_approx_of_same_point t (fun i e => sameValueAt_trans (sameValueAt_symm (w _ _ (integerLogHeight i) (pow_dvd_pow l e))) (sameValueAt_trans (w _ _ z d) (sameValueAt_of_dvd d c))) p q
theorem pow_succ3 (h : C.GaloisCompatibleData σ y y u) (i : ℕ) : C.GaloisCompatibleData (σ ^ (i + 1)) y y fun N => u N ^ (i + 1) := by
  induction i with
  | zero => simpa using h
  | succ i ih => simp only [pow_succ _ (i + 1)]; exact C.mul _ _ _ _ _ _ _ h ih
variable (l C k y) in
def hImageMem4 : Set (SquareMatrix D.n ℚ_[l]) := {g | ∃ u, absoluteGaloisGroup C k y u ∧ HasTaggedMatrixLimit u g}
theorem one_mem_padicGaloisImage (h : y ∈ D.X) : 1 ∈ hImageMem4 l C k y := ⟨fun _ => 1, ⟨_, fun _ _ => rfl, (C.one y h y _).2 ⟨1, one_mem _,
  ((congrArg (· *ᵥ y) cast_integral_matrix_one).trans (one_mulVec y)).symm, fun _ _ => congr_refl2⟩⟩, castLinearMap_one (l := l) ▸ HasAdicLimit.const 1⟩
theorem mul_mem_padicGaloisImage (h : g ∈ hImageMem4 l C k y) (h' : g' ∈ hImageMem4 l C k y) : g * g' ∈ hImageMem4 l C k y := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', ⟨σ', a', b'⟩, c'⟩ := h'
  exact ⟨_, ⟨_, fun z w => (congrArg σ (a' z w)).trans (a z w), C.mul _ _ _ _ _ _ _ b' b⟩, HasAdicLimit.mul c c'⟩
theorem exists_inv_mem_padicGaloisImage (h : g ∈ hImageMem4 l C k y) : ∃ g' ∈ hImageMem4 l C k y, g' * g = 1 := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := h
  obtain ⟨u', b', e⟩ := C.inv _ _ _ _ b
  obtain ⟨g', c'⟩ := exists_padic_limit_of_galois_action (l := l) b'
  exact ⟨g', ⟨u', ⟨_, fun z w => σ.symm_apply_eq.2 (a z w).symm, b'⟩, c'⟩,
    ((HasAdicLimit.mul c' c).eq (.const 1) fun j => e _ (integerLogHeight j)).trans castLinearMap_one⟩
theorem padicGaloisImage_preserves_bracket (h : g ∈ hImageMem4 l C k y) : harm D.L g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  HasAdicLimit.smooth_hypersurfaces_result c fun j a => ((C.wf _ _ _ _ b).2.2.2.2 _ (integerLogHeight j) a).1
theorem padicGaloisImage_integral_automorphism (h : g ∈ hImageMem4 l C k y) : hHeightAux4 D.L g :=
  let ⟨_, ⟨_, _, c'⟩, i⟩ := exists_inv_mem_padicGaloisImage h
  heightAux_of_inverse (padicGaloisImage_preserves_bracket h) i (HasAdicLimit.rowSchedule h.choose_spec.2) (HasAdicLimit.rowSchedule c')
theorem mono40 (e : k ≤ k') (h : g ∈ hImageMem4 l C k' y) : g ∈ hImageMem4 l C k y :=
  let ⟨u, ⟨σ, a, b⟩, c⟩ := h
  ⟨u, ⟨σ, fun z w => a z (e w), b⟩, c⟩
theorem exists_pow_mem_image_of_finite_ext (f : FiniteDimensional ℚ k') (h : g ∈ hImageMem4 l C k y) : ∃ m, 0 < m ∧ g ^ m ∈ hImageMem4 l C k' y := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  obtain ⟨i, j, d, e⟩ : ∃ i j : ℕ, i < j ∧ ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := by
    obtain ⟨i, j, d, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i : ℕ => (σ ^ i).toRingHom.toRatAlgHom.comp k'.val
    have e' : ∀ z ∈ k', (σ ^ i) z = (σ ^ j) z := fun z w => DFunLike.congr_fun e ⟨z, w⟩
    exact d.lt_or_gt.elim (fun d => ⟨i, j, d, e'⟩) fun d => ⟨j, i, d, fun z w => (e' z w).symm⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt d
  refine ⟨m + 1, m.succ_pos, _, ⟨_, fun z w => (σ ^ i).injective ?_, pow_succ3 b m⟩, ?_⟩
  · rw [e z w, add_assoc, pow_add σ i]; rfl
  · clear d e
    induction m with
    | zero => simpa using c
    | succ m ih => simp only [pow_succ _ (m + 1)]; exact HasAdicLimit.mul ih c
theorem exists_int_multiple_commuting_ad {ω : SquareMatrix D.n ℚ} (h : ω ∈ W.boundedIntegralGeneratorData D) : ∃ (d : ℕ) (z : SquareMatrix D.n ℤ), 0 < d ∧ LinearGroup.queryKey z = (d : ℚ) • ω ∧
    ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := by
  obtain ⟨d, z, -, p, e, -⟩ := exists_common_denominator_matrix ω ω
  refine ⟨d, z, p, e, fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int ?_⟩
  simp only [Matrix.map_mul, ad_map_ringHom]
  rw [show z.map (Int.castRingHom ℚ) = _ from e, smul_mul_assoc, mul_smul_comm, h]
theorem uniformizationHoms_of_limit {x : ℕ → SquareMatrix D.n ℤ} (c : HasAdicLimit x g) (h : ∀ z : SquareMatrix D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ j, sameValueAt (l ^ j) (x j * z) (z * x j)) : CommutesWithGenerators D g := fun ω w => by
  obtain ⟨d, z, p, e, q⟩ := exists_int_multiple_commuting_ad w
  have := (c.mul (.const z)).eq ((HasAdicLimit.const z).mul c) (h z q)
  rw [← ratCast_intMap_eq_padicCast, show z.map _ = _ from e, show hqMem3 ℚ_[l] _ = _ from cast_matrix_smul _ ω, smul_mul_assoc, mul_smul_comm] at this
  exact smul_right_injective _ (by simpa using p.ne') this
theorem padicGaloisImage_commutes_centralizer (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (h : g ∈ hImageMem4 l C k y) : CommutesWithGenerators D g :=
  let ⟨_, ⟨_, _, b⟩, c⟩ := h
  uniformizationHoms_of_limit c fun z q j => eq_zero_of_posDef_conj D C _ _ _ _ b z q _ (integerLogHeight j)
theorem HasAdicLimit.on (h : HasAdicLimit x a) (h' : HasAdicLimit x' b) {U : RationalSubspace n} (c : ∀ A, matrixCentralizer A ∈ U → ∀ j i, ((l ^ j : ℕ) : ℤ) ∣ (x j *ᵥ A - x' j *ᵥ A) i)
    {t : Vec2 n ℚ} (m : t ∈ U) : a *ᵥ indexMap2 t = b *ᵥ indexMap2 t := by
  obtain ⟨d, A, -, p, e1, -⟩ := exists_common_denominator_vec t t
  have e2 : (fun i => (A i : ℚ_[l])) = (d : ℚ_[l]) • indexMap2 t := funext fun i => by
    simpa [matrixCentralizer, indexMap2] using congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun e1 i)
  have := (h.mul (.const (replicateCol (Fin 1) A))).eq (h'.mul (.const (replicateCol (Fin 1) A))) fun j i _ =>
    c A (e1 ▸ U.smul_mem _ m) j i
  have hMulVecEq : (a *ᵥ fun i => (A i : ℚ_[l])) = b *ᵥ fun i => (A i : ℚ_[l]) := funext fun i => congrFun₂ this i 0
  rw [e2, mulVec_smul, mulVec_smul] at hMulVecEq
  exact smul_right_injective _ (by simpa using p.ne') hMulVecEq
theorem padicGaloisImage_fixes_subspace (t1 : StabilizerFixesCentralizerModLevel) (h : g ∈ hImageMem4 l C k y) {U : RationalSubspace D.n} (e : ∀ t ∈ U, IsKilledByAd D y t) {t : Vec2 D.n ℚ} (m : t ∈ U) :
    g *ᵥ indexMap2 t = indexMap2 t := by
  obtain ⟨u, ⟨σ, -, b⟩, c⟩ := h
  have := HasAdicLimit.on c (.const 1) (fun A q j i => by rw [one_mulVec]; exact t1 D C σ y u b A (e _ q) _ i (integerLogHeight j)) m
  rwa [castLinearMap_one, one_mulVec] at this
theorem galoisLieAlgebra_le_of_generators {V : centralizerSet D.n ℚ_[l]} (h : ∀ ω ∈ W.boundedIntegralGeneratorData D, ∀ g ∈ hImageMem4 l C k y, ∀ a, BoxInputIndex D.L g a → toPadicSquareMatrix ω *ᵥ a ∈ V) : lAdicLieSpan l C k y ≤ V :=
  Submodule.span_le.2 fun _ ⟨ω, w, u, g, a, p, q, s, e⟩ => e ▸ h ω w g ⟨u, p, q⟩ a s
theorem mulVec_mem_points {ω a} (w : ω ∈ W.boundedIntegralGeneratorData D) (h : g ∈ hImageMem4 l C k y) (s : BoxInputIndex D.L g a) : toPadicSquareMatrix ω *ᵥ a ∈ lAdicLieSpan l C k y :=
  let ⟨u, p, q⟩ := h
  Submodule.subset_span ⟨ω, w, u, g, a, p, q, s, rfl⟩
theorem lie_mem' {a} (h : g ∈ hImageMem4 l C k y) (s : BoxInputIndex D.L g a) : a ∈ lAdicLieSpan l C k y := by
  have := mulVec_mem_points (mem_centralizer_iff3.1 (one_mem (adCentralizer D.L ℚ))) h s
  rwa [show toPadicSquareMatrix 1 = 1 from castMatrix_one4, one_mulVec] at this
theorem galoisLieAlgebra_endo_stable {ω} (w : ω ∈ W.boundedIntegralGeneratorData D) : ∀ a ∈ lAdicLieSpan l C k y, toPadicSquareMatrix ω *ᵥ a ∈ lAdicLieSpan l C k y :=
  galoisLieAlgebra_le_of_generators (V := (lAdicLieSpan l C k y).comap (toPadicSquareMatrix ω).mulVecLin) fun ω' w' g h a s => by
    have := mulVec_mem_points (mem_centralizer_iff3.1 (mul_mem (mem_centralizer_iff3.2 w) (mem_centralizer_iff3.2 w'))) h s
    rwa [show toPadicSquareMatrix _ = _ from castMatrix_mul6 _ _, ← mulVec_mulVec] at this
theorem galoisLieAlgebra_image_stable (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) (h : g ∈ hImageMem4 l C k y) : ∀ a ∈ lAdicLieSpan l C k y, g *ᵥ a ∈ lAdicLieSpan l C k y :=
  galoisLieAlgebra_le_of_generators (V := (lAdicLieSpan l C k y).comap g.mulVecLin) fun ω w g₁ h₁ a s => by
    obtain ⟨g', m, i⟩ := exists_inv_mem_padicGaloisImage h
    have := mulVec_mem_points w (mul_mem_padicGaloisImage (mul_mem_padicGaloisImage h h₁) m) (logLimit_conj s (padicGaloisImage_preserves_bracket h) (mul_eq_one_comm.1 i))
    rwa [mulVec_mulVec, ← padicGaloisImage_commutes_centralizer eq_zero_of_posDef_conj h ω w, ← mulVec_mulVec] at this
theorem galoisLieAlgebra_le_idealizer (eq_zero_of_posDef_conj : CorrespondenceCommutesWithCentralizer) : lAdicLieSpan l C k y ≤ lieNormalizer D.L (lAdicLieSpan l C k y) := galoisLieAlgebra_le_of_generators fun ω w g h a s => compat_iff.2 fun b m => by
  rw [show ad D.L _ (toPadicSquareMatrix ω *ᵥ a) *ᵥ b = _ from ad_endo_mulVec_comm (ratCastMatrix_mem_adCentralizer (mem_centralizer_iff3.2 w)) a b]
  exact compat_iff.1 (logLimit_mem_idealizer s (galoisLieAlgebra_image_stable eq_zero_of_posDef_conj h)) _ (galoisLieAlgebra_endo_stable w b m)
theorem galoisLieAlgebra_mono_of_finite_ext (size2 : LogarithmExistence) (f : FiniteDimensional ℚ k') : lAdicLieSpan l C k y ≤ lAdicLieSpan l C k' y := galoisLieAlgebra_le_of_generators fun ω w g h a s => by
  obtain ⟨m, z, h'⟩ := exists_pow_mem_image_of_finite_ext f h
  obtain ⟨a', s'⟩ := (size2 _ D.L l _ ⟨_, D.mem⟩ (padicGaloisImage_integral_automorphism h')).1
  obtain ⟨q, -, rfl⟩ := ((size2 _ D.L l _ ⟨_, D.mem⟩ (padicGaloisImage_integral_automorphism h)).2 a' (of_pow3 z s')).2.1 a s
  rw [mulVec_smul]
  exact Submodule.smul_mem _ _ (mulVec_mem_points w h' s')
theorem padicGaloisImage_close_to_one {j : ℕ} (h : ∀ u, absoluteGaloisGroup C k y u → ∃ N, 0 < N ∧ l ^ j ∣ N ∧ sameValueAt N (u N) 1) (m : g ∈ hImageMem4 l C k y) (p q) :
    ‖(g - 1) p q‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  obtain ⟨u, ⟨σ, a, b⟩, c⟩ := m
  obtain ⟨N, z, d, e⟩ := h u ⟨σ, a, b⟩
  exact castLinearMap_one (l := l) ▸ limit_close_of_congr_at_level b c z d e p q

omit [Fact l.Prime]
theorem supported_on_mono (h : C.Support2 k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.Support2 k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem mono20 {η η' : ℝ} (h : C.HasIntegralHeightBound k y η) (e : η ≤ η') : C.HasIntegralHeightBound k y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨(h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem exists_integralSize (h : C.Support2 k y) : ∃ η, C.HasIntegralHeightBound k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  choose m c z e using fun i => E.galoisDescent2.exists_int_mul_bounded (x := C.θ 3 y i / C.θ 3 y j)
    ((Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have M0 : ((∏ i, m i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => z i)
  refine ⟨‖((∏ i, m i : ℤ) : ℂ)‖ + ∑ i, c i, by positivity, (∏ i, m i : ℤ) / C.θ 3 y j, div_ne_zero M0 a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine ⟨mul_mem (intCast_mem k _) (h.2.2.2 i j), ?_, fun σ => ?_⟩
  · obtain ⟨d, e1⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [e1, mul_comm (m i), Int.cast_mul, mul_assoc]
    exact (isIntegral_algebraMap (x := d)).mul (e i).1
  · have e1 := (e i).2 σ
    rw [map_mul, norm_mul, map_intCast] at e1 ⊢
    rw [Real.exp_add]
    refine mul_le_mul ((le_add_of_nonneg_right one_pos.le).trans (Real.add_one_le_exp _)) (((le_mul_of_one_le_left (norm_nonneg _) ?_).trans
      e1).trans (Real.exp_le_exp.2 (Nat.cast_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))))
      (norm_nonneg _) (Real.exp_pos _).le
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (z i)
theorem arithmeticAction_mem_of_terms {M : ℕ} {γ : IntGL D.n} (m : γ ∈ D.level2 M) (h : y ∈ D.X) : act2 γ y ∈ D.X :=
  (((canonical_heights_holds3 D M).1 γ).1 m).1.2.le ⟨y, h, rfl⟩
theorem arithmeticAction_preserves_support {γ : IntGL D.n} (m : γ ∈ D.level2 3) (h : C.Support2 k y) {η} (h' : C.HasIntegralHeightBound k y η) :
    C.Support2 k (act2 γ y) ∧ C.HasIntegralHeightBound k (act2 γ y) η := by
  obtain ⟨s, z, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y h.1 _ (arithmeticAction_mem_of_terms m h.1)).2 ⟨γ, m, rfl⟩
  obtain ⟨p, t, z', q⟩ := h'
  refine ⟨⟨arithmeticAction_mem_of_terms m h.1, h.2.1, h.2.2.1, fun i j => ?_⟩, p, t / s, div_ne_zero z' z, fun i => ?_⟩
  · rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ z]
    exact h.2.2.2 i j
  · rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ z]
    exact q i
end PureShimura2.E7
