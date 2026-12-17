/- Reading edition
Develops width subgroups for valuations, their conjugation and transport under
homomorphisms, lifts arithmetic elements along reductions, and combines these inputs to
show modular images have finite index.
-/

import P.PureShimura.L.LiftedCellExistenceAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.ModularImageIndex
open Matrix Finset LevelBoundAlgebraic LiftedCellExistence
open E (ComplexSubfield)
open W (reindexRat)

section
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {v : Val K} {r r' b : ℝ} {g k : GL (Fin n) K}
theorem mono46 {ι κ : Type} {A : Matrix ι κ K} (h : RationalPeriodMap v r A) (l : r ≤ r') : RationalPeriodMap v r' A := fun i j => (h i j).trans l
theorem neg4 {ι κ : Type} {A : Matrix ι κ K} (h : RationalPeriodMap v r A) : RationalPeriodMap v r (-A) := fun i j => (v.ν.map_neg _).trans_le (h i j)
theorem intMatrix_bounded_one {ι κ : Type} (A : Matrix ι κ ℤ) : RationalPeriodMap v 1 (height_mul2 K A) := fun _ _ =>
  v.add7.apply_intCast_le_one (by simp) v.ν.map_one v.ν.map_neg
theorem mem_width_iff (p : 0 ≤ r) : g ∈ congruenceSubgroup3 L v r ↔ g ∈ G L K ∧ Control v 1 g ∧ RationalPeriodMap v r (g.1 - 1) := by
  refine ⟨fun h => ⟨h.1, ⟨h.2.1.1, h.2.2.1⟩, abs_of_nonneg p ▸ h.2.1.2⟩, fun ⟨a, b, c⟩ => ⟨a, ⟨b.1, (abs_of_nonneg p).symm ▸ c⟩, b.2, ?_⟩⟩
  change RationalPeriodMap v _ (g⁻¹.1 - 1)
  rw [abs_of_nonneg p, show g⁻¹.1 - 1 = -(g⁻¹.1 * (g.1 - 1)) by rw [mul_sub, Units.inv_mul, mul_one, neg_sub]]
  exact neg4 (one_mul r ▸ b.2.mul c one_pos.le p)
theorem width_mono2 (p : 0 ≤ r) (l : r ≤ r') : congruenceSubgroup3 L v r ≤ congruenceSubgroup3 L v r' := fun _ h =>
  let ⟨a, b, c⟩ := (mem_width_iff p).1 h; (mem_width_iff (p.trans l)).2 ⟨a, b, mono46 c l⟩
theorem mul26 (h : Control v r g) (h' : Control v r' k) (p : 0 ≤ r) (p' : 0 ≤ r') : Control v (r * r') (g * k) :=
  ⟨h.1.mul h'.1 p p', by rw [_root_.mul_inv_rev, mul_comm r]; exact h'.2.mul h.2 p' p⟩
theorem conj_mem_width (hg : g ∈ G L K) (h : Control v b g) (m : k ∈ congruenceSubgroup3 L v r) (exists_injective_family_of_distinct_fibers : 0 ≤ b) (p : 0 ≤ r) (l : b * r * b ≤ 1) :
    g⁻¹ * k * g ∈ congruenceSubgroup3 L v (b * r * b) := by
  have f : ∀ k ∈ congruenceSubgroup3 L v r, RationalPeriodMap v (b * r * b) ((g⁻¹ * k * g).1 - 1) := fun k m => by
    rw [show (g⁻¹ * k * g).1 - 1 = g⁻¹.1 * (k.1 - 1) * g.1 by
      rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]]
    exact (h.2.mul ((mem_width_iff p).1 m).2.2 exists_injective_family_of_distinct_fibers p).mul h.1 (mul_nonneg exists_injective_family_of_distinct_fibers p) exists_injective_family_of_distinct_fibers
  have f' : ∀ k ∈ congruenceSubgroup3 L v r, RationalPeriodMap v 1 (g⁻¹ * k * g).1 := fun k m => by simpa using (mono46 (f k m) l).add entryBound_one
  exact (mem_width_iff (by positivity)).2 ⟨mul_mem (mul_mem (inv_mem hg) m.1) hg, ⟨f' k m, by
    simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using f' _ (inv_mem m)⟩, f k m⟩
end
theorem conj_mem_level_subgroup {D : Datum2} {M : ℕ} {δ w : FiniteGrowthAlgebra D.n} (g : DominatesLogIterates D M δ w) (l : pairConsistencyIndicator) {k η : padicGL D.n l} (hk : k ∈ g.P l)
    (h : η ∈ congruenceSubgroup3 D.L (padicVal l) ‖((M ^ 3 : ℕ) : ℚ_[l])‖) : (k * g.t l)⁻¹ * η * (k * g.t l) ∈ g.K' l := by
  obtain ⟨-, a, b, c, d⟩ := (g.lo l).level2
  obtain ⟨k1_2, k2, -⟩ := (mem_width_iff (norm_nonneg _)).1 (a hk)
  have p : (0 : ℝ) < l.1 ^ M.factorization l := pow_pos (one_pos.trans (one_le_prime l)) _
  have e : 1 * l.1 ^ M.factorization l * ‖((M ^ 3 : ℕ) : ℚ_[l])‖ * (1 * l.1 ^ M.factorization l) =
      ((l.1 : ℝ) ^ M.factorization l)⁻¹ := by
    rw [Nat.cast_pow, norm_pow, norm2 l g.pos.2.1]; field_simp
  exact b (e ▸ conj_mem_width (mul_mem k1_2 c) (mul26 k2 d one_pos.le p.le) h (by positivity) (norm_nonneg _)
    (e ▸ inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_prime l).le)))
section
variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q)
theorem ext_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (k : SquareMatrix D.n R) : (b.ext R k).map f = b.ext R' (k.map f) := by
  ext; simp [GaloisTransferData.ext, height_mul2, Matrix.sum_apply, mul_apply]
theorem boundedEntries_ext {K : Type} [Field K] {v : Val K} {r : ℝ} {k : SquareMatrix D.n K} (h : RationalPeriodMap v r k) (p : 0 ≤ r) : RationalPeriodMap v r (b.ext K k) := fun i j => by
  rw [GaloisTransferData.ext, Matrix.sum_apply]
  exact nu_sum_le _ p fun a _ => by simpa using ((intMatrix_bounded_one _).mul h one_pos.le p).mul (intMatrix_bounded_one (b.X a)) (by simpa) one_pos.le i j
theorem hom_maps_width {K : Type} [Field K] {v : Val K} {r : ℝ} {Φ : G D.L K →* G D₁.L K} (h : ∀ k, (Φ k).1.1 = b.ext K k.1.1) (p : 0 ≤ r)
    (k : G D.L K) (m : k.1 ∈ congruenceSubgroup3 D.L v r) : (Φ k).1 ∈ congruenceSubgroup3 D₁.L v r := by
  obtain ⟨-, a, c⟩ := (mem_width_iff p).1 m
  refine (mem_width_iff p).2 ⟨(Φ k).2, ⟨h k ▸ boundedEntries_ext b a.1 one_pos.le, ?_⟩, ?_⟩
  · rw [← InvMemClass.coe_inv, ← map_inv, h]; exact boundedEntries_ext b a.2 one_pos.le
  · have := h 1
    rw [map_one] at this
    rw [h, show (1 : SquareMatrix D₁.n K) = b.ext K 1 from this, GaloisTransferData.ext, GaloisTransferData.ext, ← sum_sub_distrib]
    simpa only [GaloisTransferData.ext, Matrix.mul_sub, Matrix.sub_mul] using boundedEntries_ext b c p
theorem exists_lift_arith_element (arithmetic_group_properties_hold : arithmeticGroupFacts) (ex : ResiduePowerLifting) (e : ε ∈ lieCenter D.L ℂ) {g : FiniteGrowthAlgebra D.n} (h : g ∈ Q D) : ∃ g₁ ∈ Q D₁,
    g₁.1 * height_mul2 ℚ b.ι = height_mul2 ℚ b.ι * g.1 ∧ ∀ l : pairConsistencyIndicator, (shiftedCoordEval l g₁).1 = b.ext _ (shiftedCoordEval l g).1 ∧ (shiftedCoordEval l g₁)⁻¹.1 = b.ext _ (shiftedCoordEval l g)⁻¹.1 := by
  obtain ⟨Φ, hΦ⟩ := (ex _ _ _ _ _ b e).1 ℚ (Rat.castHom ℂ)
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have k : ∀ (l : pairConsistencyIndicator) a, (shiftedCoordEval l (Φ a).1).1 = b.ext _ (shiftedCoordEval l a.1).1 := fun l a =>
    (congrArg (·.map (Rat.castHom ℚ_[l])) (hΦ a).1).trans (ext_map b _ _)
  refine ⟨Φ ⟨g, h.1⟩, ((arithmetic_group_properties_hold D₁).1 _ (Φ _).2).2.2 ⟨_, b.quarterMin.2.2.1.2.2.2.1 _ hBaseMemX, ?_⟩, (hΦ _).2.1, fun l => ⟨k l _, ?_⟩⟩
  · have := b.quarterMin.2.2.1.2.2.2.1 _ ((((arithmetic_group_properties_hold D).1 g h.1).2.1.1 h).2.2.2 _ hBaseMemX)
    change realMatrix _ *ᵥ realMatrix _ *ᵥ _ ∈ _ at this ⊢
    rwa [mulVec_mulVec, ← L.ratMatrixToReal_mul, (hΦ _).2.1, L.ratMatrixToReal_mul, ← mulVec_mulVec]
  · rw [← map_inv, ← map_inv, ← InvMemClass.coe_inv, ← map_inv]; exact k l _
end
theorem stepIndex {Γ H : Type} [Group Γ] [Group H] (ϱ : Γ →* H) (S : Subgroup H) (s : Finset H) (h : ∀ g, ∃ a ∈ s, a⁻¹ * ϱ g ∈ S) :
    (S.comap ϱ).index ≠ 0 ∧ (S.comap ϱ).index ≤ s.card := by
  choose a a1 a2 using h
  have f : Function.Injective fun x : Γ ⧸ S.comap ϱ => (⟨a x.out, a1 _⟩ : s) := fun x y e => by
    have := mul_mem (inv_mem (a2 x.out)) ((show a x.out = a y.out from Subtype.ext_iff.1 e) ▸ a2 y.out : (a x.out)⁻¹ * ϱ y.out ∈ S)
    rw [← x.out_eq, ← y.out_eq]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using this)
  have := Finite.of_injective _ f
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ f).trans_eq (by simp)⟩
variable {D D' : Datum2} {i : Support2 D D'} {c q c₁ C C' q₁ : ℕ} {s : BoundedReductionData i c q} {τ : SeparationBoundData s}
theorem level_factorization_le_outside (κ : LiftedCellData τ c₁ C C' q₁) {l : pairConsistencyIndicator} (m : l ∉ τ.𝓛) : κ.M.factorization l ≤ C' * q₁.factorization l := by
  have : (l.1 ^ κ.M.factorization l).Coprime (τ.N ^ 2) := Nat.Coprime.pow _ _ (Nat.Coprime.prod_right fun a h =>
    Nat.Coprime.pow_right _ ((Nat.coprime_primes l.2 a.2).2 fun e => m (Subtype.ext e ▸ h)))
  simpa using (l.2.pow_dvd_iff_le_factorization (pow_pos κ.b.quarterMin.2.1 _).ne').1
    (this.dvd_of_dvd_mul_right ((Nat.ordProj_dvd _ _).trans κ.num.2.2.2.2))
theorem dim_le_bound (κ : LiftedCellData τ c₁ C C' q₁) : D.n ≤ c₁ :=
  (κ.b.quarterMin.2.2.1.2.1.ge.trans (rank_le_height _)).trans ((Nat.le_add_right _ _).trans κ.num.2.1)

theorem modularImageFiniteIndex_of_inputs (lim : TaggedLimitProperty) (step_of_residuePowerLifting : DeepCongruenceInPGroup) (left_independent_input_proof : PadicCosetCountBound) (ex : ResiduePowerLifting) (arithmetic_group_properties_hold : arithmeticGroupFacts) (divisor_bound_holds : divisorCountBounds) : ModularImageFiniteIndex := by
  intro C₃ c c₁
  obtain ⟨C₀, step_of_residuePowerLifting⟩ := step_of_residuePowerLifting c c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨_, step_of_residuePowerLifting⟩ := step_of_residuePowerLifting C C' hC
  refine ⟨C₃ + (C + 3 * C') * c₁ ^ 2, fun D D' i q s τ q₁ κ => ?_⟩
  replace step_of_residuePowerLifting := step_of_residuePowerLifting D D' i q s τ q₁ κ
  have hFamilyCondition := s.proj2.1.fa.2.2.1
  choose Φ hΦ using fun l : pairConsistencyIndicator => (ex _ _ _ _ _ κ.b hFamilyCondition).1 _ (τ.v l).κ
  have M0 : 0 < κ.M ^ 3 := pow_pos κ.g.pos.2.1 3
  refine ⟨⟨⟨{X | ∃ A : SquareMatrix D.n ℤ, A.map Int.cast = X ∧ ∀ l : pairConsistencyIndicator, ∃ k, Control (padicVal l) 1 k.1 ∧ (Φ l k).1 ∈ κ.g.P l ∧
    RationalPeriodMap (padicVal l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (k.1.1 - height_mul2 _ A)}, ?_⟩, 1, Matrix.map_one _ Int.cast_zero Int.cast_one, fun l =>
      ⟨1, ⟨entryBound_one, entryBound_one⟩, by rw [map_one]; exact one_mem _, fun a b => by simp [height_mul2]⟩⟩, ?_, ?_⟩
  · rintro _ _ ⟨A, rfl, a⟩ ⟨B, rfl, b⟩
    refine ⟨A * B, Matrix.map_mul (f := Int.castRingHom _), fun l => ?_⟩
    obtain ⟨k, k1_2, k2, hLower8⟩ := a l
    obtain ⟨k', k1', hMappedFactorMem, hFactorBound⟩ := b l
    refine ⟨k * k', one_mul (1 : ℝ) ▸ mul26 k1_2 k1' one_pos.le one_pos.le, by rw [map_mul]; exact mul_mem k2 hMappedFactorMem, ?_⟩
    rw [show (k * k').1.1 - height_mul2 _ (A * B) = k.1.1 * (k'.1.1 - height_mul2 _ B) + (k.1.1 - height_mul2 _ A) * height_mul2 _ B by
      rw [show height_mul2 ℚ_[l] (A * B) = height_mul2 _ A * height_mul2 _ B from Matrix.map_mul (f := Int.castRingHom _), Subgroup.coe_mul, Units.val_mul]
      noncomm_ring]
    exact RationalPeriodMap.add (by simpa only [one_mul] using k1_2.1.mul hFactorBound one_pos.le (norm_nonneg _))
      (by simpa only [mul_one] using hLower8.mul (intMatrix_bounded_one B) (norm_nonneg _) one_pos.le)
  · rintro R r2 hRCondition γ₀ hγ ⟨A, hA, a⟩ α hα
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hα
    obtain ⟨hGammaImageCondition, hLocalGammaBounds⟩ := (((arithmetic_group_properties_hold D).2.1 3 _ three_pos).2 dvd_rfl).1 ⟨γ₀, hγ, rfl⟩
    obtain ⟨γ₁, g1, g2, hGammaRelation⟩ := exists_lift_arith_element κ.b arithmetic_group_properties_hold ex hFamilyCondition hGammaImageCondition
    obtain ⟨y, hy, γ, hγ, e⟩ := hRCondition (γ₁⁻¹ * x) ⟨mul_mem (inv_mem g1) (r2 hx).1, fun l => by
      obtain ⟨k₀, p₀, p₁⟩ := (r2 hx).2 l
      obtain ⟨k, k1_2, k2, hLower8⟩ := a l
      obtain ⟨hLocalEntryBound, hLocalMatrixBound, -⟩ := (mem_width_iff (norm_nonneg _)).1 (hLocalGammaBounds l)
      have hMatrixDiffBound : RationalPeriodMap (padicVal l) ‖((κ.M ^ 3 : ℕ) : ℚ_[l])‖ (height_mul2 _ A - (shiftedCoordEval l (std_properties γ₀)).1) := fun a b => by
        obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ hA a b).symm
        change ‖((A a b : ℤ) : ℚ_[l]) - ((γ₀.1 a b : ℚ) : ℚ_[l])‖ ≤ _
        rw [Rat.cast_intCast, ← Int.cast_sub, hz, Int.cast_mul, norm_mul, Int.cast_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one z)
      have := conj_mem_level_subgroup κ.g l (mul_mem (inv_mem k2) p₀) (hom_maps_width κ.b (fun k => (hΦ l k).1) (norm_nonneg _) (⟨_, hLocalEntryBound⟩⁻¹ * k)
        ((mem_width_iff (norm_nonneg _)).2 ⟨Subtype.property _, one_mul (1 : ℝ) ▸ mul26 ⟨hLocalMatrixBound.2, hLocalMatrixBound.1⟩ k1_2 one_pos.le one_pos.le, by
          have := hLocalMatrixBound.2.mul (hLower8.add hMatrixDiffBound) one_pos.le (norm_nonneg _)
          rwa [one_mul, sub_add_sub_cancel, mul_sub, Units.inv_mul] at this⟩))
      rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv,
        show (Φ l ⟨_, hLocalEntryBound⟩).1 = shiftedCoordEval l γ₁ from Units.ext ((hΦ l _).1.trans (hGammaRelation l).1.symm)] at this
      exact ⟨_, mul_mem (inv_mem k2) p₀, by simpa [mul_assoc] using mul_mem this p₁⟩⟩
    refine ⟨_, mem_image_of_mem _ hy, γ⁻¹, inv_mem hγ, ?_⟩
    change _ * (std_properties γ₀).1 = (std_properties γ⁻¹).1 * _
    rw [map_inv, e, Matrix.mul_assoc, ← g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul]
    congr 2
    group
  intro Γ _ ρ hRho h
  choose ϱ li _ using fun l : pairConsistencyIndicator => lim D Γ ρ l (τ.v l) hRho
  have hLocalComapBound : ∀ (l : pairConsistencyIndicator) j, j ≤ (C + 3 * C') * q₁.factorization l → let H := (congruenceSubgroup3 D.L (padicVal l) (l.1 ^ j)⁻¹).comap (ϱ l)
      H.index ≠ 0 ∧ H.index ≤ l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) := fun l j hj => by
    obtain ⟨t, t1, t2⟩ := left_independent_input_proof _ D.L l 0 j
    have := stepIndex (ϱ l) _ t fun g => t2 _ (li l g).1.1 ((pow_zero (l.1 : ℝ)).symm ▸ ((mem_width_iff (norm_nonneg _)).1 (li l g).1).2.1)
    refine ⟨this.1, this.2.trans (t1.trans (Nat.pow_le_pow_right l.2.pos ?_))⟩
    rw [mul_zero, zero_add, mul_right_comm]
    exact Nat.mul_le_mul hj (Nat.pow_le_pow_left (dim_le_bound κ) 2)
  classical
  have key : ∀ l : pairConsistencyIndicator, ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ (if l ∈ τ.𝓛 then C₃ else 1) *
      l.1 ^ ((C + 3 * C') * c₁ ^ 2 * q₁.factorization l) ∧ ∀ g ∈ H, (Φ l ⟨_, (li l g).1.1⟩).1 ∈ κ.g.P l := fun l => by
    split_ifs with m
    · obtain ⟨a, b⟩ := h l m _ (li l)
      obtain ⟨a', b'⟩ := hLocalComapBound l (C * q₁.factorization l) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      exact ⟨_, Subgroup.index_inf_ne_zero a a', Subgroup.index_inf_le.trans (Nat.mul_le_mul b b'), fun g k =>
        step_of_residuePowerLifting l m _ k.2 k.1 _ (Subtype.property _) (hΦ l _).1⟩
    · obtain ⟨a', b'⟩ := hLocalComapBound l (3 * κ.M.factorization l) (by nlinarith only [level_factorization_le_outside κ m, Nat.zero_le (C * q₁.factorization l)])
      exact ⟨_, a', b'.trans_eq (one_mul _).symm, fun g k => (κ.off l m).2.1 ▸
        hom_maps_width κ.b (fun k => (hΦ l k).1) (by positivity) _ k⟩
  choose H h1 h2 h3 using key
  refine ⟨⨅ l : κ.g.T, H l, Subgroup.index_iInf_ne_zero fun l => h1 l, (Subgroup.index_iInf_le _).trans ?_, fun g m =>
    ⟨_, rfl, fun l => ?_⟩⟩
  · have hNPos : 0 < i.N := s.hy.2.2.2.2.2.2.2.2.1.1
    obtain ⟨_, hIndexAtZero⟩ := divisor_bound_holds 0
    rw [prod_coe_sort κ.g.T fun l => (H l).index]
    refine (prod_le_prod' fun l _ => h2 l).trans ?_
    rw [prod_mul_distrib, prod_ite_mem, prod_const, pow_add]
    refine Nat.mul_le_mul ((pow_le_pow_mul3 (abs_le_bound le_rfl C₃) _).trans ?_) ((Nat.le_of_dvd (pow_pos κ.b.quarterMin.2.1 _) (prod_pow_dvd _ _ fun l _ => by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ _) _)).trans (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_right _ ((pow_pos two_pos _).trans_le (hIndexAtZero _ hNPos).2)) _))
    rw [pow_mul']
    refine Nat.pow_le_pow_left (((Nat.pow_le_pow_right two_pos (card_le_card_of_injOn Subtype.val (fun l m => ?_)
      Subtype.val_injective.injOn)).trans (hIndexAtZero _ hNPos).2).trans (Nat.le_mul_of_pos_left _ κ.b.quarterMin.2.1)) _
    obtain ⟨-, a, b, -⟩ := τ.pl l (mem_inter.1 m).2
    exact Nat.mem_primeFactors.2 ⟨l.2, (dvd_pow_self _ a.ne').trans b, hNPos.ne'⟩
  by_cases t : l ∈ κ.g.T
  · exact ⟨_, ((mem_width_iff (norm_nonneg _)).1 (li l g).1).2.1, h3 l g (Subgroup.mem_iInf.1 m ⟨l, t⟩), (li l g).2 _ M0⟩
  · refine ⟨1, ⟨entryBound_one, entryBound_one⟩, by rw [map_one]; exact one_mem _, ?_⟩
    rw [Nat.cast_pow, norm_pow, norm2 l κ.g.pos.2.1, Nat.factorization_eq_zero_of_not_dvd (mt (κ.g.pos.2.2.2 l).2 t), pow_zero,
      inv_one, one_pow, sub_eq_add_neg]
    exact entryBound_one.add (neg4 (intMatrix_bounded_one _))

end PureShimura2.PadicLevelBounds.ModularImageIndex
