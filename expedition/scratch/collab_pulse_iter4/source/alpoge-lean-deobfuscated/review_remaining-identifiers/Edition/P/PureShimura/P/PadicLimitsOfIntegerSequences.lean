/- Reading edition
Reduces linear and centralizer statements to integer coordinates and builds p-adic numbers
and matrices as limits of compatible integer sequences, yielding p-adic representations in
bounded width subgroups.
-/

import P.PureShimura.A.ArithmeticMonodromyReductionSteps
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.HasTaggedMatrixLimit
open Matrix Filter
open L (harm mem_span_iff_functionals mem_rationalSpan_iff_forall_functional adLinear)
open GeometricPointStabilizers (DegreeCompatible IsTrivialModOnSubspace)
open SubdataAndModularForms (hMem8)
section
variable {n : ℕ} {L : LieLattice2 n} {K K' : Type} [Field K] [Field K'] {g : GL (Fin n) K}
def augmentedCoords {ι : Type} (R : Type) [CommRing R] (a : ι → ℤ) : ι → R := fun i => a i
theorem den {ι : Type} [Fintype ι] (x : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ a : ι → ℤ, ∀ i, (a i : ℚ) = d * x i := by
  refine ⟨∏ i, (x i).den, Finset.prod_pos fun i _ => (x i).pos, ?_⟩
  have : ∀ i, ∃ a : ℤ, (a : ℚ) = (∏ i, (x i).den : ℕ) * x i := fun i => by
    obtain ⟨k, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    exact ⟨k * (x i).num, by rw [e]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  choose a h using this
  exact ⟨a, h⟩
theorem span_cast_le_of_int [CharZero K] {U : RationalSubspace n} {P : Submodule K (Vec2 n K)} (h : ∀ a, matrixCentralizer a ∈ U → augmentedCoords K a ∈ P) :
    Submodule.span K ((fun x i => (x i : K)) '' (U : Set (Vec2 n ℚ))) ≤ P := Submodule.span_le.2 (by
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨d, d0, a, e⟩ := den x
  have e1 : matrixCentralizer a = (d : ℚ) • x := funext e
  have e2 : augmentedCoords K a = (d : K) • fun i => (x i : K) := funext fun i => by
    have := congrArg (Rat.cast : ℚ → K) (e i)
    simpa [augmentedCoords] using this
  exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 (e2 ▸ h a (e1 ▸ U.smul_mem _ m)))
theorem linearMap_ext_intCoords [CharZero K] {M : Type} [AddCommGroup M] [Module K M] (f f' : Vec2 n K →ₗ[K] M) (h : ∀ a, f (augmentedCoords K a) = f' (augmentedCoords K a)) (x) :
    f x = f' x := span_cast_le_of_int (U := ⊤) (P := f.eqLocus f') (fun a _ => h a) (mem_span_iff_functionals.2 fun _ => trivial)
theorem ad_map_ringHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Vec2 n R) : ad L S (f ∘ x) = (ad L R x).map f := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem ad_intCast4 (R : Type) [CommRing R] (a : Vec2 n ℤ) : ad L R (augmentedCoords R a) = height_mul2 R (ad L ℤ a) := ad_map_ringHom (Int.castRingHom R) a
theorem intMatrix_cast_mul {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    height_mul2 R (A * B) = height_mul2 R A * height_mul2 R B := Matrix.map_mul (f := Int.castRingHom R)
theorem map_intCast_matrix2 {a b : Type} (κ : K →+* K') (A : Matrix a b ℤ) : (height_mul2 K A).map κ = height_mul2 K' A := Matrix.ext fun _ _ => map_intCast κ _
theorem map_mulVec_intCoords {a b : Type} [Fintype b] (κ : K →+* K') (A : Matrix a b K) (x : b → ℤ) : A.map κ *ᵥ augmentedCoords K' x = κ ∘ (A *ᵥ augmentedCoords K x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum, augmentedCoords]
theorem map_intertwine_intCoords {a b : Type} [Fintype a] [Fintype b] (κ : K →+* K') {g' : Matrix a a K} {g : Matrix b b K} {A B : Matrix a b ℤ} {x}
    (e : (g' * height_mul2 K A) *ᵥ augmentedCoords K x = (height_mul2 K B * g) *ᵥ augmentedCoords K x) : g'.map κ *ᵥ height_mul2 K' A *ᵥ augmentedCoords K' x = height_mul2 K' B *ᵥ g.map κ *ᵥ augmentedCoords K' x := by
  rw [mulVec_mulVec, mulVec_mulVec, ← map_intCast_matrix2 κ A, ← map_intCast_matrix2 κ B, ← Matrix.map_mul, ← Matrix.map_mul, map_mulVec_intCoords, map_mulVec_intCoords, e]
theorem homogeneous_trans [CharZero K] {A : SquareMatrix n K} (h : ∀ a, A * ad L K (augmentedCoords K a) = ad L K (A *ᵥ augmentedCoords K a) * A) : harm L A :=
  linearMap_ext_intCoords (LinearMap.mulLeft K A ∘ₗ adLinear L K) (LinearMap.mulRight K A ∘ₗ adLinear L K ∘ₗ A.mulVecLin) h
theorem mem_lieCenter_of_commute [CharZero K] {A : SquareMatrix n K} (h : ∀ a, A * height_mul2 K (ad L ℤ a) = height_mul2 K (ad L ℤ a) * A) : A ∈ lieCenter L K :=
  linearMap_ext_intCoords (LinearMap.mulLeft K A ∘ₗ adLinear L K) (LinearMap.mulRight K A ∘ₗ adLinear L K) fun a => by
    have := h a
    rwa [← ad_intCast4] at this
theorem centralizer_le_of_int [CharZero K] {P : Submodule K (SquareMatrix n K)} (h : ∀ z : SquareMatrix n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → height_mul2 K z ∈ P) :
    ∀ z ∈ lieCenter L K, z ∈ P := fun z m => by
  classical
  have k : ∀ φ : K →ₗ[ℚ] ℚ, (z.map fun t => (φ t : K)) ∈ P := fun φ => by
    obtain ⟨d, d0, w, e⟩ := den fun p : Fin n × Fin n => φ (z p.1 p.2)
    have s : ∀ (x : K) (m : ℤ), φ (m * x) = m * φ x := fun x m => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := h (of fun i j => w (i, j)) fun a => Matrix.ext fun i j => by
      have := congrArg (fun t => (d : ℚ) * φ t) (congrFun₂ (m (augmentedCoords K a)) i j)
      simp only [ad_intCast4, Matrix.mul_apply, map_sum, height_mul2, Matrix.map_apply, mul_comm (z i _), s, Finset.mul_sum] at this
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mul_apply, of_apply, Int.cast_sum, Int.cast_mul, e]
      convert this using 2 <;> ring
    rw [show height_mul2 K (of fun i j => w (i, j)) = (d : K) • z.map fun t => (φ t : K) from Matrix.ext fun i j => by
      simpa [height_mul2] using congrArg (Rat.cast : ℚ → K) (e (i, j))] at this
    exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 this
  have b := Module.Basis.ofVectorSpace ℚ K
  have e : z = ∑ k ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support,
      b k • z.map fun t => (b.coord k t : K) := Matrix.ext fun i j =>
    (b.linearCombination_repr (z i j)).symm.trans ((Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support) (Finset.mem_univ (i, j))) _ fun _ _ => by simp).trans
        (by simp [Matrix.sum_apply, Rat.smul_def, mul_comm]))
  rw [e]
  exact sum_mem fun i _ => P.smul_mem _ (k _)
theorem commute_centralizer_of_int [CharZero K] {A : SquareMatrix n K} (h : ∀ z : SquareMatrix n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → height_mul2 K z * A = A * height_mul2 K z) :
    ∀ z ∈ lieCenter L K, z * A = A * z := centralizer_le_of_int (P := (LinearMap.mulRight K A).eqLocus (LinearMap.mulLeft K A)) h
theorem mem_centralizer_iff9 {S : Set (SquareMatrix n K)} : g ∈ genericFiberMap S ↔ ∀ z ∈ S, z * g.1 = g.1 * z :=
  ⟨fun h => h.1, fun h => ⟨h, fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem mem_stabilizer_iff3 {x : Vec2 n K} : g ∈ vecStabilizer x ↔ g.1 *ᵥ x = x :=
  ⟨fun h => h.1, fun h => ⟨h, show g⁻¹.1 *ᵥ x = x by conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem mem_G_iff : g ∈ G L K ↔ harm L g.1 ∧ ∀ z ∈ lieCenter L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, h.1.inv2 g.mul_inv⟩, mem_centralizer_iff9.2 h.2⟩⟩
theorem map_mem_G2 [CharZero K] [CharZero K'] (κ : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map κ g ∈ G L K' := by
  refine mem_G_iff.2 ⟨homogeneous_trans (A := g.1.map κ) fun a => ?_, commute_centralizer_of_int (A := g.1.map κ) fun z m => ?_⟩
  · rw [map_mulVec_intCoords, ad_map_ringHom, ad_intCast4, ← map_intCast_matrix2 κ, ← Matrix.map_mul, ← Matrix.map_mul, ← ad_intCast4, (mem_G_iff.1 h).1]
  · rw [← map_intCast_matrix2 κ, ← Matrix.map_mul, ← Matrix.map_mul, (mem_G_iff.1 h).2 _ (mem_lieCenter_of_commute fun a => by rw [← intMatrix_cast_mul, ← intMatrix_cast_mul, m])]
theorem bounded_sub_one2 {v : Val K} {A : SquareMatrix n K} (h : RationalPeriodMap v 1 A) : RationalPeriodMap v 1 (A - 1) := by
  rw [sub_eq_add_neg]
  exact h.add fun i j => (v.ν.map_neg _).trans_le (entryBound_one i j)
end

section
variable {l : ℕ} [Fact l.Prime] {x y : ℚ_[l]} {u w : ℕ → ℤ} {a b c : Type}
theorem auxNode {N : ℕ} {z : ℤ} (h : (N : ℤ) ∣ z) : ‖(z : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ k))
theorem joint_consequence_of_inputs {ε : ℝ} (h : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ‖(N : ℚ_[l])‖ < ε := by
  obtain ⟨k, e⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := l))
  exact ⟨l ^ k, pow_pos (Fact.out : l.Prime).pos k, by rwa [Nat.cast_pow, norm_pow]⟩
theorem norm_add_le_of_le4 {r : ℝ} {z : ℚ_[l]} (h : ‖x‖ ≤ r) (h' : ‖y‖ ≤ r) (e : z = x + y) : ‖z‖ ≤ r :=
  e ▸ (IsUltrametricDist.norm_add_le_max x y).trans (max_le h h')
def IsPadicLimit (x : ℚ_[l]) (u : ℕ → ℤ) : Prop := ∀ N : ℕ, 0 < N → ‖x - u N‖ ≤ ‖(N : ℚ_[l])‖
theorem IsPadicLimit.of_dvd_sub (h : IsPadicLimit x u) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : IsPadicLimit x w := fun N p =>
  norm_add_le_of_le4 (h N p) (auxNode (e N p)) (by push_cast; ring)
theorem IsPadicLimit.eq (h : IsPadicLimit x u) (h' : IsPadicLimit y w) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : x = y := by
  by_contra d
  obtain ⟨N, p, q⟩ := joint_consequence_of_inputs (l := l) (norm_pos_iff.2 (sub_ne_zero.2 d))
  exact q.not_ge (norm_add_le_of_le4 (h.of_dvd_sub e N p) ((norm_neg _).trans_le (h' N p)) (by ring))
theorem IsPadicLimit.one2 (h : IsPadicLimit x u) : ‖x‖ ≤ 1 :=
  norm_add_le_of_le4 ((h 1 one_pos).trans (by simp)) (IsUltrametricDist.norm_intCast_le_one _ (u 1)) (by ring)
theorem intCast_const (z : ℤ) : IsPadicLimit (z : ℚ_[l]) fun _ => z := fun N _ => by simp
theorem IsPadicLimit.mul (h : IsPadicLimit x u) (h' : IsPadicLimit y w) : IsPadicLimit (x * y) fun N => u N * w N := fun N p =>
  norm_add_le_of_le4 (x := x * (y - (w N : ℚ_[l]))) (y := (x - (u N : ℚ_[l])) * (w N : ℚ_[l]))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) h.one2).trans (h' N p)))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h N p)))
    (by push_cast; ring)
theorem IsPadicLimit.sum2 [Fintype a] {x : a → ℚ_[l]} {u : a → ℕ → ℤ} (h : ∀ i, IsPadicLimit (x i) (u i)) : IsPadicLimit (∑ i, x i) fun N => ∑ i, u i N := fun N p => by
  rw [Int.cast_sum, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => h i N p
theorem exists_padic_limit_of_compat (h : ∀ N : ℕ, 0 < N → ∀ N' : ℕ, N' ∣ N → (N' : ℤ) ∣ u N' - u N) : ∃ x : ℚ_[l], IsPadicLimit x u := by
  have k : ∀ N : ℕ, 0 < N → ∀ k ≥ N, ‖(u k.factorial : ℚ_[l]) - u N‖ ≤ ‖(N : ℚ_[l])‖ := fun N p k q => by
    rw [norm_sub_rev, ← Int.cast_sub]
    exact auxNode (h _ k.factorial_pos N (Nat.dvd_factorial p q))
  obtain ⟨x, t⟩ := cauchySeq_tendsto_of_complete (u := fun k : ℕ => (u k.factorial : ℚ_[l])) (Metric.cauchySeq_iff.2 fun ε e => by
    obtain ⟨N, p, q⟩ := joint_consequence_of_inputs (l := l) e
    refine ⟨N, fun i hi j hj => lt_of_le_of_lt ?_ q⟩
    rw [dist_eq_norm]
    exact norm_add_le_of_le4 (k N p i hi) ((norm_neg _).trans_le (k N p j hj)) (by ring))
  exact ⟨x, fun N p => le_of_tendsto (t.sub_const _).norm (eventually_atTop.2 ⟨N, k N p⟩)⟩
def EntrywiseLimit (x : a → ℚ_[l]) (u : ℕ → a → ℤ) : Prop := ∀ i, IsPadicLimit (x i) fun N => u N i
def matchesActivity (A : Matrix a b ℚ_[l]) (u : ℕ → Matrix a b ℤ) : Prop := ∀ i j, IsPadicLimit (A i j) fun N => u N i j
theorem matchesActivity_const (A : Matrix a b ℤ) : matchesActivity (height_mul2 ℚ_[l] A) fun _ => A := fun _ _ => intCast_const _
variable {A A' : Matrix a b ℚ_[l]} {s s' : ℕ → Matrix a b ℤ}
theorem matchesActivity.eq (h : matchesActivity A s) (h' : matchesActivity A' s') (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (s N - s' N) i j) : A = A' :=
  Matrix.ext fun i j => (h i j).eq (h' i j) fun N p => e N p i j
theorem matchesActivity.mul [Fintype b] {B : Matrix b c ℚ_[l]} {t} (h : matchesActivity A s) (h' : matchesActivity B t) : matchesActivity (A * B) fun N => s N * t N :=
  fun i j => IsPadicLimit.sum2 fun k => (h i k).mul (h' k j)
theorem matchesActivity.mul_vec_eq_of_cm_fixed_torsion [Fintype b] (h : matchesActivity A s) (z : b → ℤ) : EntrywiseLimit (A *ᵥ augmentedCoords _ z) fun N => s N *ᵥ z :=
  fun i => IsPadicLimit.sum2 fun k => (h i k).mul (intCast_const (z k))
theorem EntrywiseLimit.ad {n : ℕ} (L : LieLattice2 n) {x : Vec2 n ℚ_[l]} {u} (h : EntrywiseLimit x u) : matchesActivity (ad L _ x) fun N => ad L ℤ (u N) := fun i j => by
  simp only [PureShimura2.ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_id]
  exact IsPadicLimit.sum2 fun k => (h k).mul (intCast_const _)
end

variable {D D' : Datum2} {Γ : Type} [Group Γ] {ρ : Γ → ℕ → SquareMatrix D.n ℤ} {ρ' : Γ → ℕ → SquareMatrix D'.n ℤ} {l : ℕ} [Fact l.Prime]
  {ϱ : Γ →* padicGL D.n l} {rhoPrime : Γ →* padicGL D'.n l}
theorem ex (l : ℕ) [Fact l.Prime] (h : DegreeCompatible D ρ) : ∃ ϱ : Γ →* padicGL D.n l, IsCompatibleLadic ρ ϱ := by
  have : ∀ g i j, ∃ x : ℚ_[l], IsPadicLimit x fun N => ρ g N i j := fun g i j => exists_padic_limit_of_compat fun N p N' q => ((h g).2 N p).2.1 N' q i j
  choose m₀ hm₀ using this
  obtain ⟨m, hm⟩ : ∃ m : Γ → SquareMatrix D.n ℚ_[l], ∀ g, matchesActivity (m g) (ρ g) := ⟨m₀, hm₀⟩
  have o : height_mul2 ℚ_[l] (1 : SquareMatrix D.n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  let f : Γ →* SquareMatrix D.n ℚ_[l] := ⟨⟨m, ((hm 1).eq (matchesActivity_const 1) fun N p => ((h 1).2 N p).1).trans o⟩,
    fun g g' => (hm _).eq ((hm g).mul (hm g')) fun N p => ((h g).2 N p).2.2.1 g'⟩
  have k : ∀ g, RationalPeriodMap (padicVal l) 1 (m g) ∧ RationalPeriodMap (padicVal l) |‖(3 : ℚ_[l])‖| (m g - 1) := fun g => ⟨fun i j => (hm g i j).one2, fun i j => by
    rw [abs_norm, ← o]
    exact (norm_add_le_of_le4 (hm g i j 3 three_pos) (auxNode ((h g).1 i j)) (by
      simp only [height_mul2, Matrix.sub_apply, Matrix.map_apply, Int.cast_sub]; ring)).trans_eq (by simp)⟩
  refine ⟨f.toHomUnits, fun g => ⟨⟨mem_G_iff.2 ⟨homogeneous_trans (A := m g) fun a => ?_, commute_centralizer_of_int (A := m g) fun z q => ?_⟩, k g, k g⁻¹⟩,
    fun N p i j => hm g i j N p⟩⟩
  · rw [ad_intCast4]
    exact ((hm g).mul (matchesActivity_const _)).eq ((((hm g).mul_vec_eq_of_cm_fixed_torsion a).ad D.L).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.1 a
  · exact (((hm g).mul (matchesActivity_const z)).eq ((matchesActivity_const z).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.2 z fun a _ =>
      ⟨trivial, fun b _ => by rw [mulVec_mulVec, q, mulVec_mulVec]⟩).symm
variable (h : IsCompatibleLadic ρ ϱ) (v : Place2 l) (g : Γ) {U : RationalSubspace D.n}
include h
theorem matchesActivity_rho : matchesActivity (ϱ g).1 (ρ g) := fun i j N p => (h g).2 N p i j
theorem int : RationalPeriodMap v.toVal 1 (padicGLToComplex v (ϱ g)).1 := fun i j => (v.nm _).trans_le (matchesActivity_rho h g i j).one2
theorem tensor2 : padicGLToComplex v (ϱ g) ∈ congruenceSubgroup3 D.L v.toVal 1 := by
  have k : ∀ g, RationalPeriodMap v.toVal 1 (padicGLToComplex v (ϱ g)).1 ∧ RationalPeriodMap v.toVal |1| ((padicGLToComplex v (ϱ g)).1 - 1) := fun g =>
    ⟨int h v g, by rw [abs_one]; exact bounded_sub_one2 (int h v g)⟩
  have := k g⁻¹
  rw [map_inv, map_inv] at this
  exact ⟨map_mem_G2 v.κ (h g).1.1, k g, this⟩
theorem perm_apply_eq_of_fixes_torsion (f : IsTrivialModOnSubspace U (ρ g)) : ∀ a ∈ degreeBlock U, (padicGLToComplex v (ϱ g)).1 *ᵥ a = a :=
  span_cast_le_of_int (K := ℂ) (P := (padicGLToComplex v (ϱ g)).1.mulVecLin.eqLocus LinearMap.id) fun a m => (map_mulVec_intCoords v.κ (ϱ g).1 a).trans (funext fun i =>
    (congrArg v.κ (((matchesActivity_rho h g).mul_vec_eq_of_cm_fixed_torsion a i).eq (intCast_const (a i)) fun N p => f N p a m i)).trans (map_intCast _ _))
theorem isActiveSlot (f : IsModularlyIntertwined (ρ g) U U) : ∀ a ∈ degreeBlock U, (padicGLToComplex v (ϱ g)).1 *ᵥ a ∈ degreeBlock U :=
  span_cast_le_of_int (K := ℂ) (P := (degreeBlock U).comap (padicGLToComplex v (ϱ g)).1.mulVecLin) fun a m => by
    have k : (ϱ g).1 *ᵥ augmentedCoords _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (Vec2 D.n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := joint_consequence_of_inputs (l := l) e
      obtain ⟨b, b1, hApproxBound⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨matrixCentralizer b, b1, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact norm_add_le_of_le4 ((matchesActivity_rho h g).mul_vec_eq_of_cm_fixed_torsion a i N p) (auxNode (hApproxBound i)) (by simp [matrixCentralizer])
    show (ϱ g).1.map v.κ *ᵥ augmentedCoords ℂ a ∈ degreeBlock U
    rw [map_mulVec_intCoords]
    exact mem_rationalSpan_iff_forall_functional.2 fun φ => mem_span_iff_functionals.1 k (φ.comp v.κ.toRatAlgHom.toLinearMap)
theorem hIgnore (h' : IsCompatibleLadic ρ' rhoPrime) {β} (f : LinearGroup.congruentIntertwinerOn (ρ g) (ρ' g) U β β) :
    ∀ a ∈ degreeBlock U, (padicGLToComplex v (rhoPrime g)).1 *ᵥ hMem8 β *ᵥ a = hMem8 β *ᵥ (padicGLToComplex v (ϱ g)).1 *ᵥ a := by
  obtain ⟨d, A, B, d0, a1, b1, f⟩ := f
  have k : ∀ A : Matrix _ _ ℤ, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β → height_mul2 ℂ A = (d : ℂ) • hMem8 β := fun A e =>
    Matrix.ext fun i j => by simpa [height_mul2, hMem8] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  refine span_cast_le_of_int (K := ℂ) (P := ((padicGLToComplex v (rhoPrime g)).1.mulVecLin ∘ₗ (hMem8 β).mulVecLin).eqLocus
    ((hMem8 β).mulVecLin ∘ₗ (padicGLToComplex v (ϱ g)).1.mulVecLin)) fun a m => ?_
  have e : ((rhoPrime g).1 * height_mul2 _ A) *ᵥ augmentedCoords _ a = (height_mul2 _ B * (ϱ g).1) *ᵥ augmentedCoords ℚ_[l] a := funext fun i =>
    (((matchesActivity_rho h' g).mul (matchesActivity_const A)).mul_vec_eq_of_cm_fixed_torsion a i).eq (((matchesActivity_const B).mul (matchesActivity_rho h g)).mul_vec_eq_of_cm_fixed_torsion a i) fun N p => by
      have := f N p a m i
      rwa [sub_mulVec] at this
  have e' := map_intertwine_intCoords v.κ e
  rw [k A a1, k B b1, smul_mulVec, smul_mulVec, mulVec_smul] at e'
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℂ) ≠ 0) e'
omit h
theorem ultralimitFiltration : TaggedLimitProperty := fun _ _ _ _ l _ v r => (ex l r).imp fun _ h => ⟨h, fun g => ⟨tensor2 h v g, fun _ =>
  ⟨fun f a m => mem_stabilizer_iff3.2 (perm_apply_eq_of_fixes_torsion h v g f a m), isActiveSlot h v g, fun _ _ _ _ h' f => hIgnore h v g h' f⟩⟩⟩
end PureShimura2.PadicLevelBounds.HasTaggedMatrixLimit
