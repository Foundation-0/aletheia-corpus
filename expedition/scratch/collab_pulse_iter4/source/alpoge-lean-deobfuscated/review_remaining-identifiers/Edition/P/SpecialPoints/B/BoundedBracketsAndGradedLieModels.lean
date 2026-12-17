/- Reading edition
Controls iterated Lie brackets by signed sums of generators and constructs an isomorphic
graded Lie model with unchanged weights and bounded structure constants.
-/

import P.PureShimura.C.CartanWeightsAndSurjections
import P.PureShimura.C.ComplexifiedCartanSpanStructure
import P.SpecialPoints.W.WeightInductionAndMatchedBases

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FiniteGrowthAlgebra
open Matrix PureShimura2 PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.LT.A PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Transfer4 (WeightedLieData)

inductive hasBoundedSpanningSet {V : Type} [AddCommGroup V] (M : Set V) : ℕ → V → Prop
  | zero (k) : hasBoundedSpanningSet M k 0
  | add {k x y} : x ∈ M ∨ -x ∈ M → hasBoundedSpanningSet M k y → hasBoundedSpanningSet M (k + 1) (x + y)
section
variable {V V' : Type} [AddCommGroup V] [AddCommGroup V'] {M : Set V} {M' : Set V'} {k k' : ℕ} {x y : V}
theorem hasBoundedSpanningSet.le (a : hasBoundedSpanningSet M k x) : ∀ {k'}, k ≤ k' → hasBoundedSpanningSet M k' x := by
  induction a with
  | zero => exact fun _ => .zero _
  | add u _ ih => exact fun {k'} e => Nat.sub_add_cancel (le_of_add_le_right e) ▸ .add u (ih (by omega))
theorem hasBoundedSpanningSet.one2 (u : x ∈ M) : hasBoundedSpanningSet M 1 x := add_zero x ▸ .add (.inl u) (.zero 0)
theorem hasBoundedSpanningSet.add2 (a : hasBoundedSpanningSet M k x) (b : hasBoundedSpanningSet M k' y) : hasBoundedSpanningSet M (k' + k) (x + y) := by
  induction a with
  | zero => exact (zero_add y).symm ▸ b.le le_self_add
  | add u _ ih => exact (add_assoc _ _ y).symm ▸ .add u ih
theorem hasBoundedSpanningSet.neg2 (a : hasBoundedSpanningSet M k x) : hasBoundedSpanningSet M k (-x) := by
  induction a with
  | zero => exact (neg_zero : -(0 : V) = 0).symm ▸ .zero _
  | add u _ ih => rw [neg_add]; exact .add (by simpa using u.symm) ih
theorem hasBoundedSpanningSet.map (T : V →+ V') (t : ∀ x ∈ M, hasBoundedSpanningSet M' k' (T x)) (a : hasBoundedSpanningSet M k x) : hasBoundedSpanningSet M' (k * k') (T x) := by
  induction a with
  | zero => exact (map_zero T).symm ▸ .zero _
  | add u _ ih => rw [map_add, add_one_mul]; exact (u.elim (t _) fun v => by simpa using (t _ v).neg2).add2 ih
theorem hasBoundedSpanningSet.zsmul3 (u : x ∈ M) (z : ℤ) : hasBoundedSpanningSet M z.natAbs (z • x) := by
  have : ∀ n : ℕ, hasBoundedSpanningSet M n (n • x) := fun n => n.rec ((zero_smul ℕ x).symm ▸ .zero _) fun n ih => succ_nsmul' x n ▸ .add (.inl u) ih
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  exacts [by simpa using this n, by simpa using (this n).neg2]
theorem hasBoundedSpanningSet.int {c : ℂ} (a : hasBoundedSpanningSet {1} k c) : ∃ z : ℤ, z.natAbs ≤ k ∧ c = z := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | add u _ ih =>
    obtain ⟨z, p, rfl⟩ := ih
    exact u.elim (fun u => ⟨1 + z, by omega, by simp [show _ = (1 : ℂ) from u]⟩) fun u =>
      ⟨-1 + z, by omega, by simp [neg_eq_iff_eq_neg.1 (show _ = (1 : ℂ) from u)]⟩
end
variable {N l R j : ℕ} {H : WeightedLieData N l} {e f : Fin l → Vec2 N ℂ} {ε : ℤˣ} {x y : Vec2 N ℂ} {M : Set (Vec2 N ℂ)}
variable (H e) in
inductive polynomialGrowthLiftSubring : ℕ → Vec2 N ℂ → Prop
  | one (k) : polynomialGrowthLiftSubring 0 (e k)
  | monoElt (k) {j x} : polynomialGrowthLiftSubring j x → polynomialGrowthLiftSubring (j + 1) (B H.L (e k) x)
variable (H) in
def smallCartanSet : Set (Vec2 N ℂ) := {h | ∃ ν, (∀ k, (ν k).natAbs ≤ 2) ∧ FiniteCoords H ν h}
variable (H e) in
def generatingSet : Set (Vec2 N ℂ) := smallCartanSet H ∪ {x | ∃ j, polynomialGrowthLiftSubring H e j x}
variable (H ε e f) in
structure BoundedRepresentation : Prop where
  σ : Std H
  he : ∀ k ν h, FiniteCoords H ν h → B H.L h (e k) = (ε * ν k : ℤ) • e k
  hEq6 : ∀ i j, B H.L (f j) (e i) ∈ smallCartanSet H
  gen : ∀ a, 0 < ε * H.wt a ⬝ᵥ 1 → ∃ k, ∃ c : ℂ, c ≠ 0 ∧ (e k = c • basisVec3 a ∨ ∃ j, H.wt j ≠ 0 ∧ ε * H.wt a ⬝ᵥ 1 = ε * H.wt j ⬝ᵥ 1 + 1 ∧
    B H.L (e k) (basisVec3 j) = c • basisVec3 a)
theorem iterated_bracket_signed_sum_bound {C} (t : ∀ k, ∀ y ∈ M, hasBoundedSpanningSet M C (B H.L (e k) y)) (m : polynomialGrowthLiftSubring H e j x) : ∀ y ∈ M, hasBoundedSpanningSet M ((2 * C) ^ (j + 1)) (B H.L x y) := by
  induction m with
  | one k => exact fun y u => (t k y u).le (by rw [pow_one]; omega)
  | monoElt k _ ih =>
    intro y u
    rw [← sub_eq_iff_eq_add.2 (map_log_jacobian_det _ _ _), sub_eq_add_neg]
    exact (((ih y u).map (B H.L _).toAddMonoidHom (t k)).add2 ((t k y u).map (B H.L _).toAddMonoidHom ih).neg2).le (le_of_eq (by ring))
namespace BoundedRepresentation
variable (g : BoundedRepresentation H e f ε)
include g
theorem wt (m : polynomialGrowthLiftSubring H e j x) {ν h} (c : FiniteCoords H ν h) : ∃ z : ℤ, B H.L h x = (ε * z : ℤ) • x ∧ (ν = 1 → z = j + 1) ∧
    ((∀ k, (ν k).natAbs ≤ 2) → z.natAbs ≤ 2 * (j + 1)) := by
  induction m with
  | one k => exact ⟨_, g.he k ν h c, fun u => by simp [u], fun u => u k⟩
  | monoElt k _ ih =>
    obtain ⟨z, a, b, d⟩ := ih
    exact ⟨ν k + z, by rw [map_log_jacobian_det, g.he k ν h c, a, map_zsmul, map_zsmul, LinearMap.smul_apply, mul_add, add_smul],
      fun u => by rw [b u, u]; push_cast; exact add_comm _ _, fun u => by have := u k; have := d u; omega⟩
theorem ht (m : polynomialGrowthLiftSubring H e j x) {a} (z : x a ≠ 0) : H.wt a ⬝ᵥ 1 = ε * (j + 1) := by
  obtain ⟨h, c⟩ := exists_coweight_vector g.σ 1
  obtain ⟨z', p, q, -⟩ := g.wt m c
  have := congrFun p a
  rw [bracket_cartan_apply c.1, c.2, q rfl, Pi.smul_apply, zsmul_eq_mul] at this
  exact Int.cast_injective (mul_right_cancel₀ z this)
theorem eq_zero_or_lt (m : polynomialGrowthLiftSubring H e j x) : x = 0 ∨ j + 1 < N := or_iff_not_imp_left.2 fun z => by
  obtain ⟨a, u⟩ := Function.ne_iff.1 z
  have := (height_bound3 g.σ a).1
  rw [g.ht m u, Int.natAbs_mul, Int.units_natAbs] at this
  omega
theorem up (k) : ∀ y ∈ generatingSet H e, hasBoundedSpanningSet (generatingSet H e) 2 (B H.L (e k) y) := by
  rintro y (⟨ν, a, c⟩ | ⟨j, m⟩)
  · rw [bracket_antisymm, g.he k ν y c]
    exact (hasBoundedSpanningSet.zsmul3 (.inr ⟨_, .one k⟩) _).neg2.le (by simpa [Int.natAbs_mul] using a k)
  · exact (hasBoundedSpanningSet.one2 (.inr ⟨_, .monoElt k m⟩)).le one_le_two
theorem bracket_mem_span_bounded (m : polynomialGrowthLiftSubring H e j x) (u : y ∈ smallCartanSet H) : hasBoundedSpanningSet (generatingSet H e) (2 * (j + 1)) (B H.L y x) := by
  obtain ⟨ν, a, c⟩ := u
  obtain ⟨z, p, -, q⟩ := g.wt m c
  exact p ▸ (hasBoundedSpanningSet.zsmul3 (.inr ⟨_, m⟩) _).le (by simpa [Int.natAbs_mul] using q a)
theorem down2 (k) (m : polynomialGrowthLiftSubring H e j x) : hasBoundedSpanningSet (generatingSet H e) (4 ^ j) (B H.L (f k) x) := by
  induction m with
  | one i => exact .one2 (.inl (g.hEq6 i k))
  | @monoElt i j _ m ih =>
    have := Nat.lt_pow_self (n := j) (by omega : 1 < 4)
    exact map_log_jacobian_det (f k) _ _ ▸ ((g.bracket_mem_span_bounded m (g.hEq6 i k)).add2 (ih.map (B H.L _).toAddMonoidHom (g.up i))).le (by omega)
theorem exists_scaled_root_vector (n : ℕ) : ∀ a, ε * H.wt a ⬝ᵥ 1 = n + 1 → ∃ c : ℂ, c ≠ 0 ∧ polynomialGrowthLiftSubring H e n (c • basisVec3 a) := by
  induction n with
  | zero =>
    intro a u
    obtain ⟨k, c, p, q | ⟨j, q, r, -⟩⟩ := g.gen a (by omega)
    exacts [⟨c, p, q ▸ .one k⟩, (mul_ne_zero ε.ne_zero (SecondAuxIndex.ones_coweight_regular (Λ := ⊤) g.σ j q trivial) (by omega)).elim]
  | succ n ih =>
    intro a u
    obtain ⟨k, c, p, q | ⟨j, -, r, q⟩⟩ := g.gen a (by omega)
    · rw [g.ht (.one k) (a := a) (by simpa [q] using p), ← mul_assoc, ← Units.val_mul, Int.units_mul_self] at u
      simp at u; omega
    · obtain ⟨d, s, t⟩ := ih j (by omega)
      exact ⟨d * c, mul_ne_zero s p, by simpa only [map_smul, q, smul_smul] using t.monoElt k⟩
theorem bracket_bounded {ε'} (g' : BoundedRepresentation H f e ε') (hM : M = generatingSet H e ∪ generatingSet H f) (m : polynomialGrowthLiftSubring H e j x) : ∀ y ∈ M, hasBoundedSpanningSet M ((2 * 4 ^ N) ^ N) (B H.L x y) := by
  have s : ∀ {M' k x}, M' ⊆ M → hasBoundedSpanningSet M' k x → hasBoundedSpanningSet M k x := fun a b => (b.map (.id _) fun x u => .one2 (a u)).le (Nat.mul_one _).le
  rcases g.eq_zero_or_lt m with rfl | p
  · exact fun y _ => by simpa using hasBoundedSpanningSet.zero _
  have q := Nat.lt_pow_self (n := N) (by omega : 1 < 4)
  refine fun y u => (iterated_bracket_signed_sum_bound (C := 4 ^ N) (fun k y u => ?_) m y u).le (Nat.pow_le_pow_right (by omega) p.le)
  rcases hM ▸ u with u | u | ⟨i, u⟩
  · exact (s (hM ▸ Set.subset_union_left) (g.up k y u)).le (by omega)
  · exact (s (hM ▸ Set.subset_union_left) (g.up k y (.inl u))).le (by omega)
  · rcases g'.eq_zero_or_lt u with rfl | r
    exacts [by simpa using hasBoundedSpanningSet.zero _, (s (hM ▸ Set.subset_union_right) (g'.down2 k u)).le (Nat.pow_le_pow_right (by omega) (by omega))]
end BoundedRepresentation
theorem basis_bracket_eq_structure_constant {i j} (a) : B H.L (basisVec3 i) (basisVec3 j) a = H.L.c i a j := by simp [bracket_apply, coeff_operator_eigen_eq]
theorem exists_generator_or_raising_bracket {i i' m ν a} (c : LocalPowers H i i' m ν) (p : 0 < H.wt a ⬝ᵥ ν) {d : ℂ} (d0 : d ≠ 0) (u : ε * H.wt i ⬝ᵥ 1 = 1) : ∃ c : ℂ, c ≠ 0 ∧
    (d • basisVec3 i = c • basisVec3 a ∨ ∃ j, H.wt j ≠ 0 ∧ ε * H.wt a ⬝ᵥ 1 = ε * H.wt j ⬝ᵥ 1 + 1 ∧ B H.L (d • basisVec3 i) (basisVec3 j) = c • basisVec3 a) := by
  obtain ⟨j, q⟩ := SecondAuxIndex.dropUnit c p
  have w := H.inducedMap _ _ _ q
  by_cases z : H.wt j = 0
  · exact ⟨d, d0, .inl (by rw [H.one i a (by rw [w, z, add_zero]) c.coroot2])⟩
  refine ⟨d * H.L.c i a j, mul_ne_zero d0 (Int.cast_ne_zero.2 q), .inr ⟨j, z, by rw [w, add_dotProduct, mul_add, u, add_comm], funext fun t => ?_⟩⟩
  rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, basis_bracket_eq_structure_constant]
  by_cases v : t = a
  · simp [v]
  · simp [v, not_not.1 fun r : H.L.c i t j ≠ 0 => v (H.one a t (w.trans (H.inducedMap _ _ _ r).symm) (SecondAuxIndex.wt_ne_zero_of_dotProduct_ne_zero p.ne')).symm]
theorem exists_dual_representation (σ : Std H) {b : Fin l → Fin N} (hb : ∀ k, H.wt (b k) = Pi.single k 1) : ∃ f, BoundedRepresentation H (basisVec3 ∘ b) f 1 ∧ BoundedRepresentation H f (basisVec3 ∘ b) (-1) := by
  choose o m V c using fun k => σ.exists_sl2_data (i := b k) (by simp [hb])
  have m0 : ∀ k, ((m k : ℂ) / 2)⁻¹ ≠ 0 := fun k => inv_ne_zero (div_ne_zero (Int.cast_ne_zero.2 (c k).ne) two_ne_zero)
  have hNegMem : ∀ y ∈ smallCartanSet H, -y ∈ smallCartanSet H := fun y ⟨ν, a, u⟩ =>
    ⟨-ν, by simpa using a, neg_mem u.1, fun i => by rw [map_neg, u.2, dotProduct_neg, Int.cast_neg]⟩
  have hEq6 : ∀ i j, B H.L (basisVec3 (b j)) (((m i : ℂ) / 2)⁻¹ • basisVec3 (o i)) ∈ smallCartanSet H := fun i j => by
    rw [map_smul]
    by_cases u : j = i
    · obtain ⟨h, v⟩ := exists_coweight_vector σ (V i)
      rw [u, root_bracket_eq_coroot σ (c i) v, inv_smul_smul₀ (mt inv_eq_zero.2 (m0 i))]
      exact ⟨_, fun k => by have := (c i).rowSchedule (b k); rw [hb, single_one_dotProduct] at this; omega, v⟩
    rw [show B H.L (basisVec3 (b j)) (basisVec3 (o i)) = 0 from funext fun a => (basis_bracket_eq_structure_constant a).trans (Int.cast_eq_zero.2 (by_contra fun r => by
      have w := H.inducedMap _ _ _ r
      rw [(c i).neg2, hb, hb] at w
      rcases σ.base.2 a with t | t
      exacts [by simpa [w, u, Ne.symm u] using t i, by simpa [w, u, Ne.symm u] using t j])), smul_zero]
    exact ⟨0, by simp, zero_mem _, by simp⟩
  have hExistsPosDot : ∀ a, 0 < H.wt a ⬝ᵥ 1 → ∃ k, 0 < H.wt a ⬝ᵥ V k := fun a p => by
    by_contra! q
    obtain ⟨_, _, ν, d⟩ := σ.exists_sl2_data (SecondAuxIndex.wt_ne_zero_of_dotProduct_ne_zero p.ne')
    have z := (σ.base.2 a).resolve_right fun t => p.not_ge (Finset.sum_nonpos fun k _ => by simpa using t k)
    refine (d.two ▸ two_pos : 0 < H.wt a ⬝ᵥ ν).not_ge (Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (z k) ?_)
    have f1 := d.weight_sum2 (V k)
    have f2 := (c k).weight_sum2 ν
    rw [hb, single_one_dotProduct, Finset.sum_congr rfl fun a _ => mul_comm _ _, f1] at f2
    exact nonpos_of_mul_nonpos_right (f2 ▸ mul_nonpos_of_nonneg_of_nonpos d.scaled_adjoint_product_nonneg.le (q k)) (c k).scaled_adjoint_product_nonneg
  refine ⟨fun k => ((m k : ℂ) / 2)⁻¹ • basisVec3 (o k), ⟨σ, fun k ν h u => by simp [bracket_cartan_basis u.1, u.2, hb, Int.cast_smul_eq_zsmul],
    fun i j => bracket_antisymm _ _ ▸ hNegMem _ (hEq6 j i), fun a p => (hExistsPosDot a (by simpa using p)).imp fun k q => by
      simpa only [one_smul, Function.comp_apply] using exists_generator_or_raising_bracket (ε := 1) (c k) q one_ne_zero (by simp [hb])⟩, ⟨σ, fun k ν h u => by
        rw [map_smul, bracket_cartan_basis u.1, u.2, (c k).neg2, hb, smul_comm, Int.cast_smul_eq_zsmul]; simp, hEq6, fun a p => ?_⟩⟩
  obtain ⟨a', u⟩ := SecondAuxIndex.of_equiv2 σ a
  exact (hExistsPosDot a' (by simpa [SecondAuxIndex.dotProduct_neg_of_add_eq_zero u] using p)).imp fun k q => exists_generator_or_raising_bracket (c k).symm (by rwa [dotProduct_neg, ← SecondAuxIndex.dotProduct_neg_of_add_eq_zero u]) (m0 k) (by
    simp [(c k).neg2, hb])
theorem exists_integral_weight_basis (σ : Std H) : ∃ (x : Fin N → Vec2 N ℂ) (ψ : Fin N → Vec2 N ℂ →ₗ[ℂ] ℂ) (v : Fin N → ℤ) (u : Fin N → Fin N → Fin N → ℤ),
    (∀ a, x a ∈ supportedOn2 H ℂ {H.wt a} ∧ v a ≠ 0 ∧ AbsLePow ((2 * 4 ^ N) ^ N) 3 (v a) ∧ ∀ j, ψ a (x j) = if a = j then v a else 0) ∧
      ∀ i a j, AbsLePow ((2 * 4 ^ N) ^ N) 3 (u i a j) ∧ ψ a (B H.L (x i) (x j)) = u i a j := by
  choose b hb using σ.base.1
  obtain ⟨f, g, g'⟩ := exists_dual_representation σ hb
  obtain ⟨M, hM⟩ : ∃ M, M = generatingSet H (basisVec3 ∘ b) ∪ generatingSet H f := ⟨_, rfl⟩
  have K0 : 0 < (2 * 4 ^ N) ^ N := by positivity
  have hMemOrPairBound : ∀ x ∈ M, x ∈ smallCartanSet H ∨ ∀ y ∈ M, hasBoundedSpanningSet M ((2 * 4 ^ N) ^ N) (B H.L x y) := fun x u => by
    rcases hM ▸ u with (u | ⟨i, u⟩) | u | ⟨i, u⟩
    exacts [.inl u, .inr (g.bracket_bounded g' hM u), .inl u, .inr (g'.bracket_bounded g (hM.trans (Set.union_comm _ _)) u)]
  generalize (2 * 4 ^ N) ^ N = K at *
  have op : ∀ y ∈ M, ∀ {k x}, hasBoundedSpanningSet M k x → hasBoundedSpanningSet M (k * K) (B H.L x y) := fun y v _ _ => hasBoundedSpanningSet.map ((B H.L).flip y).toAddMonoidHom fun x u =>
    (hMemOrPairBound x u).elim (fun ⟨_, _, p⟩ => (hMemOrPairBound y v).elim (fun ⟨_, _, q⟩ => (cartan_bracket_eq_zero σ p.1 q.1).symm ▸ .zero _ : _ → hasBoundedSpanningSet M K (B H.L x y))
      fun q => bracket_antisymm x y ▸ (q x u).neg2) (· y v)
  have it : ∀ κ {k y}, hasBoundedSpanningSet M k y → ∃ z : ℤ, z.natAbs ≤ k * K ∧ diagEntryForm H (b κ) y = z := fun κ k y a => by
    simpa [bracket_apply, coord_eq_ad_diag] using ((op (basisVec3 (b κ)) (hM ▸ .inl (.inr ⟨_, .one κ⟩)) a).map (Pi.evalAddMonoidHom _ (b κ)) (M' := {1}) (k' := 1)
      fun x u => by
        by_cases z : x (b κ) = 0
        · exact show hasBoundedSpanningSet _ _ (x (b κ)) by rw [z]; exact .zero _
        rcases hM ▸ u with (⟨_, _, u⟩ | ⟨i, u⟩) | ⟨_, _, u⟩ | ⟨i, u⟩
        · exact (z (u.1 _ (by simp [hb]))).elim
        · have := g.ht u z
          cases u with
          | one k => exact .one2 (by by_cases r : b κ = b k <;> simp_all)
          | monoElt => simp [hb] at this; omega
        · exact (z (u.1 _ (by simp [hb]))).elim
        · have := g'.ht u z
          simp [hb] at this; omega).int
  let q := Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans σ.rank)
  have : ∀ a, ∃ x ∈ M, (∀ z : H.wt a = 0, FiniteCoords H (Pi.single (q ⟨a, z⟩) 1) x) ∧ (H.wt a ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ x = c • basisVec3 a) := fun a => by
    by_cases z : H.wt a = 0
    · obtain ⟨h, c⟩ := exists_coweight_vector σ (Pi.single (q ⟨a, z⟩) 1)
      exact ⟨h, hM ▸ .inl (.inl ⟨_, fun k => by rw [Pi.single_apply]; split_ifs <;> simp, c⟩), fun _ => c, fun u => (u z).elim⟩
    rcases (SecondAuxIndex.ones_coweight_regular (Λ := ⊤) σ a z trivial).lt_or_gt with p | p
    · obtain ⟨c, s, t⟩ := g'.exists_scaled_root_vector ((H.wt a ⬝ᵥ 1).natAbs - 1) a (by simp only [Units.val_neg, Units.val_one]; omega)
      exact ⟨_, hM ▸ .inr (.inr ⟨_, t⟩), fun u => (z u).elim, fun _ => ⟨c, s, rfl⟩⟩
    · obtain ⟨c, s, t⟩ := g.exists_scaled_root_vector ((H.wt a ⬝ᵥ 1).natAbs - 1) a (by simp only [Units.val_one]; omega)
      exact ⟨_, hM ▸ .inl (.inr ⟨_, t⟩), fun u => (z u).elim, fun _ => ⟨c, s, rfl⟩⟩
  choose x xM x0 x1 using this
  have xs : ∀ a, x a ∈ supportedOn2 H ℂ {H.wt a} := fun a => (em (H.wt a = 0)).elim (fun z i r => (x0 a z).1 i (z ▸ r)) fun z =>
    let ⟨_, _, t⟩ := x1 a z; t ▸ Submodule.smul_mem _ _ (single_mem_supportedOn rfl)
  have a0 : ∀ i {w y}, y ∈ supportedOn2 H ℂ {w} → w ≠ 0 → diagEntryForm H i y = 0 := fun i w y u z => ad_mem_graded_of_support u i i (by simpa using z.symm)
  have : ∀ a, ∃ ψ : Vec2 N ℂ →ₗ[ℂ] ℂ, ψ (x a) ≠ 0 ∧ (∀ j, a ≠ j → ψ (x j) = 0) ∧ ∀ y, hasBoundedSpanningSet M K y → ∃ z : ℤ, AbsLePow K 3 z ∧ ψ y = z := fun a => by
    by_cases z : H.wt a = 0
    · refine ⟨diagEntryForm H (b (q ⟨a, z⟩)), by simp [(x0 a z).2, hb], fun j u => (em (H.wt j = 0)).elim (fun r => ?_) (a0 _ (xs j)), fun y u =>
        (it _ u).imp fun z r => ⟨r.1.trans ((sq K).ge.trans (Nat.pow_le_pow_right K0 (by omega))), r.2⟩⟩
      simp [(x0 j r).2, hb, u]
    obtain ⟨o, m, ν, c⟩ := σ.exists_sl2_data z
    obtain ⟨κ, r⟩ := Function.ne_iff.1 (show ν ≠ 0 from fun r => by simpa [r] using c.two)
    refine ⟨diagEntryForm H (b κ) ∘ₗ (B H.L).flip (x o), ?_, fun j u => a0 _ (mulVec_mem_supportedOn_of_graded (S'' := {H.wt j + H.wt o}) (ad_mem_graded_of_support (xs j)) (xs o) (by
      rintro _ rfl _ rfl; rfl)) fun t => u (H.one _ _ (add_right_cancel (c.of_equiv2.trans t.symm)) z), fun y u =>
        (it κ (op _ (xM o) u)).imp fun z r => ⟨r.1.trans (pow_three' K).ge, r.2⟩⟩
    obtain ⟨h, w⟩ := exists_coweight_vector σ ν
    obtain ⟨c1, s1, t1⟩ := x1 a z
    obtain ⟨c2, s2, t2⟩ := x1 o c.wt_ne_zero_right
    simpa [t1, t2, root_bracket_eq_coroot σ c w, w.2, hb, s1, s2, c.ne] using r
  choose ψ p1 p2 hStep16 using this
  choose v v1 v2 using fun a => hStep16 a _ ((hasBoundedSpanningSet.one2 (xM a)).le K0)
  choose u u1 using fun i a j => hStep16 a _ (one_mul K ▸ op _ (xM j) (.one2 (xM i)))
  refine ⟨x, ψ, v, u, fun a => ⟨xs a, fun z => p1 a (by simp [v2, z]), v1 a, fun j => ?_⟩, u1⟩
  split_ifs with r
  exacts [r ▸ v2 a, (p2 a j r).trans Int.cast_zero.symm]
theorem exists_conjugate_standard_model (σ : Std H) (s : N ≤ R) (h : 99 ≤ R) : ∃ H' : WeightedLieData N l, H'.wt = H.wt ∧ Std H' ∧ Sc (AuxiliaryBounds R 4) H'.L ∧ ∃ β : SquareMatrix N ℂ, IsUnit β ∧
    β ∈ TaggedSlotIndex H ℂ {0} ∧ ∀ x, β * ad H'.L ℂ x = ad H.L ℂ (β *ᵥ x) * β := by
  obtain ⟨x, ψ, v, u, p, q⟩ := exists_integral_weight_basis σ
  have hCastProdNeZero : ((∏ a, v a : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => (p a).2.1)
  obtain ⟨β, hβ⟩ : ∃ β : SquareMatrix N ℂ, ∀ a, βᵀ a = ((∏ a, v a : ℤ) : ℂ) • x a := ⟨(of fun a => _)ᵀ, fun _ => rfl⟩
  have ev : ∀ a y, ψ a (β *ᵥ y) = (∏ a, v a : ℤ) * v a * y a := fun a y => by
    rw [← vecMul_transpose, vecMul_eq_sum]
    simp only [map_sum, map_smul, row, hβ, (p a).2.2.2, smul_eq_mul]
    simp [mul_comm]
  have v0 : ∀ a, ((∏ a, v a : ℤ) * v a : ℂ) ≠ 0 := fun a => mul_ne_zero hCastProdNeZero (Int.cast_ne_zero.2 (p a).2.1)
  have un : IsUnit β := mulVec_injective_iff_isUnit.1 fun y z t => funext fun a => mul_left_cancel₀ (v0 a) (by rw [← ev, ← ev, t])
  have sh : β ∈ TaggedSlotIndex H ℂ {0} := fun i j t => (congrFun (hβ j) i).trans (mul_eq_zero_of_right _ ((p j).1 i fun r => t (sub_eq_zero.2 r)))
  obtain ⟨L, e, hm⟩ := LatticeModel.M.exists_lieData_of_conj (L := H.L) un (c := fun i => of fun a j => u i a j * ∏ t ∈ Finset.univ.erase a, v t) fun i =>
    Matrix.ext fun a j => by
      obtain ⟨y, t⟩ := mulVec_surjective_iff_isUnit.2 un (B H.L (βᵀ i) (βᵀ j))
      refine Eq.trans (congrFun (congrArg β.mulVec (funext fun k => mul_left_cancel₀ (v0 k) ?_)) a) (congrFun t a)
      rw [← ev k y, t, hβ, hβ, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, (q i k j).2]
      simp only [RingHom.mapMatrix_apply, map_apply, of_apply, eq_intCast, ← Finset.mul_prod_erase _ v (Finset.mem_univ k), smul_eq_mul, Int.cast_mul]
      ring
  obtain ⟨β', hBetaRightInv⟩ := un.exists_right_inv
  have E : ∀ i, (Int.castRingHom ℂ).mapMatrix (L.c i) = β' * (ad H.L ℂ (βᵀ i) * β) := fun i => by
    rw [← LatticeModel.M.ad_single4, show βᵀ i = β *ᵥ Pi.single i 1 from (mulVec_single_one β i).symm, ← hm, ← mul_assoc, mul_eq_one_comm.1 hBetaRightInv, one_mul]
  have xs : ∀ i, βᵀ i ∈ supportedOn2 H ℂ {H.wt i} := fun i => hβ i ▸ Submodule.smul_mem _ _ (p i).1
  have hBetaPrimeMem : β' ∈ TaggedSlotIndex H ℂ {0} := fun i j t => SecondAuxIndex.WittMultiIndex.inv2 (H := H) (w := .refl _) (fun i j r => sh i j (sub_ne_zero.2 r)) hBetaRightInv i j (sub_ne_zero.1 t)
  refine ⟨⟨L, H.wt, fun i j k t => by_contra fun r => t (Int.cast_eq_zero.1 ((congrFun₂ (E i) k j).trans (mul_mem_graded_of_add_mem (S'' := {H.wt i}) hBetaPrimeMem
    (mul_mem_graded_of_add_mem (S'' := {H.wt i}) (ad_mem_graded_of_support (xs i)) sh (by simp)) (by simp) k j fun o => r (sub_eq_iff_eq_add.1 o)))), H.one, fun i j t =>
      Submodule.mem_span_singleton.2 ⟨L.c i j j, funext fun a => ?_⟩⟩, rfl, ⟨fun z => ?_, fun i t => LatticeModel.M.intToComplex_matrix_injective ?_, σ.base, σ.rank⟩,
    ⟨s.trans (exponent_le_slotDegree h), fun i a j => ?_⟩, β, un, sh, hm⟩
  · have c : βᵀ i ∈ zeroWeightSpace H := fun a r => xs i a (t ▸ r)
    have := congrFun₂ (E i) a j
    rw [ad_eq_diagonal_of_cartan c, ← mul_diagonal_comm_iff.2 fun a b r => weight_coord_eq_of_eq_weight σ c (sub_eq_zero.1 (not_not.1 (mt (sh a b) r))).symm, ← mul_assoc, mul_eq_one_comm.1 hBetaRightInv, one_mul] at this
    by_cases r : a = j
    · simp [r, LatticeModel.M.ad_single4]
    · simp [r, LatticeModel.M.ad_single4, show L.c i a j = 0 from Int.cast_eq_zero.1 (this.trans (diagonal_apply_ne _ r))]
  · have := congrArg det (LatticeModel.M.killingMatrix_conj_eq un hm)
    rw [det_mul, det_mul, det_transpose, show killingMatrix2 L ℂ = (Rat.castHom ℂ).mapMatrix (killingMatrix2 L ℚ) from Matrix.ext fun _ _ => by simp [killingMatrix2],
      ← RingHom.map_det, show (killingMatrix2 L ℚ).det = 0 from z, map_zero] at this
    have d := ((isUnit_iff_isUnit_det _).1 un).ne_zero
    exact mul_ne_zero (mul_ne_zero d (killingMatrix_det_ne_zero σ)) d this.symm
  · have c : βᵀ i = β i i • basisVec3 i := funext fun a => (em (a = i)).elim (fun r => by simp [r]) fun r => by
      simpa [r] using xs i a fun o => r (H.one i a (Eq.symm o) t).symm
    have := (SemiconjBy.pow_right (hm (Pi.single i 1)) 3).eq
    rw [mulVec_single_one, show β.col i = _ from c, ad_smul, smul_pow, (exists_factorial_bound2 σ).1.ResidueVector i t, smul_zero, zero_mul, un.mul_right_eq_zero,
      LatticeModel.M.ad_single4] at this
    rw [map_pow, map_zero, ← this, LatticeModel.M.ad_single4]; rfl
  · have K : (2 * 4 ^ N) ^ N ≤ AuxiliaryBounds R 2 ^ 2 := by
      rw [AuxiliaryBounds, ← pow_mul]
      exact (Nat.pow_le_pow_left ((Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) N)).trans (pow_succ' R N).ge) N).trans
        ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by nlinarith)))
    have c : (Finset.univ.erase a).card ≤ R := (Finset.card_le_univ _).trans (by simpa using s)
    rw [Int.abs_eq_natAbs, Int.ofNat_le, show L.c i a j = _ from congrFun₂ (congrFun e i) a j]
    exact le_trans ((q i a j).1.mul (bounded_prod21 fun t => (p t).2.2.1)) ((Nat.pow_le_pow_left K _).trans ((pow_mul _ _ _).ge.trans
      (tower_pow_le (e := 2) h (by nlinarith))))

end PureShimuraBounds2.FiniteGrowthAlgebra
