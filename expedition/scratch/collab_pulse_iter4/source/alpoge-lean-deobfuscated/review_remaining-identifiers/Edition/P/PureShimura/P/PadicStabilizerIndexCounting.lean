/- Reading edition
Defines bounded ℓ-adic automorphism groups and approximate stabilizers of a subspace,
proves closure properties, and combines covering estimates to bound counts by relative
indices of congruence stabilizers.
-/

import P.PureShimura.E.EmbeddingUniquenessAndFieldDescent
import P.PureShimura.A.ArithmeticGroupCellStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix PureShimura2.L PureShimura2.GeometricPointStabilizers PureShimura2.E PureShimura2.E.Estimates31 PureShimura2.Top.U Module PureShimura2.LinearGroup IsUltrametricDist
open PureShimura2.E.TorsionApproximation hiding ad_map_ringHom mapMatrix_mulVec
open scoped PureShimura2.E.TorsionApproximation
open W (AdmissibleExtension reindexRat isIrreducibleDatum)
open Transfer4 (Lower2)
variable {l : ℕ} [Fact l.Prime] {n m : ℕ} {L : LieLattice2 n} {𝔥 : centralizerSet n ℚ_[l]} {g g' ε : SquareMatrix n ℚ_[l]} {r : ℝ}
abbrev QuadraticFieldExtensionBound (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
theorem binaryEncode (h : ‖g‖ ≤ r) (a : Vec2 n ℚ_[l]) : ‖g *ᵥ a‖ ≤ r * ‖a‖ :=
  have hrZeroCond := (norm_nonneg g).trans h
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => show ‖∑ k, g i k * a k‖ ≤ _ from
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
    (norm_mul _ _).trans_le (mul_le_mul ((matrix_norm_le_iff hrZeroCond).1 h i k) (norm_le_pi_norm a k) (norm_nonneg _) hrZeroCond)
theorem rho2 : (l : ℝ) ^ (-m : ℤ) = ‖(l : ℚ_[l])‖ ^ m := by rw [Padic.norm_p, _root_.zpow_neg, zpow_natCast, inv_pow]
theorem norm_prime_pow_le_one : ‖(l : ℚ_[l])‖ ^ m ≤ 1 := pow_le_one₀ hrZeroCond.le trace_duality_and_real_span.le
theorem degree_blockSum_ge {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b c : E} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r :=
  sub_add_sub_cancel a b c ▸ (norm_add_le_max _ _).trans (max_le h h')
theorem approxPreserves_of_preserves (h : ∀ a ∈ 𝔥, g *ᵥ a ∈ 𝔥) : ApproxPreserves 𝔥 m g := fun a u _ => ⟨_, h a u, by rw [sub_self, norm_zero]; positivity⟩
theorem approxPreserves_of_close (h : ApproxPreserves 𝔥 m g) (d : ‖g' - g‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : ApproxPreserves 𝔥 m g' := fun a u v => (h a u v).imp fun _ q => ⟨q.1, degree_blockSum_ge (by
  rw [← sub_mulVec, rho2]; exact (binaryEncode d a).trans (mul_le_of_le_one_right (by positivity) v)) q.2⟩
theorem mul14 (b : ‖g‖ ≤ 1) (b' : ‖g'‖ ≤ 1) (h : ApproxPreserves 𝔥 m g) (h' : ApproxPreserves 𝔥 m g') : ApproxPreserves 𝔥 m (g * g') := fun a u v => by
  obtain ⟨c, c1, c2⟩ := h' a u v
  have hNormLeOne : ‖c - 0‖ ≤ 1 := degree_blockSum_ge (b := g' *ᵥ a) ((norm_sub_rev _ _).trans_le (c2.trans (rho2.trans_le norm_prime_pow_le_one)))
    (by rw [sub_zero]; exact (binaryEncode b' a).trans (by rwa [one_mul]))
  obtain ⟨d, d1, d2⟩ := h c c1 (by rwa [sub_zero] at hNormLeOne)
  refine ⟨d, d1, degree_blockSum_ge ?_ d2⟩
  rw [← mulVec_mulVec, ← mulVec_sub]
  exact (binaryEncode b _).trans (by rwa [one_mul])
theorem norm_mul_le_one3 (a : ‖g‖ ≤ 1) (b : ‖g'‖ ≤ 1) : ‖g * g'‖ ≤ 1 := (norm_mul_le_of_norm_le_one a _).trans b
variable (L l) in
def rangeSubfield2 : Subgroup (QuadraticFieldExtensionBound n l) where
  carrier := {g | harm L g.1 ∧ ‖g.1‖ ≤ 1 ∧ ‖g⁻¹.1‖ ≤ 1}
  mul_mem' a b := ⟨a.1.mul b.1, norm_mul_le_one3 a.2.1 b.2.1, norm_mul_le_one3 b.2.2 a.2.2⟩
  one_mem' := ⟨(autSubmonoid L).one_mem.2, quintic_arith_bound, quintic_arith_bound⟩
  inv_mem' {g} a := ⟨a.1.inv2 g.mul_inv, a.2.2, a.2.1⟩
theorem approxPreserves_inv {u : QuadraticFieldExtensionBound n l} (k : u ∈ rangeSubfield2 l L) (h : ApproxPreserves 𝔥 m u.1) : ApproxPreserves 𝔥 m u⁻¹.1 := by
  obtain ⟨j, hjMem, d⟩ := scale2 (G := (rangeSubfield2 l L).toSubmonoid.map (Units.coeHom _)) (fun _ ⟨v, w, e⟩ => e ▸ ⟨w.2.1, _, ⟨_, (rangeSubfield2 l L).inv_mem w, rfl⟩,
    v.mul_inv, v.inv_mul⟩) ⟨u, k, rfl⟩ (pow_pos (hrZeroCond (l := l)) m)
  have p : ∀ i, ApproxPreserves 𝔥 m (u ^ i).1 := fun i => by
    induction i with
    | zero => exact approxPreserves_of_preserves fun a v => by rwa [pow_zero, Units.val_one, one_mulVec]
    | succ i ih => exact pow_succ u i ▸ mul14 (pow_mem k i).2.1 k.2.1 ih h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hjMem
  refine approxPreserves_of_close (p i) ?_
  rw [norm_sub_rev, show (u ^ i).1 - u⁻¹.1 = (u.1 ^ (0 + i + 1) - 1) * u⁻¹.1 by
    rw [sub_mul, one_mul, pow_succ, mul_assoc, u.mul_inv, mul_one, zero_add, Units.val_pow_eq_pow_val]]
  exact (hProd5 k.2.2 _).trans d.le
variable (L 𝔥 m) in
def SubmoduleModel : Subgroup (QuadraticFieldExtensionBound n l) where
  carrier := {g | g ∈ rangeSubfield2 l L ∧ ApproxPreserves 𝔥 m g.1}
  mul_mem' a b := ⟨mul_mem a.1 b.1, mul14 a.1.2.1 b.1.2.1 a.2 b.2⟩
  one_mem' := ⟨one_mem _, approxPreserves_of_preserves fun a v => by rwa [Units.val_one, one_mulVec]⟩
  inv_mem' a := ⟨inv_mem a.1, approxPreserves_inv a.1 a.2⟩
theorem inv_mul_mem_of_close {a b : QuadraticFieldExtensionBound n l} (p : a ∈ rangeSubfield2 l L) (q : b ∈ rangeSubfield2 l L) (d : ‖b.1 - a.1‖ ≤ ‖(l : ℚ_[l])‖ ^ m) : a⁻¹ * b ∈ SubmoduleModel m L 𝔥 :=
  ⟨mul_mem (inv_mem p) q, approxPreserves_of_close (SubmoduleModel m L 𝔥).one_mem.2 (by
    rw [← inv_mul_cancel a, Units.val_mul, Units.val_mul, ← mul_sub]; exact (norm_mul_le_of_norm_le_one p.2.2 _).trans d)⟩
theorem mem_boundedAut_iff {u : QuadraticFieldExtensionBound n l} : u ∈ rangeSubfield2 l L ↔ hHeightAux4 L u.1 := by
  rw [hHeightAux4, ← coe_units_inv, LAdicBoundedSubgroup.coeffValLe_iff_norm_le one_pos.le, LAdicBoundedSubgroup.coeffValLe_iff_norm_le one_pos.le]
  exact and_congr_left' ⟨fun h => ⟨u.isUnit, h⟩, And.right⟩
theorem exists_unit_of_integralAut (h : hHeightAux4 L g) : ∃ u ∈ rangeSubfield2 l L, u.1 = g := ⟨h.1.1.unit, mem_boundedAut_iff.2 h, rfl⟩
variable (L l) in
def tracedHeight : Subgroup (QuadraticFieldExtensionBound n l) where
  carrier := {g | harm L g.1 ∧ g.1 ∈ linearCombo L ℚ_[l]}
  mul_mem' a b := ⟨a.1.mul b.1, mul_mem a.2 b.2⟩
  one_mem' := ⟨(autSubmonoid L).one_mem.2, one_mem _⟩
  inv_mem' {g} a := ⟨a.1.inv2 g.mul_inv, inv_mem_centralizer a.2 g.mul_inv⟩
def AlgebraicIdempotentExists (c : ε ∈ adCentralizer L ℚ_[l]) (i : ε * ε = ε) : tracedHeight l L →* QuadraticFieldExtensionBound n l :=
  MonoidHom.toHomUnits ⟨⟨fun g => cornerExtend ε g.1.1, cornerExtend_one⟩, fun a _ => cornerExtend_mul i (mem_filtration_iff2.1 a.2.2 ε c)⟩
section
variable {c : ε ∈ adCentralizer L ℚ_[l]} {i : ε * ε = ε} {u : tracedHeight l L}
theorem proj_mem_boundedAut (b : ‖ε‖ ≤ 1) (p : ‖ε * u.1.1‖ ≤ 1) (q : ‖ε * u.1⁻¹.1‖ ≤ 1) : AlgebraicIdempotentExists c i u ∈ rangeSubfield2 l L :=
  have e : ‖1 - ε‖ ≤ 1 := degree_blockSum_ge (b := 0) (by rw [sub_zero]; exact quintic_arith_bound) (by rwa [zero_sub, norm_neg])
  ⟨cornerExtend_isAut c i u.2.1, (norm_add_le_max _ _).trans (max_le p e), (norm_add_le_max _ _).trans (max_le q e)⟩
theorem approxPreserves_proj_iff (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) : ApproxPreserves 𝔥 m (AlgebraicIdempotentExists c i u).1 ↔ ApproxPreserves 𝔥 m u.1.1 := forall₂_congr fun a v => by
  rw [show (AlgebraicIdempotentExists c i u).1 *ᵥ a = u.1.1 *ᵥ a by
    rw [← h a v, mulVec_mulVec, mulVec_mulVec, mem_filtration_iff2.1 u.2.2 ε c]
    exact congrArg (· *ᵥ a) (cornerExtend_mul_idem i (mem_filtration_iff2.1 u.2.2 ε c))]
end
omit [Fact l.Prime] in
theorem mul39 {N N' : ℕ} {α β : SquareMatrix n ℚ} (a : Lower2 N α) (b : Lower2 N' β) : Lower2 (N * N') (α * β) := by
  obtain ⟨a1, a2, A, A', a3, hCostLe⟩ := a
  obtain ⟨hScalePos, hDetNeZero, B, B', hFactorEq, hCostLe2⟩ := b
  refine ⟨Nat.mul_pos a1 hScalePos, det_mul α β ▸ mul_ne_zero a2 hDetNeZero, A * B, B' * A', (map_mul (domainActionMatrix ℚ) _ _).trans ?_, (map_mul (domainActionMatrix ℚ) _ _).trans ?_⟩
  · rw [show domainActionMatrix ℚ A = _ from a3, show domainActionMatrix ℚ B = _ from hFactorEq, smul_mul_smul_comm, Nat.cast_mul]
  · rw [show domainActionMatrix ℚ B' = _ from hCostLe2, show domainActionMatrix ℚ A' = _ from hCostLe, smul_mul_smul_comm, Nat.cast_mul, mul_comm, Matrix.mul_inv_rev]
omit [Fact l.Prime] in
theorem lower_one_intCast (γ : IntGL n) : Lower2 1 (PadicLevelBounds.std_properties γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (PadicLevelBounds.std_properties γ).isUnit).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
omit [Fact l.Prime] in
theorem exists_finset_representatives {A B : Type} [Inhabited A] {S : Set A} {s : Finset B} {R : A → B → Prop} (h : ∀ a ∈ S, ∃ t ∈ s, R a t) :
    ∃ s' : Finset A, s'.card ≤ s.card ∧ ∀ a ∈ S, ∃ a' ∈ s', a' ∈ S ∧ ∃ t, R a t ∧ R a' t := by
  classical
  choose! f q using fun t (u : ∃ a, a ∈ S ∧ R a t) => u
  exact ⟨s.image f, Finset.card_image_le, fun a u => let ⟨t, v, w⟩ := h a u
    ⟨f t, Finset.mem_image_of_mem f v, (q t ⟨a, u, w⟩).1, t, w, (q t ⟨a, u, w⟩).2⟩⟩

variable {D : Datum2} {𝔥 : centralizerSet D.n ℚ_[l]} {γ : IntGL D.n} {ε T : SquareMatrix D.n ℚ_[l]}
abbrev toPadicGL (l : ℕ) [Fact l.Prime] : IntGL n →* QuadraticFieldExtensionBound n l := (PadicLevelBounds.shiftedCoordEval l).comp PadicLevelBounds.std_properties
theorem toPadicGL_val (γ : IntGL n) : (toPadicGL l γ).1 = intMatrixCastLinearMap l γ.1 := ratCast_intMap_eq_padicCast _
variable (m 𝔥) in
def levelSubgroup2 : Subgroup (IntGL D.n) := D.level2 3 ⊓ (SubmoduleModel m D.L 𝔥).comap (toPadicGL l)
theorem congruence_mem_boundedAut {M : ℕ} (h : γ ∈ D.level2 M) : toPadicGL l γ ∈ rangeSubfield2 l D.L :=
  ⟨toPadicGL_val (l := l) γ ▸ cast_matrix_intertwines_ad (((canonical_heights_holds3 D M).1 γ).1 h).1, toPadicGL_val (l := l) γ ▸ nz _, by rw [← map_inv, toPadicGL_val]; exact nz _⟩
theorem mem_stabilizer_of_congruence (h : γ ∈ D.level2 3) (c : sameValueAt (l ^ m) γ.1 1) : γ ∈ levelSubgroup2 m 𝔥 := ⟨h, congruence_mem_boundedAut h, approxPreserves_of_close (SubmoduleModel m D.L 𝔥).one_mem.2 (by
  rw [toPadicGL_val, Units.val_one, ← castLinearMap_one]; exact (matrix_norm_le_iff (by positivity)).2 (congr_pow_iff_norm_sub_le.1 c))⟩
theorem stabilizer_has_level {j : ℕ} (h : m ≤ j) : GradingRep D (levelSubgroup2 m 𝔥) (15 * l ^ j) := ⟨Nat.mul_pos (by decide) (integerLogHeight j), Dvd.dvd.mul_right (by decide) _,
  fun γ u => mem_stabilizer_of_congruence (TorsionApproximation.roundedWeight_le_scaled (Dvd.dvd.mul_right (by decide) _) u) (sameValueAt_of_dvd ((pow_dvd_pow l h).mul_left 15) (((canonical_heights_holds3 D _).1 γ).1 u).2),
  inf_le_left⟩
variable (l) in
theorem stepIndex (rowSchedule : scaleFactor5.RationalProjection2.spanCondition) (hNormHeight2 : SourceSlot D) : ∃ r > 0, ∀ (𝔥 : centralizerSet D.n ℚ_[l]) (m : ℕ) (s : Finset (SquareMatrix D.n ℚ_[l])),
    (∀ g ∈ s, hHeightAux4 D.L g ∧ FormAlgebra r g 1 ∧ ∀ g' ∈ s, ApproxPreserves 𝔥 m (g⁻¹ * g') → g = g') → s.card ≤ (levelSubgroup2 m 𝔥).relIndex (D.level2 3) := by
  obtain ⟨r, hrMem, H⟩ := LevelThreeApproximation.exists_finite_valuation_conditions D l (D.level2 3) le_rfl (ad_mem_span_congruence_sub_one rowSchedule hNormHeight2 three_pos dvd_rfl)
  refine ⟨r, hrMem, fun 𝔥 m s h => ?_⟩
  have p := pow_pos (hrZeroCond (l := l)) m
  choose f f1 f2 using fun g : s => H g (h g g.2).1.1 (h g g.2).2.1 _ p
  choose u u1 hLeMul3 using fun g : s => exists_unit_of_integralAut (h g g.2).1
  haveI : NeZero (l ^ m) := ⟨(integerLogHeight m).ne'⟩
  haveI : ((levelSubgroup2 m 𝔥).subgroupOf (D.level2 3)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod (l ^ m)))).comp (D.level2 3).subtype).ker) fun γ q =>
      mem_stabilizer_of_congruence γ.2 (congr_iff_reduce_eq2.2 ((congrArg Units.val q).trans (Matrix.map_one _ (map_zero _) (map_one _)).symm))
  have q : ∀ g, (u g)⁻¹ * toPadicGL l (f g) ∈ SubmoduleModel m D.L 𝔥 := fun g => inv_mul_mem_of_close (u1 g) (congruence_mem_boundedAut (f1 g)) (hLeMul3 g ▸ ((norm_lt_iff_entries p).2 (f2 g)).le)
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun g => (QuotientGroup.mk ⟨f g, f1 g⟩ : D.level2 3 ⧸ (levelSubgroup2 m 𝔥).subgroupOf _)) fun g g' e =>
    Subtype.ext ((h g g.2).2.2 g' g'.2 ?_)
  have := mul_mem (mul_mem (q g) (show toPadicGL l ((f g)⁻¹ * f g') ∈ _ from (QuotientGroup.eq.1 e).2)) (inv_mem (q g'))
  rw [map_mul, map_inv, show (u g)⁻¹ * toPadicGL l (f g) * ((toPadicGL l (f g))⁻¹ * toPadicGL l (f g')) * ((u g')⁻¹ * toPadicGL l (f g'))⁻¹ = (u g)⁻¹ * u g' by
    group] at this
  rw [← hLeMul3, ← hLeMul3, ← coe_units_inv]
  exact this.2
omit [Fact l.Prime] in
theorem mem_degreeBlock2 {g : PadicLevelBounds.FiniteGrowthAlgebra D.n} (a : D.Hom D g.1) (b : g.1 ∈ linearCombo D.L ℚ) : g ∈ PadicLevelBounds.Q D :=
  ⟨⟨⟨a.1, harm.inv2 a.1 g.mul_inv⟩, fun X c => (mem_rat_centralizer_iff.1 b X c).symm, fun X c => (mem_rat_centralizer_iff.1 (inv_mem_centralizer b g.mul_inv) X c).symm⟩,
    Subgroup.subset_closure a⟩
omit [Fact l.Prime] in
theorem intCast_mem_doubleCentralizer (ul : CongruenceElementsCommuteWithEndos) (h : γ ∈ D.level2 3) : Transfer4.queryKey γ.1 ∈ linearCombo D.L ℚ :=
  mem_rat_centralizer_iff.2 (ul D 2 3 Nat.prime_two le_rfl (by decide) _ (intCast_mem_residues_of_congruence two_pos h))
theorem toPadic_mem_centralGroup {g : PadicLevelBounds.FiniteGrowthAlgebra D.n} (h : g ∈ PadicLevelBounds.Q D) : PadicLevelBounds.shiftedCoordEval l g ∈ tracedHeight l D.L :=
  have a : harm D.L g.1 := h.1.1.1
  have b : g.1 ∈ linearCombo D.L ℚ := mem_rat_centralizer_iff.2 fun X c => (h.1.2.1 X c).symm
  show harm D.L (hqMem3 ℚ_[l] g.1) ∧ hqMem3 ℚ_[l] g.1 ∈ linearCombo D.L ℚ_[l] from ⟨isAut_map_ringHom (Rat.castHom ℚ_[l]) a, ratCast_mem_centralizer b⟩
omit [Fact l.Prime] in
theorem absoluteConsts_mono {Γ Ξ bigSet d} (h : absoluteConstsBounded D Γ bigSet d) (e : Ξ ⊆ bigSet) : absoluteConstsBounded D Γ Ξ d :=
  let ⟨k, U, x, d, p, q, H⟩ := h
  ⟨k, U, x, d, p, q, fun y u => H y (e u)⟩
variable (T 𝔥 m) in
def productOperator (c : ε ∈ adCentralizer D.L ℚ_[l]) (i : ε * ε = ε) (N : ℕ) : Set (PadicLevelBounds.FiniteGrowthAlgebra D.n) := {δ | δ ∈ PadicLevelBounds.Q D ∧ δ ≠ 1 ∧ Lower2 N δ.1 ∧
  ∃ κ : tracedHeight l D.L, (PadicLevelBounds.shiftedCoordEval l δ * κ.1).1 = κ.1.1 * T ∧ AlgebraicIdempotentExists c i κ ∈ SubmoduleModel m D.L 𝔥}
set_option maxHeartbeats 800000 in
theorem count_bound_by_cover (exists_fourth_roots : PadicLevelBounds.fixedPointOrbitBound) (ul : CongruenceElementsCommuteWithEndos) {w r Δ : ℕ} {z : _ → Fin r → ℂ} (em : W.CoordinateRankEmbedding D 3 w z Δ) (N : ℕ) (c : ε ∈ adCentralizer D.L ℚ_[l])
    (i : ε * ε = ε) (b : ‖ε‖ ≤ 1) (h : ∀ a ∈ 𝔥, ε *ᵥ a = a) (t : T * ε = ε * T) : ∃ C, ∀ (m : ℕ) (s : Finset (SquareMatrix D.n ℚ_[l])) Ξ,
    (∀ g, hHeightAux4 D.L g → g * T = T * g → ∃ g' ∈ s, hHeightAux4 D.L g' ∧ ApproxPreserves 𝔥 m (g'⁻¹ * g)) →
    (∀ y ∈ Ξ, y ∈ D.X ∧ ∃ δ ∈ productOperator m 𝔥 T c i N, reindexRat δ.1 y = y) → absoluteConstsBounded D (levelSubgroup2 m 𝔥) Ξ (s.card * C) := by
  obtain ⟨c₀, exists_fourth_roots⟩ := exists_fourth_roots D.n
  refine ⟨(Δ + N + 2) ^ c₀, fun m s Ξ hs hXiBound => ?_⟩
  have lq : ∀ g ∈ (D.level2 3).map PadicLevelBounds.std_properties, g ∈ PadicLevelBounds.Q D ∧ Lower2 1 g.1 ∧ PadicLevelBounds.shiftedCoordEval l g ∈ rangeSubfield2 l D.L := by
    rintro _ ⟨γ, u, rfl⟩
    exact ⟨mem_degreeBlock2 (intCast_mem_residues_of_congruence two_pos u).1 (intCast_mem_doubleCentralizer ul u), lower_one_intCast γ, congruence_mem_boundedAut u⟩
  have hPreservesGroup : ∀ u : tracedHeight l D.L, u.1 ∈ rangeSubfield2 l D.L → AlgebraicIdempotentExists c i u ∈ rangeSubfield2 l D.L := fun u k => proj_mem_boundedAut b (norm_mul_le_one3 b k.2.1) (norm_mul_le_one3 b k.2.2)
  refine absoluteConsts_mono (exists_fourth_roots D w r z Δ N _ s.card (levelSubgroup2 m 𝔥)
    (fun δ => {g | δ.2 = δ.1 ∧ g ∈ (D.level2 3).map PadicLevelBounds.std_properties ∧ g⁻¹ * δ.1 * g ∈ productOperator m 𝔥 T c i N}) le_rfl em (stabilizer_has_level le_rfl) fun δ => ⟨?_, ?_⟩)
    fun y u => ?_
  rotate_right
  · obtain ⟨v, δ, a, e⟩ := hXiBound y u
    exact ⟨(δ, δ), 1, ⟨rfl, one_mem _, by simpa using a⟩, y, v, e, e, ((congrArg (· *ᵥ y) realMatrix_one).trans (one_mulVec y)).symm⟩
  · rintro g ⟨e, u, a⟩
    have e' : δ.1 = g * (g⁻¹ * δ.1 * g) * g⁻¹ := by group
    have o : δ.1 ∈ PadicLevelBounds.Q D ∧ Lower2 N δ.1.1 := e' ▸ ⟨mul_mem (mul_mem (lq g u).1 a.1) (inv_mem (lq g u).1), by
      simpa only [one_mul, mul_one, Units.val_mul] using mul39 (mul39 (lq g u).2.1 a.2.2.1) (lq _ (inv_mem u)).2.1⟩
    refine ⟨(lq g u).1, fun z => a.2.1 (by simp [z]), by simpa [e] using o, fun γ v => ⟨by rw [e], mul_mem v u, ?_⟩⟩
    rwa [show (γ * g)⁻¹ * (γ * δ.1 * γ⁻¹) * (γ * g) = g⁻¹ * δ.1 * g by group]
  · have e : ∀ g, g ∈ (D.level2 3).map PadicLevelBounds.std_properties → g⁻¹ * δ.1 * g ∈ productOperator m 𝔥 T c i N → ∃ κ g' : tracedHeight l D.L, g'.1 = PadicLevelBounds.shiftedCoordEval l g ∧
        AlgebraicIdempotentExists c i κ ∈ SubmoduleModel m D.L 𝔥 ∧ (PadicLevelBounds.shiftedCoordEval l δ.1).1 * (g' * κ).1.1 = (g' * κ).1.1 * T := fun g u ⟨_, _, _, κ, a, a'⟩ =>
      ⟨κ, ⟨_, toPadic_mem_centralGroup (lq g u).1⟩, rfl, a', show _ * (PadicLevelBounds.shiftedCoordEval l g * κ.1).1 = (PadicLevelBounds.shiftedCoordEval l g * κ.1).1 * T by
        rw [Units.val_mul _ κ.1, mul_assoc, ← a, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, map_mul, map_mul, map_inv]
        exact congrArg _ (by group)⟩
    by_cases z : ∃ g, g ∈ (D.level2 3).map PadicLevelBounds.std_properties ∧ g⁻¹ * δ.1 * g ∈ productOperator m 𝔥 T c i N
    swap
    · exact ⟨∅, Nat.zero_le _, fun g u => (z ⟨g, u.2⟩).elim⟩
    obtain ⟨g₀, u₀, a₀⟩ := z
    obtain ⟨uNext, g₁, e₀, p₀, q₀⟩ := e g₀ u₀ a₀
    have k₀ : AlgebraicIdempotentExists c i (g₁ * uNext) ∈ rangeSubfield2 l D.L := map_mul (AlgebraicIdempotentExists c i) _ _ ▸ mul_mem (hPreservesGroup _ (e₀ ▸ (lq _ u₀).2.2)) p₀.1
    generalize g₁ * uNext = v at q₀ k₀
    obtain ⟨s', s1, s2⟩ := exists_finset_representatives (s := s) (S := {g | g ∈ (D.level2 3).map PadicLevelBounds.std_properties ∧ g⁻¹ * δ.1 * g ∈ productOperator m 𝔥 T c i N}) (R := fun g t =>
      ∃ (g' : tracedHeight l D.L) (u : QuadraticFieldExtensionBound D.n l), g'.1 = PadicLevelBounds.shiftedCoordEval l g ∧ u.1 = t ∧ u⁻¹ * ((AlgebraicIdempotentExists c i v)⁻¹ * AlgebraicIdempotentExists c i g') ∈ SubmoduleModel m D.L 𝔥) fun g u => by
        obtain ⟨κ, g', e1, p, q⟩ := e g u.1 u.2
        have k : AlgebraicIdempotentExists c i (v⁻¹ * (g' * κ)) ∈ rangeSubfield2 l D.L := by
          rw [map_mul, map_mul, map_inv]
          exact mul_mem (inv_mem k₀) (mul_mem (hPreservesGroup _ (e1 ▸ (lq _ u.1).2.2)) p.1)
        have cm : Commute (v.1⁻¹.1 * (g' * κ).1.1) T := by
          rw [commute_iff_eq, mul_assoc, ← q, ← mul_assoc, ← mul_assoc, (Units.inv_mul_eq_iff_eq_mul _).2 (((Units.eq_mul_inv_iff_mul_eq _).2
            q₀).trans (mul_assoc _ _ _))]
        obtain ⟨t', t1, t2, hTSpec⟩ := hs _ (mem_boundedAut_iff.1 k) (((Commute.symm t).mul_left cm).add_left ((Commute.one_left T).sub_left (Commute.symm t)))
        obtain ⟨u', u1, rfl⟩ := exists_unit_of_integralAut t2
        have := mul_mem (show u'⁻¹ * _ ∈ SubmoduleModel m D.L 𝔥 from ⟨mul_mem (inv_mem u1) k, by rwa [← coe_units_inv] at hTSpec⟩) (inv_mem p)
        rw [map_mul, map_mul, map_inv, mul_assoc, mul_assoc, mul_inv_cancel_right] at this
        exact ⟨_, t1, g', u', e1, rfl, this⟩
    refine ⟨s', s1, fun g u => ?_⟩
    obtain ⟨a, a1, a2, _, ⟨g', u', e1, rfl, p⟩, g'', u'', e2, hEqTwo, p'⟩ := s2 g u.2
    obtain ⟨γ, w, hGammaEq⟩ := mul_mem (inv_mem a2.1) u.2.1
    have := mul_mem (inv_mem p') p
    rw [Units.ext hEqTwo, show (u'⁻¹ * ((AlgebraicIdempotentExists c i v)⁻¹ * AlgebraicIdempotentExists c i g''))⁻¹ * (u'⁻¹ * ((AlgebraicIdempotentExists c i v)⁻¹ * AlgebraicIdempotentExists c i g')) = (AlgebraicIdempotentExists c i g'')⁻¹ * AlgebraicIdempotentExists c i g' by
      group, ← map_inv, ← map_mul] at this
    refine ⟨a, a1, γ, ⟨w, congruence_mem_boundedAut w, ?_⟩, hGammaEq⟩
    rw [MonoidHom.comp_apply, hGammaEq, map_mul, map_inv, ← e1, ← e2]
    have r := (approxPreserves_proj_iff h).1 this.2
    rwa [Subgroup.coe_mul, Subgroup.coe_inv] at r
end PureShimura2.E7
