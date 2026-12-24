/- Reading edition
Defines polynomial growth bounds whose exponents are controlled by an explicit tower
level, proves closure under sums, products, powers and composition, and uses them to give
explicit bounds for Lie subalgebra data.
-/

import P.MixedShimura.L.LieSubalgebraBoundAssembly
import P.MixedShimura.E.ExplicitBoundStatementsAndCardinalities
import P.Siegel.E.ExplicitInverseWeightedEstimate
import P.Siegel.E.ExplicitReducedHodgeMetricBounds
import P.Siegel.E.ExplicitTraceBoundIntegerMatrices
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.ParabolicLieAlgebraBounds
open Matrix Complex Siegel2 Filter Topology Kronecker
open GrowthBounds (E ScaleAtLeast65536 Le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def Place2 (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ e : ℕ, Le j R e ∧ ∀ N, f N ≤ (N + 2) ^ e
section
variable {i j R : ℕ} {f h : ℕ → ℕ}
theorem Place2.mono (x : Place2 i R f) (y : i ≤ j := by decide) : Place2 j R f := x.imp fun _ x => ⟨x.1.mono y, x.2⟩
theorem Place2.const (R c : ℕ) (x : Le 2 R c := by first | exact GrowthBounds.Le.pairSub (by assumption) | (apply GrowthBounds.Le.of_nat2; decide)) :
    Place2 2 R fun _ => c := ⟨c, x, fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩
theorem Place2.id2 (R : ℕ) : Place2 0 R fun N => N := ⟨1, Le.discriminant_estimates_le_bound, fun N => by simp⟩
theorem Place2.mul : Place2 i R f → Place2 j R h → Place2 (max i j + 1) R fun N => f N * h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b, (x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _)),
    fun N => pow_add (N + 2) a b ▸ Nat.mul_le_mul (ha N) (hb N)⟩
theorem Place2.add : Place2 i R f → Place2 j R h → Place2 (max i j + 1 + 1) R fun N => f N + h N := fun ⟨a, x, ha⟩ ⟨b, y, hb⟩ =>
  ⟨a + b + 1, ((x.mono (le_max_left _ _)).add (y.mono (le_max_right _ _))).add Le.discriminant_estimates_le_bound, fun N => by
    have h1 := (ha N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [pow_succ]
    nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]⟩
theorem Place2.pow' {k : ℕ} : Place2 i R f → Le j R k → Place2 (max i j + 1) R fun N => f N ^ k := fun ⟨a, x, ha⟩ y =>
  ⟨a * k, (x.mono (le_max_left _ _)).mul (y.mono (le_max_right _ _)),
    fun N => pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (ha N) k⟩
theorem Place2.pow (k : ℕ) (x : Place2 i R f) (y : k ≤ 65536 := by decide) : Place2 (max i 0 + 1) R fun N => f N ^ k :=
  x.pow' (Le.of_nat2 y)
theorem Place2.comp : Place2 i R f → Place2 j R h → Place2 (max (max j 2 + 1 + 1) i + 1) R fun N => f (h N) := fun ⟨_, x, ha⟩ hh =>
  ((hh.add (Place2.const R 2)).pow' x).imp fun _ hb => ⟨hb.1, fun N => (ha _).trans (hb.2 N)⟩
theorem Place2.val {N : ℕ} (x : Place2 i R f) (y : Le i R N) : Le (i + 1 + 2) R (f N) :=
  let ⟨_, a, b⟩ := x; ((y.add Le.discriminant_estimates_le_bound).pow (a.mono (Nat.le_succ i))).of_le2 (b N)
end
theorem cramer_bound_explicit_poly (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : Place2 6 R (rowSchedule κ) :=
  ((Place2.const R _ (Le.factorial3 (j := 0) (Le.pairSub h))).mul
    (((Place2.id2 R).add (Place2.const R 1)).pow' (Le.pairSub (j := 0) h))).mono
theorem kernel_bound_explicit_poly (R : ℕ) (κ : Type) [Fintype κ] (h : Fintype.card κ ≤ R := by assumption) : Place2 7 R (quadratic_schedule_bound κ) :=
  ((cramer_bound_explicit_poly R κ).comp ((Place2.const R (Fintype.card κ)).mul ((Place2.id2 R).mul (Place2.id2 R)))).mono
def complementDigitSum (g r R : ℕ) : Prop := Fintype.card (SymplecticIndex g) ≤ R ∧ Fintype.card (SymplecticIndex g × SymplecticIndex g) ≤ R ∧ Fintype.card (SymplecticIndex g × Fin r) ≤ R ∧
  Fintype.card (Fin r × Fin r) ≤ R ∧ Fintype.card (SymplecticIndex (g + r)) ≤ R ∧ Fintype.card (SymplecticIndex (g + r) × SymplecticIndex (g + r)) ≤ R
theorem dimension_bounds_of_tower {R₀ R : ℕ} (hB : ScaleAtLeast65536 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) (h : E 1 R₀ ≤ R) : complementDigitSum g r R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine le_trans (GrowthBounds.le_E_one_of_Le hB ?_) h <;>
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;>
    repeat' first | exact Le.pairSub hg | exact Le.pairSub hr | apply Le.mul | apply Le.add

theorem top_has_unit_basis {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    SpannedByBounded (⊤ : Submodule ℚ (Matrix m n ℚ)) 1 := fun A _ => by
  rw [matrix_eq_sum_single A]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (A i j) = A i j • single i j (1 : ℚ) by simp]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, boundedInt_single i j⟩)
theorem block_submodule_unit_spanned (m1 : LieBlockAlgebraStatement) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : SpannedByBounded q 1) (hs : SpannedByBounded s 1) :
    SpannedByBounded (blockSubmodule (g := g) (r := r) m1 p q s) (1 + Fintype.card (SymplecticIndex g) * (1 * 1)) := by
  rintro _ ⟨⟨c, a, v, S⟩, ⟨h1, h2, h3, -⟩, rfl⟩
  have ib : ∀ a v S, HasBoundedIntEntries 1 a → HasBoundedIntEntries 1 v → HasBoundedIntEntries 1 S → HasBoundedIntEntries (1 + Fintype.card (SymplecticIndex g) * (1 * 1)) (lieBlockLinearMap2 ℚ m1 ((0 : ℚ), a, v, S) : MatrixFamily (g + r) ℚ) :=
    fun a v S x y z => by have := blocks_int_bounded (k := 0) zero_le_one x y z; rwa [Nat.cast_zero] at this
  rw [show (c, a, v, S) = c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S) by simp, map_add, map_add, map_add,
    map_smul]
  let Z : Set (MatrixFamily (g + r) ℚ) := {A ∈ blockSubmodule m1 p q s | HasBoundedIntEntries (1 + Fintype.card (SymplecticIndex g) * (1 * 1)) A}
  refine add_mem (add_mem (add_mem ?_
    (push (s := Z) hq (lieBlockLinearMap2 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, _, 0, 0),
      ⟨zero_mem _, m, zero_mem _, trivial⟩, rfl⟩, ib _ 0 0 ⟨B, b, rfl⟩ boundedInt_zero boundedInt_zero⟩) a h2))
    (push (s := Z) hs (lieBlockLinearMap2 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) (fun B b m => ⟨⟨(0, 0, _, 0),
      ⟨zero_mem _, zero_mem _, m, trivial⟩, rfl⟩, ib 0 _ 0 boundedInt_zero ⟨B, b, rfl⟩ boundedInt_zero⟩) v h3))
    (push (s := Z) top_has_unit_basis (lieBlockLinearMap2 ℚ m1 ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _) (fun B b _ =>
      ⟨⟨(0, 0, 0, _), ⟨zero_mem _, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ib 0 0 _ boundedInt_zero boundedInt_zero ⟨B, b, rfl⟩⟩) S trivial)
  rcases hp with rfl | rfl
  · rw [show c = 0 from h1, zero_smul]; exact zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, ⟨trivial, zero_mem _, zero_mem _, trivial⟩, rfl⟩, ?_⟩)
    have := blocks_int_bounded (g := g) (r := r) (k := 1) le_rfl boundedInt_zero boundedInt_zero boundedInt_zero
    rwa [Nat.cast_one] at this
theorem blocks_mulVec_low (c : ℚ) (a v S) (j : Fin r) : toSubmodule2 c a v S *ᵥ low ℚ g j = (-c) • low ℚ g j := by
  ext i
  obtain ⟨x | x | x, rfl⟩ := (e3 g r).surjective i <;>
    simp [show low ℚ g j = Pi.single (e3 g r (.inr (.inl j))) 1 from rfl, toSubmodule2, matrixBlock, one_apply, Pi.single_apply]
  split_ifs <;> simp
theorem inter_block_submodule_bounded (m1 : LieBlockAlgebraStatement) (R : ℕ) (hd : complementDigitSum g r R) {p q s} (hp : p = ⊥ ∨ p = ⊤) (hq : SpannedByBounded q 1) (hs : SpannedByBounded s 1) :
    ∃ f, Place2 14 R f ∧ ∀ U N, DefiningMatrices U N → SpannedByBounded (U ⊓ blockSubmodule (g := g) (r := r) m1 p q s) (f N) := by
  obtain ⟨d1, -, -, -, -, hMatrixBound7⟩ := hd
  exact ⟨_, ((kernel_bound_explicit_poly R _ hMatrixBound7).comp ((Place2.id2 R).add ((kernel_bound_explicit_poly R _ hMatrixBound7).comp ((Place2.const R 1).add
    ((Place2.const R (Fintype.card (SymplecticIndex g))).mul (Place2.const R (1 * 1))))))).mono,
    fun _ _ hU => boundedBasis_of_definingEquations (hU.inf2 (definingEquations_of_boundedBasis (block_submodule_unit_spanned m1 hp hq hs)))⟩
theorem inter_parabolic_bounded (m1 : LieBlockAlgebraStatement) (R : ℕ) (hd : complementDigitSum g r R) {𝔭 : Submodule ℚ (MatrixFamily (g + r) ℚ)} (h : ∀ A, A ∈ 𝔭 ↔ IsParabolicInfinitesimal A) :
    ∃ f, Place2 17 R f ∧ ∀ U N, DefiningMatrices U N → SpannedByBounded (U ⊓ 𝔭) (f N) := by
  obtain ⟨f, pf, hf⟩ := inter_block_submodule_bounded m1 R hd (.inr rfl) top_has_unit_basis top_has_unit_basis
  have hDataPart := hd.2.2.2.2.1
  let Φ : MatrixFamily (g + r) ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ := LinearMap.mulRight ℚ (J (Fin (g + r)) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin (g + r)) ℚ)
  have e : DefiningMatrices (LinearMap.ker Φ) (Fintype.card (SymplecticIndex (g + r)) * (1 * 1) + Fintype.card (SymplecticIndex (g + r)) * (1 * 1)) :=
    ⟨Set.range fun p : SymplecticIndex (g + r) × SymplecticIndex (g + r) => entryLinearMap ℚ ℚ p.1 p.2 ∘ₗ Φ, by
      rintro _ ⟨p, rfl⟩
      exact boundedInt_iff_entries.2 fun a b => boundedInt_iff_entries.1 (((boundedInt_single a b).translateWitt.mul symplectic_form_int_bounded).add (symplectic_form_int_bounded.mul (boundedInt_single a b))) p.1 p.2,
    fun x => ⟨by rintro hx _ ⟨p, rfl⟩; exact congrFun (congrFun hx p.1) p.2,
      fun hx => Matrix.ext fun a b => hx _ ⟨(a, b), rfl⟩⟩⟩
  have n := (Place2.const R (Fintype.card (SymplecticIndex (g + r)))).mul (Place2.const R (1 * 1))
  refine ⟨_, (pf.comp ((Place2.id2 R).add (n.add n))).mono, fun U N hU => ?_⟩
  have : 𝔭 = LinearMap.ker Φ ⊓ blockSubmodule m1 ⊤ ⊤ ⊤ := Submodule.ext fun A => (h A).trans ⟨fun x => ⟨x.1, by
      obtain ⟨c, a, v, S, -, -, e⟩ := (block_condition_iff_decomposition m1).1 x
      exact (mem_blockSubmodule_iff m1).2 ⟨c, trivial, a, trivial, v, trivial, S, e.symm⟩⟩, fun x => ⟨x.1, by
      obtain ⟨c, -, a, -, v, -, S, rfl⟩ := (mem_blockSubmodule_iff m1).1 x.2
      exact ⟨-c, blocks_mulVec_low c a v S⟩⟩⟩
  rw [this, ← inf_assoc]
  exact hf _ _ (hU.inf2 e)

theorem normalizer_equations_bounded (n : Type) [Fintype n] [DecidableEq n] (R : ℕ) (d1 : Fintype.card n ≤ R)
    (d2 : Fintype.card (n × n) ≤ R) : ∃ f, Place2 9 R f ∧ ∀ (𝔪 : LieSubalgebra ℚ (Matrix n n ℚ)) N,
    SpannedByBounded 𝔪.toSubmodule N → DefiningMatrices 𝔪.normalizer.toSubmodule (f N) := by
  refine ⟨_, Place2.mono ((Place2.const R (Fintype.card (n × n))).mul ((kernel_bound_explicit_poly R (n × n)).mul
    (((Place2.const R (Fintype.card n)).mul ((Place2.const R 1).mul (Place2.id2 R))).add
      ((Place2.const R (Fintype.card n)).mul ((Place2.id2 R).mul (Place2.const R 1)))))), fun 𝔪 N h => ?_⟩
  obtain ⟨Λ, h1, h2⟩ := definingEquations_of_boundedBasis h
  refine ⟨{l' | ∃ l ∈ Λ, ∃ y ∈ 𝔪, HasBoundedIntEntries N y ∧ l' = l ∘ₗ (LinearMap.mulRight ℚ y - LinearMap.mulLeft ℚ y)}, ?_, fun x => ?_⟩
  · rintro _ ⟨l, hl, y, -, hy, rfl⟩
    exact boundedInt_iff_entries.2 fun i j => (h1 l hl).val (((boundedInt_single i j).mul hy).sub2 (hy.mul (boundedInt_single i j)))
  · refine (𝔪.mem_normalizer_iff x).trans ⟨?_, fun hx y hy => ?_⟩
    · rintro hx _ ⟨l, hl, y, hy, -, rfl⟩
      exact (h2 _).1 (hx y hy) l hl
    · exact Submodule.span_le (p := 𝔪.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x)) |>.2
        (fun z hz => (h2 _).2 fun l hl => hx _ ⟨l, hl, z, hz.1, hz.2, rfl⟩) (h hy)
theorem exists_uniform_reduction_constant (s1 : WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : ℝ}
    (hc : 0 < c) (R₀ R : ℕ) (hB : ScaleAtLeast65536 R₀) (d0 : Fintype.card (m × n) ≤ R₀) (d1 : (c ^ 2)⁻¹ ≤ R₀) (hR : GrowthBounds.E 5 R₀ ≤ R) :
    ∃ f, Place2 11 R f ∧ ∀ (Q : Matrix m m ℝ) χ (Q' : Matrix n n ℝ) χ' (E : Matrix m m ℤ) (E' : Matrix n n ℤ)
      (U : Submodule ℚ (Matrix m n ℚ)) (𝒢 : Set (Matrix m n ℤ)) (X : ℕ), LaurentPoly c Q χ → LaurentPoly c Q' χ' →
      (∀ x ∈ 𝒢, intMatrixCast2 ℚ x ∈ U) → U ≤ Submodule.span ℚ (intMatrixCast2 ℚ '' 𝒢) → (∀ x ∈ 𝒢, ∀ y ∈ 𝒢, |((E * x * E')ᵀ * y).trace| ≤ X) →
      (∀ x ∈ U, ∃ z ∈ baseChangeSubmodule ℝ U, Q * realMatrix x * Q' = intMatrixCast2 ℝ E * z * intMatrixCast2 ℝ E') → SpannedByBounded U (f X) := by
  obtain ⟨C, d2, hC⟩ := explicit_integer_entry_trace_bound (m × n) (c ^ 2) (by positivity) R₀ hB d0 d1
  have d3 : ⌈C⌉₊ ≤ R := (Nat.ceil_le.2 d2).trans hR
  have hCardLe56 : Fintype.card (m × n) ≤ R := (GrowthBounds.le_E_of_le 5 d0).trans hR
  obtain ⟨c', -, hc'⟩ := s1 (m × n) (c ^ 2) (by positivity)
  refine ⟨_, Place2.mono ((Place2.const R ⌈C⌉₊).mul ((((cramer_bound_explicit_poly R (m × n)).pow 2).mul (Place2.const R (Fintype.card (m × n)))).add (Place2.const R 1))),
    fun Q χ Q' χ' E E' U 𝒢 X w w' g1 g2 hOrth10 hLift41 => ?_⟩
  have hw := ((mulVec_eq_zero_of_det_ne_zero m n c Q χ hc w).2 Q' χ' w').1
  have hp := (hc' _ _ hw).1
  have hu := hp.det_pos.ne'.isUnit
  obtain ⟨H, D, h1, h2, h3, h4, h5, -, h7⟩ := proj (fun x : 𝒢 => matrixFlatten ℤ x.1) _ (E ⊗ₖ E'ᵀ) X hp (fun x => by
      obtain ⟨z, hz, e⟩ := hLift41 _ (g1 x.1 x.2)
      refine ⟨matrixFlatten ℝ z, scalar_extension_le_of_le_span ℝ g2 ((Submodule.span ℝ _).comap (matrixFlatten ℝ).toLinearMap) ?_ hz, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [ratCast_intCast_matrix2]
        exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      · rw [realMatrix, ratCast_intCast_matrix2] at e
        rw [← w'.1.eq, show intMatrixToReal2 (E ⊗ₖ E'ᵀ) = intMatrixCast2 ℝ E ⊗ₖ (intMatrixCast2 ℝ E')ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _,
          kronecker_mulVec_flatten, ← e]
        exact kronecker_mulVec_flatten Q Q' (intMatrixCast2 ℝ x.1))
    fun x y => by rw [kronecker_mulVec_flatten, flatten_dot_eq_trace]; exact hOrth10 _ x.2 _ y.2
  have hCApplied := hC _ _ ((rowSchedule (m × n) X ^ 2 * Fintype.card (m × n) + 1 : ℕ) : ℝ) {H} hw (by positivity) (by
      rintro _ rfl
      rw [h5, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, intMatrixToReal2, ← intCast_matrix_mul2]
      refine (AddMonoidHom.map_trace (Int.castAddHom ℝ) _).symm.trans_le ?_
      have := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2)
        (Nat.cast_nonneg (α := ℤ) (Fintype.card (m × n)))
      rw [Int.coe_castAddHom]
      beta_reduce
      exact_mod_cast (h7.trans this).trans (le_add_of_nonneg_right zero_le_one)) H rfl (by
      rw [Matrix.mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ hu]
      exact Submodule.subset_span ⟨H, rfl, rfl⟩)
  refine g2.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  have hSmulEq : (D : ℚ) • intMatrixCast2 ℚ x = ∑ k, (x k.1 k.2 : ℚ) • intMatrixCast2 ℚ ((matrixFlatten ℤ).symm (Hᵀ k)) := by
    ext i j
    have : ∑ k, H (i, j) k * x k.1 k.2 = D * x i j := congrFun (h3 ⟨x, hx⟩) (i, j)
    rw [Matrix.sum_apply]
    show (D : ℚ) * (x i j : ℤ) = ∑ k, (x k.1 k.2 : ℚ) * (H (i, j) k : ℤ)
    simp only [mul_comm (H _ _)] at this
    exact_mod_cast this.symm
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), hSmulEq]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨intSpan_mem_submodule (fun y : 𝒢 => g1 y.1 y.2) (h4 k), _, fun i j => ?_, rfl⟩)
  have := (hCApplied (i, j) k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  show |H (i, j) k| ≤ _
  exact_mod_cast this
theorem projections_bounded_explicit (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (s1 : WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (hAdmissible42 : UnipotentDecompositionStatement)
    (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : ScaleAtLeast65536 R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) : ∃ f, Place2 29 R f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : SubFamily g) b s N, s.IsSymm →
      HasBoundedDuplicationModel (jacobiBlockMatrix (intToRat γ.1) b s) 𝔨 𝔪 → SpannedByBounded 𝔪.toSubmodule N → TorsionMatrixCompatibility 𝔨 T → IsReduced3 c (tau2 T) → lowerRightBlock2 g r ∈ 𝔨.normalizer →
      SpannedByBounded (baseBlockLieSubalgebra 𝔨).toSubmodule (f N) ∧ SpannedByBounded (weight_polynomial_matrix_bound 𝔨) (f N) ∧ SpannedByBounded (two_pow_mono 𝔨) (f N) := by
  have hd : complementDigitSum g r R := dimension_bounds_of_tower hB hg hr₀ ((GrowthBounds.E_mono_index (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, hCardLe56, hDataPart, hMatrixBound7⟩ := id hd
  obtain ⟨u1, hLeMul3, hBoundE, -⟩ : complementDigitSum g r (E 2 R₀) := dimension_bounds_of_tower hB hg hr₀ (GrowthBounds.E_mono_index (by decide) _)
  obtain ⟨c1, u4, hc1, h4⟩ := explicit_reduced_metric_bounds g c hc R₀ hB hg hc'
  obtain ⟨c2, hC2Pos, hC2Spec, h1⟩ := explicit_inverse_weighted_estimate (SymplecticIndex g) c1 hc1 _ (hB.E 2) u1 u4
  rw [GrowthBounds.E_comp] at hC2Pos
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  have hInvMinLe : (min (min c1 c2) 1)⁻¹ ≤ E 3 R₀ := by
    rcases min_choice (min c1 c2) 1 with e | e <;> rw [e]
    · rcases min_choice c1 c2 with e | e <;> rw [e]
      exacts [GrowthBounds.real_le_E_of_le_E u4, hC2Pos]
    · rw [_root_.inv_one]; exact_mod_cast le_trans (by decide) (hB.E 3)
  have hInvMinSqLe : (min (min c1 c2) 1 ^ 2)⁻¹ ≤ E 4 R₀ := by
    rw [← inv_pow]; exact GrowthBounds.real_le_E_succ_of_abs_le hB (GrowthBounds.AbsLe.pow (GrowthBounds.AbsLe.pairSub (by positivity) hInvMinLe) Le.discriminant_estimates_le_bound)
  have hERLe : E 5 (E 4 R₀) ≤ R := (GrowthBounds.E_comp 5 4 R₀).trans_le hR
  obtain ⟨reduceConst, hReduce2, hr0⟩ := exists_uniform_reduction_constant s1 mulVec_eq_zero_of_det_ne_zero (SymplecticIndex g) (SymplecticIndex g) hc3 _ R (hB.E 4) (GrowthBounds.up hLeMul3) hInvMinSqLe hERLe
  obtain ⟨r1, hReduce, hr1⟩ := exists_uniform_reduction_constant s1 mulVec_eq_zero_of_det_ne_zero (SymplecticIndex g) (Fin r) hc3 _ R (hB.E 4) (GrowthBounds.up hBoundE) hInvMinSqLe hERLe
  obtain ⟨witness, hWitnessMem, hWitnessSpec⟩ := inter_block_submodule_bounded m1 R hd (.inl rfl) top_has_unit_basis top_has_unit_basis
  obtain ⟨f1, hPolyF, hf1⟩ := inter_block_submodule_bounded m1 R hd (q := ⊥) (.inl rfl) bot_le top_has_unit_basis
  obtain ⟨f2, pf2, hf2⟩ := inter_block_submodule_bounded m1 R hd (q := ⊥) (s := ⊥) (.inl rfl) bot_le bot_le
  have hLinearComp := hWitnessMem.comp (kernel_bound_explicit_poly R (SymplecticIndex (g + r) × SymplecticIndex (g + r)))
  have k1_2 := hPolyF.comp (kernel_bound_explicit_poly R (SymplecticIndex (g + r) × SymplecticIndex (g + r)))
  have n0 := Place2.const R (Fintype.card (SymplecticIndex g))
  refine ⟨_, Place2.mono (((hReduce2.comp ((Place2.const R (Fintype.card (SymplecticIndex g × SymplecticIndex g))).mul
      ((n0.mul ((n0.mul ((Place2.const R 1).mul hLinearComp)).mul (Place2.const R 1))).mul hLinearComp))).add
    (hReduce.comp ((Place2.const R (Fintype.card (SymplecticIndex g × Fin r))).mul ((n0.mul ((Place2.const R 1).mul k1_2)).mul k1_2)))).add
    (pf2.comp (kernel_bound_explicit_poly R (SymplecticIndex (g + r) × SymplecticIndex (g + r))))), fun 𝔨 𝔪 T γ b s N hs powAct hm hN hr hw => ?_⟩
  have hγ := ((routing_lower_bound g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := hAdmissible42 g r T hN.1
  obtain ⟨t1, -, -, zilber_pink_of_orthogonal_to_both⟩ := a3 𝔨 hp hw
  obtain ⟨n1, neg_one_zpow_mul_self3, -⟩ := (a2 _ _ _ t1).2.1 (zilber_pink_of_orthogonal_to_both hN).1
  have hRBound := (h4 _ hr).1
  have hWidthBound := (mulVec_eq_zero_of_det_ne_zero _ Unit c1 _ _ hc1 hRBound).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have hConjMem7 := (mulVec_eq_zero_of_det_ne_zero _ Unit c2 _ _ hC2Spec (h1 _ _ hRBound).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have hCriterion4 := (mulVec_eq_zero_of_det_ne_zero (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := definingEquations_of_boundedBasis hm
  have hMulInv : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have hGammaSymp := SymplecticGroup.mem_iff'.1 γ.2
  have hInvSymp := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : intMatrixCast2 ℚ γ⁻¹.1 = (intToRat γ.1)⁻¹ := (rat_matrix_inv γ).symm
  refine ⟨generator_bound_mono (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | intMatrixCast2 ℚ z ∈ baseBlockLieSubalgebra 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ witness (quadratic_schedule_bound (SymplecticIndex (g + r) × SymplecticIndex (g + r)) N)} _
      hWidthBound hConjMem7 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    generator_bound_mono (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | intMatrixCast2 ℚ z ∈ weight_polynomial_matrix_bound 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (quadratic_schedule_bound (SymplecticIndex (g + r) × SymplecticIndex (g + r)) N)} _
      hWidthBound hCriterion4 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), generator_bound_mono (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (powAct _).1 ((mem_levi_iff m1 hp).1 hx)
    rw [unipotent_conj_blocks rho_inv_mul_rho hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hWitnessSpec _ _ e) (mulRightLinearMap _ ℚ (intToRat γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (intToRat γ.1)⁻¹ ∘ₗ principalBlockLinearMap ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_blockSubmodule_iff m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (intToRat γ.1)⁻¹ * principalBlockLinearMap ℚ _ * intToRat γ.1
      rw [topLeft_blocks, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (mem_blockSubmodule_iff m1).1 hB'.2
      obtain ⟨v', S', b1, -⟩ := exists_inverse_conjugate_lie_block m1 rho_inv_mul_rho hγ b hs hp powAct (e1.symm ▸ hB'.1 :)
      have e2 : intMatrixCast2 ℚ (γ⁻¹.1 * principalBlockLinearMap ℤ B * γ.1) = (intToRat γ.1)⁻¹ * principalBlockLinearMap ℚ (intMatrixCast2 ℚ B) * intToRat γ.1 := by
        rw [intCast_matrix_mul2, intCast_matrix_mul2, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, topLeft_blocks]
        exact (mem_levi_iff m1 hp).2 (components_mem_of_grading_normalizes m1 hp hw b1).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, hMulInv, Matrix.mul_one, ← Matrix.mul_assoc, hMulInv, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) hGammaSymp hInvSymp]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact int_trace_transpose_mul_bound (int_mul_entry_bound (int_mul_entry_bound symplecticJ_entry_bound hx.2) symplecticJ_entry_bound) hy.2
  · refine ⟨_, (overflow_le_bucket_capacity g _ _ n1).1 _ (to_real_mem_scalar_extension hx), ?_⟩
    have e1 : (extendModuli (tau2 T))⁻¹ = -(hcLe2 (tau2 T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [extendModuli, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (hcLe2 _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, extendModuli, int_cast_symplecticJ]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (powAct _).1 ((mem_vectorPart_iff m1).1 hx)
    rw [unipotent_conj_blocks_zero rho_inv_mul_rho hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (intToRat γ.1)⁻¹ ∘ₗ vectorBlockLinearMap ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_blockSubmodule_iff m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, vectorPart_blocks, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (mem_blockSubmodule_iff m1).1 hB'.2
      obtain ⟨v', S', b1, -, b2⟩ := exists_inverse_conjugate_lie_block m1 rho_inv_mul_rho hγ b hs hp powAct (e1.symm ▸ hB'.1 :)
      have e2 : intMatrixCast2 ℚ (γ⁻¹.1 * vectorBlockLinearMap ℤ B) = (intToRat γ.1)⁻¹ * vectorBlockLinearMap ℚ (intMatrixCast2 ℚ B) := by rw [intCast_matrix_mul2, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, vectorPart_blocks, ← (b2 rfl rfl).1]
        exact (components_mem_of_grading_normalizes m1 hp hw b1).2.1
      · rw [← Matrix.mul_assoc, hMulInv, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGammaSymp]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact int_trace_transpose_mul_bound (int_mul_entry_bound symplecticJ_entry_bound hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (neg_one_zpow_mul_self3 x hx).1, ?_⟩
    rw [extendModuli, int_cast_symplecticJ, intMatrixCast2, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (powAct _).1 ((mem_symPart_iff m1).1 hx)
    rw [unipotent_conj_blocks_zero rho_inv_mul_rho hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, pairing_zero_right5, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (symPart_blocks 0 0 0 x).symm (push (hf2 _ _ e) (centralBlockLinearMap ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (mem_blockSubmodule_iff m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (mem_blockSubmodule_iff m1).1 hB'.2
    obtain ⟨v', S', b1, -, b2⟩ := exists_inverse_conjugate_lie_block m1 rho_inv_mul_rho hγ b hs hp powAct (e1.symm ▸ hB'.1 :)
    refine ⟨?_, centralBlockLinearMap ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, symPart_blocks, ← (b2 rfl rfl).2 rfl]
    exact (components_mem_of_grading_normalizes m1 hp hw b1).2.2
theorem exists_small_weight_element_explicit (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAuxBound24 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (g r : ℕ)
    (R : ℕ) (hd : complementDigitSum g r R) : ∃ f, Place2 19 R f ∧
    ∀ (𝔥 𝔪 : Lie (g + r)) T (γ : SubFamily (g + r)) N, FixesLowVectors γ → HasBoundedDuplicationModel (intToRat γ.1) 𝔥 𝔪 → SpannedByBounded 𝔪.toSubmodule N → IsAdmissibleExtension 𝔥 T →
      ∃ (z : ℤ) (v : IsPowerProductForm g r ℤ) (S : ReducedFourVertexData r ℤ), z ≠ 0 ∧ z.natAbs ≤ f N ∧ toSubmodule2 (z : ℚ) 0 (intMatrixCast2 ℚ v) (intMatrixCast2 ℚ S) ∈ 𝔥 := by
  obtain ⟨d1, d2, d3, hCardLe56, hDataPart, hMatrixBound7⟩ := id hd
  obtain ⟨f, pf, hf⟩ := inter_block_submodule_bounded m1 R hd (q := ⊥) (.inr rfl) bot_le top_has_unit_basis
  refine ⟨_, Place2.mono ((pf.comp (kernel_bound_explicit_poly R (SymplecticIndex (g + r) × SymplecticIndex (g + r)))).add (Place2.const R 1)), fun 𝔥 𝔪 T γ N hγ powAct hm hA => ?_⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · refine ⟨1, 0, 0, one_ne_zero, Nat.le_add_left _ _, ?_⟩
    rw [(lie_block_eq_iff _ 0 _ 0 (intMatrixCast2 ℚ 0) 0 (intMatrixCast2 ℚ 0) 0 m1).2 ⟨.inl hr, rfl, (intCastLinear ℚ).map_zero, (intCastLinear ℚ).map_zero⟩, lie_block_zero3 m1]
    exact 𝔥.zero_mem
  obtain ⟨γ₀, b, s, h0, hs, e⟩ := low_fixing_decomposes rho_inv_mul_rho hγ
  obtain ⟨⟨v₀, s₀, h1, h2⟩, -⟩ := hAdmissible42 g r T hA.1
  have cartanForm_map_one := lift_isLowFixing rho_inv_mul_rho (one_mem _) v₀ h1
  obtain ⟨𝔨, c1⟩ := exists_conj_image (det_isUnit_of_lowFixing cartanForm_map_one) 𝔥
  obtain ⟨v, S, h3, -⟩ := exists_inverse_conjugate_lie_block m1 rho_inv_mul_rho (one_mem _) v₀ h1 hA.2.1 c1 (((hPullCompat g r).2.2 _ ((hPullData g r T hA.1).2.2.2 _ cartanForm_map_one).1).2.1 𝔨
    ((((hAuxBound24 g r _ cartanForm_map_one).2.2.2 _ _ c1).2.2 T hA.1).2.1 hA).2.2 h2)
  rw [Matrix.mul_zero, Matrix.zero_mul, powAct, e, unipotent_conj_blocks_zero rho_inv_mul_rho h0 b hs] at h3
  by_contra hn
  have h4 := push (hf _ _ (definingEquations_of_boundedBasis hm)) (entryLinearMap ℚ ℚ (e3 g r (.inr (.inr ⟨0, hr⟩))) (e3 g r (.inr (.inr ⟨0, hr⟩))))
    (s := {0}) (fun B hB hB' => by
      obtain ⟨t, -, _, rfl, v', -, S', e1⟩ := (mem_blockSubmodule_iff m1).1 hB'.2
      obtain ⟨v, S, b1, b2, -⟩ := exists_inverse_conjugate_lie_block m1 rho_inv_mul_rho h0 b hs hA.2.1 (e ▸ powAct) (e1.symm ▸ hB'.1 :)
      rw [Matrix.mul_zero, Matrix.zero_mul] at b1 b2
      rw [← e, e1, rat_matrix_inv, intToRat, intToRat, ← intCast_matrix_mul2, ← intCast_matrix_mul2] at b2
      have t1 := (blocks_diag_low t 0 v' S' ⟨0, hr⟩).symm.trans (congrFun (congrFun e1 _) _)
      by_contra h5
      refine hn ⟨_, vectorBlockLinearMap ℤ (γ⁻¹.1 * B * γ.1), centralBlockLinearMap ℤ (γ⁻¹.1 * B * γ.1), fun h => h5 (Int.cast_eq_zero.2 h),
        Nat.le_succ_of_le (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hB _ _))), ?_⟩
      rw [t1, (vectorPart_blocks t 0 v S).symm.trans (congrArg (vectorBlockLinearMap ℚ) b2), (symPart_blocks t 0 v S).symm.trans (congrArg (centralBlockLinearMap ℚ) b2)] at b1
      exact b1) _ ⟨h3, (mem_blockSubmodule_iff m1).2 ⟨_, trivial, 0, rfl, _, trivial, _, rfl⟩⟩
  rw [Submodule.span_zero_singleton] at h4
  exact one_ne_zero ((blocks_diag_low _ _ _ _ _).symm.trans h4)
def BoundedLieReduction (g r : ℕ) (c : ℝ) (e : ℕ) : Prop := ∀ (𝔩 : Lie (g + r)) T N, IsReducedMixedPoint c T → TorsionMatrixCompatibility 𝔩 T → SizeAtMost2 𝔩 N →
  ∃ (q : ℕ) (v₀ : IsPowerProductForm g r ℤ) (s₀ : ReducedFourVertexData r ℤ) (liePrime : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    HasBoundedDuplicationModel (jacobiBlockMatrix 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) liePrime 𝔩 ∧ lowerRightBlock2 g r ∈ liePrime.normalizer ∧
    (IsAdmissibleExtension 𝔩 T → lowerRightBlock2 g r ∈ liePrime) ∧ SpannedByBounded (baseBlockLieSubalgebra liePrime).toSubmodule ((N + 2) ^ e) ∧ SpannedByBounded (weight_polynomial_matrix_bound liePrime) ((N + 2) ^ e) ∧
    SpannedByBounded (two_pow_mono liePrime) ((N + 2) ^ e)
theorem has_small_lie_generators_explicit (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (s1 : WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement)
    (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAuxBound24 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (g r : ℕ) {c : ℝ} (hc : 0 < c)
    (R₀ : ℕ) (hB : ScaleAtLeast65536 R₀) (hg : g ≤ R₀) (hr₀ : r ≤ R₀) (hc' : c⁻¹ ≤ R₀) (R : ℕ) (hR : E 9 R₀ ≤ R) :
    ∃ e, Le 55 R e ∧ BoundedLieReduction g r c e := by
  have hd : complementDigitSum g r R := dimension_bounds_of_tower hB hg hr₀ ((GrowthBounds.E_mono_index (by decide) _).trans hR)
  obtain ⟨d1, d2, d3, hCardLe56, hDataPart, hMatrixBound7⟩ := id hd
  obtain ⟨certificate, pp, hp⟩ := projections_bounded_explicit l1 routing_lower_bound overflow_le_bucket_capacity s1 mulVec_eq_zero_of_det_ne_zero m1 rho_inv_mul_rho hAdmissible42 g r hc R₀ hB hg hr₀ hc' R hR
  obtain ⟨f1, hPolyF, hf1⟩ := exists_small_weight_element_explicit m1 rho_inv_mul_rho hPullData hPullCompat hAuxBound24 hAdmissible42 g r R hd
  obtain ⟨𝔭, hp1, hp2⟩ := (hPullCompat g r).2.1
  obtain ⟨fn, hFnBound, hn⟩ := normalizer_equations_bounded (SymplecticIndex (g + r)) R hDataPart hMatrixBound7
  obtain ⟨indexMap, pi, hi⟩ := inter_parabolic_bounded m1 R hd (𝔭 := 𝔭.toSubmodule) hp1
  have P0 := (Place2.id2 R).add (pi.comp hFnBound)
  have hRankDistW := (Place2.const R (Fintype.card (SymplecticIndex g × Fin r))).mul ((kernel_bound_explicit_poly R (SymplecticIndex g × Fin r)).comp (pp.comp P0))
  have hRankDistFin := (Place2.const R (Fintype.card (Fin r × Fin r))).mul ((kernel_bound_explicit_poly R (Fin r × Fin r)).comp (pp.comp P0))
  have n0 := Place2.const R (Fintype.card (SymplecticIndex g))
  obtain ⟨e, hEPoly, he⟩ := (((Place2.const R 2).mul ((hPolyF.comp P0).pow 2)).mul ((((Place2.const R 1).add hRankDistW).add hRankDistFin).add
    (n0.mul (n0.mul (((Place2.const R 1).add hRankDistW).mul hRankDistW))))).add pp
  refine ⟨e, hEPoly.mono (by decide), fun 𝔩 T N hT hN hS => ?_⟩
  replace he := he N
  beta_reduce at he
  obtain ⟨γ, 𝔪, hγ, powAct, hm⟩ := exists_reduced_conjugate2 routing_lower_bound hS
  have hGammaCondition := ((rho_inv_mul_rho g r).2.2.1 γ hγ).1
  obtain ⟨γ₀, b₀, s₀, h0, hs₀, eγ⟩ := low_fixing_decomposes rho_inv_mul_rho hγ
  have par : ∀ (𝔨 𝔥 𝔫 : Lie (g + r)) b s M, s.IsSymm → HasBoundedDuplicationModel (jacobiBlockMatrix 1 b s) 𝔨 𝔥 → HasBoundedDuplicationModel (intToRat γ.1) 𝔥 𝔫 → SpannedByBounded 𝔫.toSubmodule M →
      TorsionMatrixCompatibility 𝔥 T → lowerRightBlock2 g r ∈ 𝔨.normalizer → _ := fun 𝔨 𝔥 𝔫 b s M hs c1 c2 h1 h2 h3 =>
    hp 𝔨 𝔫 _ γ₀ _ _ M ((hs₀.add hs).add ((pairing_is_symm2 b₀ (intToRat γ₀.1 * b) m1).smul (2 : ℚ)⁻¹)) (by
      have := conjugates_mul2 c1 c2
      rwa [eγ, (((rho_inv_mul_rho g r).1 ℚ).2.2 _ h0 b₀ s₀).2.1, Matrix.mul_one] at this) h1 ((compat_transport_unipotent rho_inv_mul_rho hAuxBound24 hs c1 hT.1).1 h2)
      ((translation_action_coordinates routing_lower_bound m1 base_ad_cube_mul_vec hT.1 (-b) hs.neg).1.symm ▸ hT.2.1) h3
  obtain ⟨𝔥, 𝔫, c2, g1, g2, hOrth10, hLift41⟩ : ∃ 𝔥 𝔫, HasBoundedDuplicationModel (intToRat γ.1) 𝔥 𝔫 ∧ SpannedByBounded 𝔫.toSubmodule (N + indexMap (fn N)) ∧ IsAdmissibleExtension 𝔥 T ∧
      𝔥 ≤ 𝔩.normalizer ∧ (IsAdmissibleExtension 𝔩 T → 𝔥 ≤ 𝔩) := by
    by_cases hA : IsAdmissibleExtension 𝔩 T
    · exact ⟨𝔩, 𝔪, powAct, generator_bound_mono hm (Nat.le_add_right _ _), hA, 𝔩.le_normalizer, fun _ => le_rfl⟩
    obtain ⟨a1, a2, -, hTSpec, -⟩ := (hPullCompat g r).2.2 T hT.1
    refine ⟨𝔩.normalizer ⊓ 𝔭, 𝔪.normalizer ⊓ 𝔭, fun A => and_congr (conjugates_normalizer (det_isUnit_of_lowFixing hGammaCondition) powAct A) ?_,
      generator_bound_mono (hi _ _ (hn 𝔪 N hm)) (Nat.le_add_left _ _), ⟨hT.1, fun A h => (hp1 A).1 h.2, Submodule.span_mono
        (Set.image_mono (le_inf ((hTSpec 𝔩 hN.2.1).1 hN) (a2 _ (hp2 T hT.1).1.2.2) :)) a1.2.2⟩, inf_le_left,
      fun h => absurd h hA⟩
    obtain ⟨𝔨, hCoeffBounds4⟩ := exists_conj_image (det_isUnit_of_lowFixing hGammaCondition) 𝔭
    obtain ⟨lieSubalgebra, hLieCondition⟩ := exists_conjugate_lie2 (det_isUnit_of_lowFixing hGammaCondition) 𝔭
    exact ⟨fun h => (hp1 _).2 (((((hAuxBound24 g r _ hGammaCondition).2.2.2 _ _ hCoeffBounds4).2.2 T hT.1).2.1 (hp2 T hT.1).1).2.1 _ ((hCoeffBounds4 A).1 h)),
      fun h => (hp1 _).2 (((((hAuxBound24 g r _ (hAuxBound24 g r _ hGammaCondition).1).2.2.2 _ _ (lie_conjugacy_inv (det_isUnit_of_lowFixing hGammaCondition) hLieCondition)).2.2 T hT.1).2.1
        (hp2 T hT.1).1).2.1 _ ((hLieCondition A).2 h))⟩
  obtain ⟨z, v, S, z0, hCoeffBound, hMemLie⟩ := hf1 𝔥 𝔫 T γ _ hγ c2 g1 g2
  have hZRatNeZero : (z : ℚ) ≠ 0 := Int.cast_ne_zero.2 z0
  obtain ⟨v0, ev⟩ : ∃ v0, v0 = (z : ℚ)⁻¹ • intMatrixCast2 ℚ v := ⟨_, rfl⟩
  obtain ⟨s0, hSZeroEq⟩ : ∃ s0, s0 = (2 : ℚ)⁻¹ • (z : ℚ)⁻¹ • intMatrixCast2 ℚ S := ⟨_, rfl⟩
  have hs0 : s0.IsSymm := hSZeroEq ▸ ((symplectic_lie_and_symm_of_block_condition m1 (g2.2.1 _ hMemLie)).2.smul _).smul _
  obtain ⟨𝔨, c1⟩ := exists_conjugate_lie2 (det_isUnit_of_lowFixing (lift_isLowFixing rho_inv_mul_rho (one_mem _) v0 hs0)) 𝔥
  have hWidthBound : lowerRightBlock2 g r ∈ 𝔨 := by
    have := 𝔥.smul_mem (z : ℚ)⁻¹ hMemLie
    rw [smul_to_submodule _ _ _ _ _ m1, inv_mul_cancel₀ hZRatNeZero, smul_zero] at this
    rwa [c1, unipotent_conj_weight rho_inv_mul_rho v0 hs0, ev, hSZeroEq, smul_inv_smul₀ two_ne_zero]
  have A1 := (compat_transport_unipotent rho_inv_mul_rho hAuxBound24 hs0 c1 hT.1).2 g2
  obtain ⟨-, a2, a3, -⟩ := hAdmissible42 g r _ A1.1
  obtain ⟨t1, -, hEstimate13, -⟩ := a3 𝔨 A1.2.1 (𝔨.le_normalizer hWidthBound)
  obtain ⟨-, u1, hLeMul3⟩ := (a2 _ _ _ t1).1.1 (hEstimate13 hWidthBound ▸ A1 :)
  obtain ⟨-, hParamAux, hParamCondition⟩ := par 𝔨 𝔥 𝔫 v0 s0 _ hs0 c1 c2 g1 ((((hPullCompat g r).2.2 T hT.1).2.2.1 𝔥 g2).1) (𝔨.le_normalizer hWidthBound)
  rw [(translation_action_coordinates routing_lower_bound m1 base_ad_cube_mul_vec hT.1 _ hs0.neg).2.1] at u1
  rw [(translation_action_coordinates routing_lower_bound m1 base_ad_cube_mul_vec hT.1 _ hs0.neg).2.2] at hLeMul3
  obtain ⟨b, b1, b2⟩ := exists_nearby_int_matrix_mem hParamAux u1
  obtain ⟨d, hDecomp⟩ : ∃ d, lowerUnit T = ratToRealMatrixLinearMap v0 + ratToRealMatrixLinearMap (intMatrixCast2 ℚ b) + d := ⟨lowerUnit T - _, (add_sub_cancel _ _).symm⟩
  have d1 : lowerUnit T + realMatrix (-v0) - ratToRealMatrixLinearMap (intMatrixCast2 ℚ b) = d := by rw [hDecomp, realMatrix_eq_linear, map_neg]; abel
  have d2 : ∀ i j, |d i j| ≤ _ := fun i j => (congrArg abs ((congrFun (congrFun d1 i) j).symm.trans
    (congrArg ((lowerUnit T + realMatrix (-v0)) i j - ·) (Rat.cast_intCast (b i j))))).trans_le (b2 i j)
  have d3 : (hSignSq T).map re - (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (v0 + intMatrixCast2 ℚ b)) d - realMatrix (s0 + (2 : ℚ)⁻¹ • scaledBoxBudget v0 (intMatrixCast2 ℚ b)) ∈ baseChangeSubmodule ℝ (two_pow_mono 𝔨) := by
    refine Set.mem_of_eq_of_mem ?_ (Submodule.sub_mem _ (re_smul_mem_rationalSpan hLeMul3 1) (Submodule.smul_mem _ (2 : ℝ)⁻¹
      (rational_span_pairing_mem t1.2.2.2 _ (to_real_mem_scalar_extension b1) d (d1 ▸ Submodule.sub_mem _ u1 (to_real_mem_scalar_extension b1)))))
    rw [one_smul, show ∀ y : ReducedFourVertexData r ℝ, (hSignSq T + local_rules y).map re = (hSignSq T).map re + y from fun _ => rfl, hDecomp]
    simp only [realMatrix_eq_linear, map_add, map_neg, rat_to_real_matrix_smul, rat_to_real_matrix_pairing, Rat.cast_inv, Rat.cast_ofNat]
    simp only [pairing_eq_bilinear_map, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, pairing_bilinear_self]
    module
  obtain ⟨l, k1_2, k2⟩ := exists_nearby_int_matrix_mem hParamCondition d3
  obtain ⟨v1, hVOneEq⟩ : ∃ v1, v1 = v0 + intMatrixCast2 ℚ b := ⟨_, rfl⟩
  obtain ⟨s1, hSOneEq⟩ : ∃ s1, s1 = s0 + (2 : ℚ)⁻¹ • scaledBoxBudget v0 (intMatrixCast2 ℚ b) + intMatrixCast2 ℚ l := ⟨_, rfl⟩
  have hs1 : s1.IsSymm := hSOneEq ▸ (hs0.add ((pairing_is_symm2 _ _ m1).smul _)).add (t1.2.1 _ k1_2)
  have hConjMem7 : jacobiBlockMatrix 1 v1 s1 * lowerRightBlock2 g r * (jacobiBlockMatrix 1 v1 s1)⁻¹ ∈ 𝔥 := by
    have := (c1 _).1 (lie_block_mem_of_components_mem m1 hWidthBound b1 (Submodule.smul_mem _ (2 : ℚ) k1_2))
    rw [unipotent_conj_blocks_zero rho_inv_mul_rho (one_mem _) v0 hs0, Matrix.one_mul] at this
    rw [unipotent_conj_weight rho_inv_mul_rho v1 hs1, hVOneEq, hSOneEq]
    convert this using 2 <;> module
  have cartanForm_map_one : ((2 * z.natAbs ^ 2 : ℕ) : ℚ) = 2 * z ^ 2 := by
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have q0 : 0 < 2 * z.natAbs ^ 2 := by positivity
  obtain ⟨V, hVEq6⟩ : ∃ V, intCastLinear ℚ V = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • v1 := by
    refine ⟨(2 * z) • v + (2 * z ^ 2) • b, ?_⟩
    rw [map_add, map_smul, map_smul, cartanForm_map_one, hVOneEq, ev]
    show _ • intMatrixCast2 ℚ v + _ • intMatrixCast2 ℚ b = _
    match_scalars <;> field_simp
  obtain ⟨W, is⟩ : ∃ W, intCastLinear ℚ W = ((2 * z.natAbs ^ 2 : ℕ) : ℚ) • s1 := by
    refine ⟨z • S + z • (bᵀ * J (Fin g) ℤ * v - vᵀ * J (Fin g) ℤ * b) + (2 * z ^ 2) • l, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, int_pairing_cast, cartanForm_map_one, hSOneEq, hSZeroEq, ev, pairing_eq_bilinear_map (_ • _), map_smul,
      LinearMap.smul_apply, ← pairing_eq_bilinear_map]
    show _ • intMatrixCast2 ℚ S + _ + _ • intMatrixCast2 ℚ l = _
    match_scalars <;> field_simp
  generalize Fintype.card (SymplecticIndex g × Fin r) * quadratic_schedule_bound (SymplecticIndex g × Fin r) (certificate (N + indexMap (fn N))) = entryBound4 at he d2
  generalize Fintype.card (Fin r × Fin r) * quadratic_schedule_bound (Fin r × Fin r) (certificate (N + indexMap (fn N))) = M2 at he k2
  have x1 : ∀ i j, |realMatrix v1 i j| ≤ 1 + entryBound4 := fun i j => by
    have : realMatrix v1 i j = lowerUnit T i j - d i j := by rw [hDecomp, hVOneEq, realMatrix_eq_linear, map_add]; simp
    rw [this]
    exact (abs_sub _ _).trans (add_le_add (hT.2.2.1 i j) (d2 i j))
  have hSOneEntryBound : ∀ i j, |realMatrix s1 i j| ≤ (1 + entryBound4 + M2 + Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * ((1 + entryBound4) * entryBound4)) : ℕ) :=
    fun i j => by
    have h1 := abs_le.1 (k2 i j)
    have h2 := abs_le.1 (pairing_entry_bound x1 d2 i j)
    have h3 := abs_le.1 (hT.2.2.2 i j)
    have h4 : realMatrix s1 i j = realMatrix (s0 + (2 : ℚ)⁻¹ • scaledBoxBudget v0 (intMatrixCast2 ℚ b)) i j + l i j := by rw [hSOneEq]; simp [realMatrix]
    simp only [← hVOneEq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_apply] at h1
    push_cast
    rw [abs_le]
    constructor <;> linarith [entryBound4.cast_nonneg (α := ℝ)]
  have hYBoundImp : ∀ Y ≤ 1 + entryBound4 + M2 + Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * ((1 + entryBound4) * entryBound4)),
      2 * z.natAbs ^ 2 * Y ≤ (N + 2) ^ e := fun Y hY =>
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hCoeffBound 2)) hY).trans ((Nat.le_add_right _ _).trans he)
  have hu := det_isUnit_of_lowFixing (lift_isLowFixing rho_inv_mul_rho (one_mem _) v1 hs1)
  obtain ⟨liePrime, hCoeffBounds4⟩ := exists_conjugate_lie2 hu 𝔩
  have hCriterion4 := (conjugates_normalizer hu hCoeffBounds4 _).2 (hOrth10 hConjMem7)
  obtain ⟨hParamLeft, y2, hParamRight⟩ := par liePrime 𝔩 𝔪 v1 s1 N hs1 hCoeffBounds4 powAct hm hN hCriterion4
  have hSummandLe := (Nat.le_add_left _ _).trans he
  have hCastNeZero6 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  generalize 2 * z.natAbs ^ 2 = q at q0 hCastNeZero6 hVEq6 is hYBoundImp
  have hWCastSymm : (intCastLinear ℚ W)ᵀ = intCastLinear ℚ W := by
    rw [is]
    exact hs1.smul _
  refine ⟨q, V, W, liePrime, q0, (mul_one q).ge.trans (hYBoundImp 1 (by omega)), Matrix.ext fun i j => Int.cast_injective (α := ℚ)
      (congrFun (congrFun hWCastSymm i) j),
    fun i j => (abs_entry_le_mul_of_cast_eq_smul (Y := 1 + entryBound4) hVEq6 (by exact_mod_cast x1) i j).trans (by exact_mod_cast hYBoundImp _ (by omega)),
    fun i j => (abs_entry_le_mul_of_cast_eq_smul is hSOneEntryBound i j).trans (by exact_mod_cast hYBoundImp _ le_rfl), ?_, hCriterion4, fun h => (hCoeffBounds4 _).2 (hLift41 h hConjMem7),
    generator_bound_mono hParamLeft hSummandLe, generator_bound_mono y2 hSummandLe, generator_bound_mono hParamRight hSummandLe⟩
  rw [← inv_smul_smul₀ hCastNeZero6 v1, ← inv_smul_smul₀ hCastNeZero6 s1, ← hVEq6, ← is] at hCoeffBounds4
  exact hCoeffBounds4
theorem conjugate_mk_bounded_explicit (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (g r R : ℕ) (d1 : Fintype.card (SymplecticIndex g) ≤ R) : ∃ f, Place2 22 R f ∧ ∀ ε 𝔥 B L (𝔨 : Lie (g + r)) (q X : ℕ) (V : IsPowerProductForm g r ℚ)
    (W : ReducedFourVertexData r ℚ), IsSplitGadget 𝔥 B L → 0 < q → q ≤ X → HasBoundedIntEntries X V → HasBoundedIntEntries X W → W.IsSymm →
      HasBoundedDuplicationModel (jacobiBlockMatrix 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) (mk ε 𝔥 B L) 𝔨 → SpannedByBounded 𝔥.toSubmodule X → SpannedByBounded B X → SpannedByBounded L X →
      SpannedByBounded 𝔨.toSubmodule (f X) := by
  have n0 := Place2.const R (Fintype.card (SymplecticIndex g))
  have hIdSq := (Place2.id2 R).mul (Place2.id2 R)
  have hTwoMulId := (Place2.const R 2).mul (Place2.id2 R)
  have hScaleMul := fun {j f} (h : Place2 j R f) => (Place2.const R 2).mul ((n0.pow 2).mul ((Place2.id2 R).mul h))
  have P := (((((hTwoMulId.mul (Place2.id2 R)).mul (Place2.id2 R)).add (hTwoMulId.mul (n0.mul hIdSq))).add (hTwoMulId.mul (hScaleMul (Place2.id2 R)))).add (hScaleMul (n0.mul hIdSq))).add
    (hTwoMulId.mul hTwoMulId)
  refine ⟨_, (P.add (n0.mul (P.mul (Place2.const R 1)))).mono, fun ε 𝔥 B L 𝔨 q X V W t q0 cartanForm_map_one hV hW hs powAct s0 s1 s2 A hA => ?_⟩
  have hs' := hs.smul (q : ℚ)⁻¹
  have hu := det_isUnit_of_lowFixing (lift_isLowFixing rho_inv_mul_rho (one_mem _) ((q : ℚ)⁻¹ • V) hs')
  have hm := ((m1 g r).2.2.2 ε 𝔥 B L t).1
  have hCastNeZero6 := Nat.cast_ne_zero (R := ℚ).2 q0.ne'
  have hOneLeX : 1 ≤ X := q0.trans_le cartanForm_map_one
  beta_reduce
  generalize hDataZ : 2 * X * X * X + _ + _ + _ + _ = Z
  let N := Submodule.span ℚ {A ∈ 𝔨.toSubmodule | HasBoundedIntEntries (Z + Fintype.card (SymplecticIndex g) * (Z * 1)) A}
  let Φ := conjLinear (jacobiBlockMatrix 1 ((q : ℚ)⁻¹ • V) ((q : ℚ)⁻¹ • W)) ∘ₗ lieBlockLinearMap2 ℚ m1
  have key : ∀ k : ℕ, k ≤ 1 → (ε = false → (k : ℚ) = 0) → ∀ a ∈ 𝔥, ∀ v ∈ B, ∀ S ∈ L, HasBoundedIntEntries X a → HasBoundedIntEntries X v → HasBoundedIntEntries X S →
      Φ (k, a, v, S) ∈ N := fun k hk hε a ha v hWitness S hS ia hVEq6 is => by
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 (show 2 * q * q ≠ 0 by positivity))]
    refine Submodule.subset_span ⟨𝔨.smul_mem _ ((powAct _).1 ((hm _).2 ⟨k, hε, a, ha, v, hWitness, S, hS, rfl⟩)), ?_⟩
    have e : ((2 * q * q : ℕ) : ℚ) • Φ (k, a, v, S) = toSubmodule2 ((2 * q * q * k : ℕ) : ℚ) (((2 * q * q : ℕ) : ℚ) • a)
        (((2 * q * q : ℕ) : ℚ) • v - ((2 * q : ℕ) : ℚ) • (a * V) + ((2 * q * k : ℕ) : ℚ) • V)
        (((2 * q * q : ℕ) : ℚ) • S + ((2 * q : ℕ) : ℚ) • scaledBoxBudget V v - scaledBoxBudget V (a * V) + ((2 * q * (2 * k) : ℕ) : ℚ) • W) := by
      refine (congrArg _ (unipotent_conj_blocks rho_inv_mul_rho (one_mem _) _ hs' k (t.1 a ha) v S)).trans ?_
      rw [smul_to_submodule _ _ _ _ _ m1]
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, pairing_eq_bilinear_map, map_smul, LinearMap.smul_apply]
      congr 1
      · push_cast
        ring
      · match_scalars <;> field_simp
      · match_scalars <;> field_simp
    have b1 : 2 * q * q * X ≤ 2 * X * X * X := by gcongr
    have b2 : 2 * q * q * k ≤ 2 * X * X * X := by gcongr; omega
    have hScaleLe : ∀ Y, 2 * q * Y ≤ 2 * X * Y := fun Y => by gcongr
    have hProdLe : 2 * q * (2 * k) * X ≤ 2 * X * (2 * X) := by
      rw [mul_assoc (2 * q), mul_assoc 2 k]
      gcongr
      exact mul_le_of_le_one_left' hk
    have hProdLeSq : 2 * q * k * X ≤ 2 * X * (2 * X) := le_trans (by gcongr; omega) hProdLe
    have hMulMem := HasBoundedIntEntries.mul (m := SymplecticIndex g) ia hV
    rw [e]
    exact blocks_int_bounded (by omega) ((ia.smul _).mono (by omega))
      (((((hVEq6.smul _).mono b1).sub2 ((hMulMem.smul _).mono (hScaleLe _))).add ((hV.smul _).mono hProdLeSq)).mono (by omega))
      ((((((is.smul _).mono b1).add (((pairing_int_bounded hV hVEq6).smul _).mono (hScaleLe _))).sub2 (pairing_int_bounded hV hMulMem)).add
        ((hW.smul _).mono hProdLe)).mono (by omega))
  rw [← conj_inv_conj3 hu A] at hA ⊢
  obtain ⟨c, hc, a, ha, v, hWitness, S, hS, e⟩ := (hm _).1 ((powAct _).2 hA)
  have hLinearComp := key 0 zero_le_one fun _ => Nat.cast_zero
  have : Φ (c • (1, 0, 0, 0) + (0, a, 0, 0) + (0, 0, v, 0) + (0, 0, 0, S)) ∈ N := by
    rw [map_add, map_add, map_add, map_smul]
    refine N.add_mem (N.add_mem (N.add_mem ?_ ?_) ?_) ?_
    · cases ε
      · rw [hc rfl, zero_smul]
        exact N.zero_mem
      · exact N.smul_mem _ (key 1 le_rfl nofun 0 𝔥.zero_mem 0 B.zero_mem 0 L.zero_mem boundedInt_zero boundedInt_zero boundedInt_zero)
    · exact N.span_eq.le (push s0 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => hLinearComp _ h2 0 B.zero_mem 0 L.zero_mem ⟨Z, h1, rfl⟩ boundedInt_zero boundedInt_zero) a ha)
    · exact N.span_eq.le (push s1 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)
        (fun Z h1 h2 => hLinearComp 0 𝔥.zero_mem _ h2 0 L.zero_mem boundedInt_zero ⟨Z, h1, rfl⟩ boundedInt_zero) v hWitness)
    · exact N.span_eq.le (push s2 (Φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)
        (fun Z h1 h2 => hLinearComp 0 𝔥.zero_mem 0 B.zero_mem _ h2 boundedInt_zero boundedInt_zero ⟨Z, h1, rfl⟩) S hS)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add, smul_eq_mul, mul_one] at this
  rw [e]
  exact this
theorem exists_small_subalgebra_explicit (routing_lower_bound : GramDeterminantBounds) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (hPullData : ComplexStructureEquivariance) (hAuxBound24 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (g r : ℕ) {c : ℝ} (R : ℕ)
    (d1 : Fintype.card (SymplecticIndex g) ≤ R) (ms : ∃ e, Le 55 R e ∧ BoundedLieReduction g r c e) :
    ∃ f, Place2 58 R f ∧ ∀ (𝔩 : Lie (g + r)) T N, IsReducedMixedPoint c T → SizeAtMost2 𝔩 N → TorsionMatrixCompatibility 𝔩 T → (IsAdmissibleExtension 𝔩 T → SpannedByBounded 𝔩.toSubmodule (f N)) ∧
      ∃ liePrime : Lie (g + r), SpannedByBounded liePrime.toSubmodule (f N) ∧ liePrime ≤ 𝔩 ∧ TorsionMatrixCompatibility liePrime T ∧ lieLocus liePrime T = lieLocus 𝔩 T ∧
        ∀ 𝔲, modular_uniform_below_budget g 𝔲 ≤ 𝔩 → modular_uniform_below_budget g 𝔲 ≤ liePrime := by
  obtain ⟨e, hEPoly, he⟩ := ms
  obtain ⟨f, pf, hf⟩ := conjugate_mk_bounded_explicit m1 rho_inv_mul_rho g r R d1
  refine ⟨_, (pf.comp ⟨e, hEPoly, fun _ => le_rfl⟩).mono, fun 𝔩 T N hT hS hN => ?_⟩
  obtain ⟨q, v, s, 𝔨, q0, cartanForm_map_one, hs, hWitness, hs', powAct, hw, hA, s0, s1, s2⟩ := he 𝔩 T N hT hN hS
  have hMemScaled := lift_isLowFixing rho_inv_mul_rho (one_mem _) ((q : ℚ)⁻¹ • intMatrixCast2 ℚ v) ((hs.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have hu := det_isUnit_of_lowFixing hMemScaled
  obtain ⟨pq', hPQAux, -, hpqProp⟩ := hAuxBound24 g r _ hMemScaled
  have n1 := (((hAuxBound24 g r _ pq').2.2.2 _ _ (lie_conjugacy_inv hu powAct)).2.2 T hT.1).1 hN
  obtain ⟨-, -, a3, -⟩ := hAdmissible42 g r _ n1.1
  obtain ⟨t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both⟩ := a3 𝔨 n1.2.1 hw
  obtain ⟨neg_one_zpow_mul_self3, hWidthBound, -⟩ := zilber_pink_of_orthogonal_to_both n1
  have key := fun ε 𝔪 c => hf ε _ _ _ 𝔪 q _ _ _ t1 q0 cartanForm_map_one ⟨v, by exact_mod_cast hWitness, rfl⟩ ⟨s, by exact_mod_cast hs', rfl⟩
    (hs.map _) c s0 s1 s2
  obtain ⟨liePrime, c2⟩ := exists_conj_image hu (mk false (baseBlockLieSubalgebra 𝔨) (weight_polynomial_matrix_bound 𝔨) (two_pow_mono 𝔨))
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 false _ _ _ t1
  have hConjMem7 := ((a3 _ neg_one_zpow_mul_self3.2.1 (weight_mem_normalizer_mk m1 t1 false)).2.2.2 neg_one_zpow_mul_self3).2.1
  rw [e0, e1, e2, ← hWidthBound] at hConjMem7
  have b1 := (hpqProp _ _ c2).2.2 _ n1.1
  have b2 := ((hpqProp _ _ powAct).2.2 _ n1.1).2.2.1
  rw [action_inv_cancel2 routing_lower_bound hPullData hAuxBound24 hMemScaled hT.1] at b1 b2
  refine ⟨fun h => key true 𝔩 (hEstimate13 (hA h) ▸ powAct :), liePrime, key false liePrime c2, (conj_le_iff hu c2 powAct).1 t2, b1.1 neg_one_zpow_mul_self3,
    by rw [← b1.2.2.1, hConjMem7, b2], fun 𝔲 h => (conj_le_iff hu (hPQAux 𝔲) c2).1 fun A hA => ?_⟩
  obtain ⟨S, -, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
  exact (hm _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, (mem_symPart_iff m1).2 ((conj_le_iff hu (hPQAux 𝔲) powAct).2 h hA), rfl⟩
theorem coordinateLieEstimate_holds (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (s1 : WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement)
    (hAuxBound24 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) : BoundedLiftNormalizerStatement := fun g r _ hc R₀ hB hg hr hc' =>
  (has_small_lie_generators_explicit l1 routing_lower_bound overflow_le_bucket_capacity s1 mulVec_eq_zero_of_det_ne_zero m1 rho_inv_mul_rho base_ad_cube_mul_vec hPullData hPullCompat hAuxBound24 hAdmissible42 g r hc R₀ hB hg hr hc' _ le_rfl).imp fun _ h => ⟨GrowthBounds.le_E_succ_of_Le hB h.1.mono, h.2⟩
theorem lieEquationEstimate_holds (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (s1 : WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : ReducedBoundProperties) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement)
    (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (hAuxBound24 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) : BoundedLieEquationsStatement := by
  intro g r c hc R₀ hB hg hr hc'
  have hd : complementDigitSum g r (E 9 R₀) := dimension_bounds_of_tower hB hg hr (GrowthBounds.E_mono_index (by decide) _)
  obtain ⟨f, pf, hf⟩ := exists_small_subalgebra_explicit routing_lower_bound m1 rho_inv_mul_rho hPullData hAuxBound24 hAdmissible42 g r _ hd.1
    (has_small_lie_generators_explicit l1 routing_lower_bound overflow_le_bucket_capacity s1 mulVec_eq_zero_of_det_ne_zero m1 rho_inv_mul_rho base_ad_cube_mul_vec hPullData hPullCompat hAuxBound24 hAdmissible42 g r hc R₀ hB hg hr hc' _ le_rfl)
  obtain ⟨e, hEPoly, he⟩ := (kernel_bound_explicit_poly _ (SymplecticIndex (g + r) × SymplecticIndex (g + r)) hd.2.2.2.2.2).comp pf
  refine ⟨e, GrowthBounds.le_E_succ_of_Le hB (hEPoly.mono (by decide)), fun 𝔥 T N hT hA hS => ?_⟩
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := exists_bounded_int_reconstruction_and_tests ((hf 𝔥 T N hT hS (((hPullCompat g r).2.2 T hT.1).2.2.1 𝔥 hA).1).1 hA)
  have b : (quadratic_schedule_bound (SymplecticIndex (g + r) × SymplecticIndex (g + r)) (f N) : ℤ) ≤ (N + 2) ^ e := by exact_mod_cast he N
  have e1 : ∀ B : MatrixFamily (g + r) ℤ, toC (intToRat B) = intMatrixCast2 ℂ B := ratCast_intCast_matrix2 ℂ
  have k1_2 : Submodule.span ℂ (Set.range fun k => intMatrixCast2 ℂ (h k)) ≤ degreeBlock 𝔥 := Submodule.span_le.2
    (Set.range_subset_iff.2 fun k => Submodule.subset_span ⟨_, h3 k, e1 _⟩)
  have k2 : ∀ Y, (∀ k, matrixFlatten ℂ (intMatrixCast2 ℂ (l k)) ⬝ᵥ matrixFlatten ℂ Y = 0) → Y ∈ Submodule.span ℂ (Set.range fun k => intMatrixCast2 ℂ (h k)) :=
    fun Y hY => by
      rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℂ).2 h1), (h4 ℂ Y).2 hY]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simp only [e1]
  exact ⟨h, fun k => (l k)ᵀ, fun k i j => ⟨(h2 k i j).1.trans b, (h2 k j i).2.trans b⟩,
    le_antisymm (fun Y hY => k2 Y ((h4 ℂ Y).1 hY)) k1_2, fun Y => ⟨fun hY k => (flatten_dot_eq_trace _ _).symm.trans ((h4 ℂ Y).1 hY k),
      fun hY => k1_2 (k2 Y fun k => (flatten_dot_eq_trace _ _).trans (hY k))⟩⟩
end MixedShimura2.ParabolicLieAlgebraBounds
