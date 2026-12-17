/- Reading edition
Defines nonarchimedean off-diagonal smallness conditions for representations under
projections, restricts local data to stabilizing groups, and proves two descriptions of
admissible value pairs are equivalent using kernels of matrices.
-/

import P.PureShimura.U.UltraproductLieValuationTransfer

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LocalizedEtaleBounds
open PureShimura2 PureShimura2.BinaryPolynomial2 PureShimura2.BinaryPolynomial2.W Matrix Module PureShimura2.L
open PureShimura2.Lie (Sub monoElt)

variable {n c₀ : ℕ} {L : LieLattice2 n} {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {O : ValuationSubring K} {β c y : K} {U : Condition n K}
def offDiagonalScaled (d : Loc L ι c₀ O β U) : Prop := ∀ c (h : c ≠ 0) (E : Matrix ι ι K), IsIntegralMatrix2 O E → E * E = E → ∀ g : ι → d.Γ,
  (∀ γ : d.Γ, ∃ j, (1 - E) * ((g j)⁻¹ * γ).1.2.1 * E ∈ scaleChain O h ∧ (1 - E) * (γ⁻¹ * g j).1.2.1 * E ∈ scaleChain O h) →
    ∀ x ∈ U, IsIntegralMatrix2 O (d.ρ x) → (1 - E) * β • d.ρ x * E ∈ scaleChain O h
theorem offDiagonalScaled.up {d : Loc L ι c₀ O β U} (s : offDiagonalScaled d) (m : c ∈ O) : offDiagonalScaled (up d m) := fun t h E i e g a x p q => by
  rw [mul_smul, mul_smul_comm, smul_mul_assoc]
  exact Submodule.smul_mem _ (⟨c, m⟩ : O) (s t h E i e g a x p q)
section
variable (O U) (V : Condition n K) (ρ : Vec2 n K →ₗ[K] Matrix ι ι K)
def FrameworkConditions (g : SquareMatrix n K) (h : Matrix ι ι K) : Prop := IsIntegralMatrix2 O g ∧ IsIntegralMatrix2 O h ∧ ∀ x ∈ U, g *ᵥ x ∈ U ∧ (x ∈ V → g *ᵥ x ∈ V) ∧
  h * ρ x = ρ (g *ᵥ x) * h
def HasCompatibleInversePair (h h' : Matrix ι ι K) : Prop := h * h' = 1 ∧ ∃ g g', g * g' = 1 ∧ FrameworkConditions O U V ρ g h ∧ FrameworkConditions O U V ρ g' h'
def EntrywiseValuationLt (c : K) (A : Matrix ι ι K) : Prop := ∀ i j, O.valuation (A i j) < O.valuation c
def offDiagonalSmallCondition (β : K) : Prop := ∀ c ≠ 0, ∀ E : Matrix ι ι K, IsIntegralMatrix2 O E → E * E = E → ∀ s s' : ι → Matrix ι ι K,
  (∀ j, HasCompatibleInversePair O U V ρ (s j) (s' j)) → (∀ h h', HasCompatibleInversePair O U V ρ h h' → ∃ j, EntrywiseValuationLt O c ((1 - E) * (s' j * h) * E) ∧
    EntrywiseValuationLt O c ((1 - E) * (h' * s j) * E)) → ∀ x ∈ U, IsIntegralMatrix2 O (ρ x) → EntrywiseValuationLt O c ((1 - E) * β • ρ x * E)
variable {O U V ρ}
theorem FrameworkConditions.mul {g g' h h'} (p : FrameworkConditions O U V ρ g h) (q : FrameworkConditions O U V ρ g' h') : FrameworkConditions O U V ρ (g * g') (h * h') :=
  ⟨O.toSubring.matrix.mul_mem p.1 q.1, O.toSubring.matrix.mul_mem p.2.1 q.2.1, fun x m => by
    obtain ⟨a, b, e⟩ := q.2.2 x m
    obtain ⟨a', b', e'⟩ := p.2.2 _ a
    rw [← mulVec_mulVec]
    exact ⟨a', b' ∘ b, by rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩⟩
theorem FrameworkConditions.one2 : FrameworkConditions O U V ρ 1 1 := ⟨one_mem O.toSubring.matrix, one_mem O.toSubring.matrix, fun x m => by simp [m]⟩
end
def withFullCompatibleGroup (d : Loc L ι c₀ O β U) : Loc L ι c₀ O β U :=
  { d with
    Γ := { carrier := {γ | FrameworkConditions O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.1 γ.2.1 ∧ FrameworkConditions O U (d.𝔰 ⊔ d.𝔢) d.ρ γ⁻¹.1.1 γ⁻¹.2.1}
           mul_mem' := fun p q => ⟨p.1.mul q.1, q.2.mul p.2⟩
           one_mem' := ⟨FrameworkConditions.one2, FrameworkConditions.one2⟩
           inv_mem' := fun p => ⟨p.2, p.1⟩ }
    grp := fun _ h => h.1 }
theorem rowSpans_restrict {d : Loc L ι c₀ O β U} (s : d.SpannedByBounded) : (withFullCompatibleGroup d).SpannedByBounded := fun Γ _ a b ⟨π, hPiSpec, e⟩ x p q =>
  have l : d.Γ ≤ (withFullCompatibleGroup d).Γ := fun γ m => ⟨d.grp γ m, d.grp _ (inv_mem m)⟩
  Submodule.span_mono (Set.image_mono inf_le_left) (s (Γ ⊓ d.Γ) inf_le_right
    ((Subgroup.inf_relIndex_right _ _).trans_ne fun z => a (Subgroup.relIndex_eq_zero_of_le_right l z))
    ((Subgroup.inf_relIndex_right _ _).trans_le ((Subgroup.relIndex_le_of_le_right l a).trans b))
    ⟨π, hPiSpec, fun γ m u => ⟨e γ (l m) u, m⟩⟩ x p q)
theorem full_group_condition_iff (d : Loc L ι c₀ O β U) : offDiagonalScaled (withFullCompatibleGroup d) ↔ offDiagonalSmallCondition O U (d.𝔰 ⊔ d.𝔢) d.ρ β := by
  have k : ∀ γ : (withFullCompatibleGroup d).Γ, HasCompatibleInversePair O U (d.𝔰 ⊔ d.𝔢) d.ρ γ.1.2.1 γ⁻¹.1.2.1 := fun γ => ⟨γ.1.2.mul_inv, _, _, γ.1.1.mul_inv, γ.2⟩
  have k' : ∀ h h', HasCompatibleInversePair O U (d.𝔰 ⊔ d.𝔢) d.ρ h h' → ∃ γ : (withFullCompatibleGroup d).Γ, γ.1.2.1 = h ∧ γ⁻¹.1.2.1 = h' := fun h h' ⟨e, g, g', e', p⟩ =>
    ⟨⟨(⟨g, g', e', mul_eq_one_comm.1 e'⟩, ⟨h, h', e, mul_eq_one_comm.1 e⟩), p⟩, rfl, rfl⟩
  refine ⟨fun s c h E i e u u' p a => ?_, fun s c h E i e g a => s c h E i e _ _ (fun j => k (g j)) fun u u' p => ?_⟩
  · choose g g1 g2 using fun j => k' _ _ (p j)
    obtain rfl := funext g1
    obtain rfl := funext g2
    exact s c h E i e g fun γ => a _ _ (k γ)
  · obtain ⟨γ, rfl, rfl⟩ := k' _ _ p
    exact a γ
def tensor2 (A : SquareMatrix n K) : Condition n K := LinearMap.ker A.mulVecLin
theorem kernelSubspace_surjective : Function.Surjective (tensor2 : SquareMatrix n K → _) := fun V => by
  obtain ⟨f, h⟩ := LinearMap.exists_extend (LinearMap.id (R := K) (M := V))
  refine ⟨LinearMap.toMatrix' (LinearMap.id - V.subtype ∘ₗ f), Submodule.ext fun x => ?_⟩
  rw [tensor2, LinearMap.mem_ker, mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  exact sub_eq_zero.trans ⟨fun e => Set.mem_of_eq_of_mem e (f x).2, fun m => (congrArg Subtype.val (LinearMap.congr_fun h ⟨x, m⟩)).symm⟩
variable (L c₀ O β y U) in
def LocalRepresentationConditions (Z 𝔢 𝔰 𝔱 : Condition n K) (e : Fin n → SquareMatrix n K) (ρ : Vec2 n K →ₗ[K] Matrix ι ι K) (f : Fin n → Vec2 n K) : Prop :=
  (IsNondegenerateSubalgebra L 𝔢 ∧ IsNondegenerateSubalgebra L U ∧ IsNondegenerateSubalgebra L 𝔰 ∧ ∀ x ∈ 𝔰, x ∈ 𝔢 ⊔ U) ∧ ((∀ a ∈ Z, Intertwining2 L a (Z ⊔ 𝔢 ⊔ U)) ∧ ∀ a ∈ 𝔢, Intertwining2 L a U) ∧
  ((∀ i, f i ∈ Z ∧ ∀ χ, ∃ m : Finset.Icc (-c₀ : ℤ) c₀, ad L K (f i) * e χ = (m.1 : K) • e χ) ∧
    ∀ x ∈ Z, ∃ a : Fin n → K, ∑ i, a i • f i = x) ∧ (∀ a, Intertwining2 L a (Z ⊔ 𝔢 ⊔ 𝔰) → Intertwining2 L a U) ∧
  (((∀ χ, e χ * e χ = e χ) ∧ (∀ χ ψ, χ ≠ ψ → e χ * e ψ = 0) ∧ ∑ χ, e χ = 1) ∧ (∀ χ, IsIntegralMatrix2 O (β • e χ)) ∧ (∀ x ∈ 𝔱, x ∈ 𝔰) ∧
    (∀ x ∈ 𝔰, Intertwining2 L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ Z, ∃ a : Fin n → K, ∑ i, a i • e i = ad L K s) ∧ (β ∈ O ∧ DualityCondition L O β 𝔢) ∧
  ((∀ x ∈ U, ∀ z ∈ U, ρ x = ρ z → x = z) ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (monoElt L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧
    (Support2 O x → IsIntegralMatrix2 O (β • ρ x)) ∧ ((∀ a ∈ U, IsIntegralMatrix2 O (ρ a) → (ρ x * ρ a).trace ∈ O) → IsIntegralMatrix2 O (β • ρ x))) ∧
  offDiagonalSmallCondition O U (𝔰 ⊔ 𝔢) ρ β ∧ ∃ x ∈ U, (∀ a ∈ U, Support2 O a → x ⬝ᵥ killingMatrix2 L K *ᵥ a ∈ O) ∧ ∃ i, y = x i
variable (L ι c₀ O) in
def HasLocalRepresentationWitness (p : K × K) : Prop := ∃ (u z e s t : SquareMatrix n K) (ε : Fin n → SquareMatrix n K) (r : Fin n → Matrix ι ι K) (f : Fin n → Vec2 n K),
  LocalRepresentationConditions c₀ L O p.1 p.2 (tensor2 u) (tensor2 z) (tensor2 e) (tensor2 s) (tensor2 t) ε (Fintype.linearCombination K r) f
variable (L ι c₀ O) in
def constrainedValue (p : K × K) : Prop := ∃ (U : Condition n K) (d : Loc L ι c₀ O p.1 U), offDiagonalScaled (withFullCompatibleGroup d) ∧
  ∃ x ∈ U, (∀ a ∈ U, Support2 O a → x ⬝ᵥ killingMatrix2 L K *ᵥ a ∈ O) ∧ ∃ i, p.2 = x i
open Polynomial in
theorem aeval_mul_of_eigen {A E : SquareMatrix n K} {t : K} (h : A * E = t • E) (p : ℤ[X]) : aeval A p * E = aeval t p • E := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, ← Algebra.smul_def, algebraMap_smul]
  | add p q a b => rw [map_add, map_add, add_mul, add_smul, a, b]
  | monomial k a b => rw [pow_succ, ← mul_assoc, map_mul _ _ X, map_mul _ _ X, aeval_X, aeval_X, mul_assoc, h, mul_smul_comm, b,
      smul_smul, mul_comm]
theorem adjustedDegree_iff_constrainedValue [CharZero K] {p : K × K} : HasLocalRepresentationWitness c₀ L ι O p ↔ constrainedValue c₀ L ι O p := by
  have pr : ∀ t : K, Polynomial.aeval t (∏ i ∈ Finset.Icc (-c₀ : ℤ) c₀, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0 ↔
      ∃ m : Finset.Icc (-c₀ : ℤ) c₀, t = m.1 := fun t => by simp [Finset.prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨u, z, e, s, t, ε, r, f, a1, a2, ⟨a3, hAuxBound⟩, hMulLeftLe, ⟨ack_iterate_bound, hGen15, a7, hIndep65, hSpan28⟩, b1, b2, hMem83, hEq39⟩
    refine ⟨_, ⟨tensor2 z, tensor2 e, tensor2 s, ε, _, ⊥, ⟨⟨semisimple_of_no_ad_square_zero a1.1, semisimple_of_no_ad_square_zero a1.2.1, semisimple_of_no_ad_square_zero a1.2.2.1, a1.2.2.2⟩, a2, fun x m => ?_, hMulLeftLe⟩,
      ⟨⟨⟨ack_iterate_bound.1, ack_iterate_bound.2.1⟩, ack_iterate_bound.2.2⟩, hGen15, _, a7, hIndep65, fun x m => (Submodule.mem_span_range_iff_exists_fun K).2 (hSpan28 x m)⟩, b1, b2,
      fun γ m => Subgroup.mem_bot.1 m ▸ FrameworkConditions.one2⟩, (full_group_condition_iff _).2 hMem83, hEq39⟩
    obtain ⟨a, rfl⟩ := hAuxBound x m
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a3 i).1, (mul_one _).symm.trans ?_⟩)
    rw [← ack_iterate_bound.2.2, Finset.mul_sum]
    exact Finset.sum_eq_zero fun χ _ => ((a3 i).2 χ).elim fun m h => by rw [aeval_mul_of_eigen h, (pr _).2 ⟨m, rfl⟩, zero_smul]
  · rintro ⟨U, d, hMem83, hEq39⟩
    rw [full_group_condition_iff] at hMem83
    obtain ⟨Z, E, S, ε, ρ, Γ, ⟨a1, a2, a3, hMulLeftLe⟩, ⟨ack_iterate_bound, hGen15, T, a7, hIndep65, hSpan28⟩, b1, b2, hFirstIndexCardBound⟩ := d
    obtain ⟨f, f1, f2⟩ := exists_fin_spanning_family2 (S := {z ∈ Z | residualTerm2 c₀ (ad L K z)}) ⟨zero_mem _, by
      rw [residualTerm2, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul]; simp [ad_zero]⟩
    obtain ⟨r, rfl⟩ : ∃ r, Fintype.linearCombination K r = ρ := ⟨fun i => ρ (Pi.single i 1), LinearMap.ext fun x => by
      simp only [Fintype.linearCombination_apply, ← map_smul, ← map_sum, ← pi_eq_sum_univ']⟩
    obtain ⟨u, rfl⟩ := kernelSubspace_surjective U
    obtain ⟨z, rfl⟩ := kernelSubspace_surjective Z
    obtain ⟨e, rfl⟩ := kernelSubspace_surjective E
    obtain ⟨s, rfl⟩ := kernelSubspace_surjective S
    obtain ⟨t, rfl⟩ := kernelSubspace_surjective T
    have hSpanCoeffs := fun x m => (Submodule.mem_span_range_iff_exists_fun K).1 (hSpan28 x m)
    refine ⟨u, z, e, s, t, ε, r, f, ⟨nondegenerate_of_semisimple a1.1, nondegenerate_of_semisimple a1.2.1, nondegenerate_of_semisimple a1.2.2.1, a1.2.2.2⟩, a2, ⟨fun i => ⟨(f1 i).1, fun χ => ?_⟩,
      fun x m => f2 x (a3 m)⟩, hMulLeftLe, ⟨⟨ack_iterate_bound.idem, ack_iterate_bound.ortho, ack_iterate_bound.complete⟩, hGen15, a7, hIndep65, hSpanCoeffs⟩, b1, b2, hMem83, hEq39⟩
    obtain ⟨a, h⟩ := hSpanCoeffs _ (Submodule.mem_sup_right (f1 i).1)
    have k : ad L K (f i) * ε χ = a χ • ε χ := by
      rw [← h, Finset.sum_mul, Finset.sum_eq_single χ (fun ψ _ o => by rw [smul_mul_assoc, ack_iterate_bound.ortho o, smul_zero]) (by simp),
        smul_mul_assoc, (ack_iterate_bound.idem χ).eq]
    obtain o | o := smul_eq_zero.1 ((aeval_mul_of_eigen k _).symm.trans ((congrArg (· * ε χ) (f1 i).2).trans (zero_mul _)))
    · obtain ⟨m, o⟩ := (pr _).1 o
      exact ⟨m, by rw [k, o]⟩
    · exact ⟨⟨0, by simp⟩, by rw [o, mul_zero, smul_zero]⟩
theorem constrainedValue.mul_by_valuation_subring_elements {u u' : K} (a : u ∈ O) (b : u' ∈ O) : constrainedValue c₀ L ι O (β, y) → constrainedValue c₀ L ι O (u * β, u' * y) :=
  fun ⟨U, d, s, x, m, h, i, e⟩ => ⟨U, up d a, s.up a, u' • x, U.smul_mem _ m, fun z p q => smul_dotProduct u' x _ ▸ mul_mem b (h z p q),
    i, congrArg (u' * ·) e⟩

end PureShimuraBounds2.LocalizedEtaleBounds
