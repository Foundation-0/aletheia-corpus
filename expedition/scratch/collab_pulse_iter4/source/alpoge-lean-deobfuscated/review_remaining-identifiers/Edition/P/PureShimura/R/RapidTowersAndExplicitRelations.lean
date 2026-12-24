/- Reading edition
Constructs rapidly growing integer towers with polynomial bounds and proves monotonicity,
scaling, and composition rules for explicit relations, uniform basis bounds, scalar
embeddings, and Wronskian holomorphy on charts.
-/

import P.PureShimura.R.RationalActionAndHeckeSetLemmas
import P.PureShimura.D.DenominatorBoundCalculus
import P.PureShimura.A.AutomorphicFormsAndChartDerivations
import P.PureShimura.G.GeneratingSectionsAndDimension
import P.PureShimura.A.AutomorphismComponentClosedness
set_option autoImplicit false
noncomputable section

namespace PureShimura2.ModelValuationsAndHeights.T
open Matrix PureShimura2.AlgebraicIdempotentExists.Q PureShimura2.ModelValuationsAndHeights.K
open W (reindexRat realSquareMatrix AdmissibleExtension isIrreducibleDatum IntegralBoundedRelation IsBoundedAlgebraic HasBoundedRepresentative ExplicitAbc CoordinateRankEmbedding HolomorphicGrowth SubFamily ExponentVector hasBoundedDenominator boundedIntegralGeneratorData logBalancedWordCount)
open SubdataAndModularForms (HasCompatibleGaloisLift Span neatCompatibleMonoid)
open ModularFunctionBounds.GaloisTransferData (denomBound_mono denomBound_mul mono27)
open W.BoundedIntegralClosure (bounded_integrality_closure)

def ReducedFourVertexData (C : ℕ) (s : ℕ → ℕ) : Prop := ∀ i j, i < j → (6 * s i + 2) ^ (C + 6) ≤ s j
def iteratedBound4 (C Y : ℕ) : ℕ → ℕ
  | 0 => Y
  | k + 1 => (6 * iteratedBound4 C Y k + 2) ^ (C + 6)
section
variable {C C' Y a c : ℕ} {s s' : ℕ → ℕ}
theorem ReducedFourVertexData.p (q : ReducedFourVertexData C s) (i j : ℕ) (ha : a ≤ 6 * s i + 2) (hc : c ≤ C + 6 := by omega) (h : i < j := by omega) : a ^ c ≤ s j :=
  ((Nat.pow_le_pow_left ha c).trans (Nat.pow_le_pow_right (by omega) hc)).trans (q i j h)
theorem ReducedFourVertexData.mulVec_mulVec_cancel2 (q : ReducedFourVertexData C s) (i j : ℕ) (h : i < j := by omega) : 6 * s i + 2 ≤ s j := (pow_one _).symm.trans_le (q.p i j le_rfl)
theorem ReducedFourVertexData.m (q : ReducedFourVertexData C s) (i j : ℕ) {b : ℕ} (ha : a ≤ 6 * s i + 2) (hb : b ≤ 6 * s i + 2) (h : i < j := by omega) : a * b ≤ s j :=
  ((Nat.mul_le_mul ha hb).trans_eq (sq _).symm).trans (q.p i j le_rfl)
theorem ReducedFourVertexData.down2 (q : ReducedFourVertexData C s) (h : C' ≤ C := by omega) : ReducedFourVertexData C' s := fun i j _ => q.p i j le_rfl
theorem ReducedFourVertexData.shift2 (q : ReducedFourVertexData C s) (a : ℕ) : ReducedFourVertexData C fun k => s (a + k) := fun _ _ h => q _ _ (by omega)
theorem ReducedFourVertexData.mono31 (q : ReducedFourVertexData C s) (q' : ReducedFourVertexData C s') (l : ∀ k, s k ≤ s' k) (a b : ℕ) (h : a ≤ b := by omega) :
    ReducedFourVertexData C fun k => if k < 6 then s (a + k) else s' (b + k) := fun i j m => by
  beta_reduce
  split_ifs
  exacts [q _ _ (by omega), (q _ _ (by omega)).trans (l _), by omega, q' _ _ (by omega)]
theorem iterated_tower_rapid : ReducedFourVertexData C (iteratedBound4 C Y) := fun _ _ h => monotone_nat_of_le_succ (f := iteratedBound4 C Y) (fun k =>
  le_trans (by omega) (Nat.le_self_pow (n := C + 6) (by omega) (6 * iteratedBound4 C Y k + 2))) (Nat.succ_le_of_lt h)
theorem ReducedFourVertexData.upperTail (q : ReducedFourVertexData C s) (h : Y ≤ s 0) : ∀ k, iteratedBound4 C Y k ≤ s k
  | 0 => h
  | k + 1 => q.p k (k + 1) (by have := q.upperTail h k; omega) le_rfl
theorem iterated_tower_polynomial_bound (C a k : ℕ) : ∃ c : ℕ, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (iteratedBound4 C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, fun X L l => le_trans (by
      rw [iteratedBound4]; push_cast; linarith [Nat.ceil_lt_add_one l]) (succ_mul_add_pow_le_pow (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (nat_add_one_le_pow t 7) (zero_le_one.trans u)
    rw [iteratedBound4, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end

section
variable {A κ κ' IndexC : Type} [Fintype κ] [Fintype κ'] [Fintype IndexC] {X : Set A} {B B' : ℝ} {d d' : ℂ} {w w' v v' : ℕ}
  {a : A → κ → ℂ} {b : A → κ' → ℂ} {c : A → IndexC → ℂ}
theorem span_products_mul_bounded {f : A → ℂ} (h : IntegralBoundedRelation X B w f b) (z : IsBoundedAlgebraic B' d) : IntegralBoundedRelation X (B + B') w (fun x => d * f x) b :=
  (bounded_integrality_closure _ _ κ' _ _ B' _ 1 _ _ 0 one_pos h).2.2.2.1 d z
theorem explicit_relation_mul_bounded (h : ExplicitAbc X B d w w' a b) (z : IsBoundedAlgebraic B' d') {B'' : ℝ} (l : B + B' ≤ B'') : ExplicitAbc X B'' (d' * d) w w' a b :=
  ⟨fun i => mono37 (span_products_mul_bounded (h.1 i) z) l fun _ _ => mul_assoc _ _ _, fun i => mono37 (span_products_mul_bounded (h.2 i) z) l fun _ _ => mul_assoc _ _ _⟩
theorem explicit_relation_mono (h : ExplicitAbc X B d w w' a b) (l : B ≤ B') : ExplicitAbc X B' d w w' a b :=
  ⟨fun i => mono37 (h.1 i) l fun _ _ => rfl, fun i => mono37 (h.2 i) l fun _ _ => rfl⟩
theorem pow_scale (h : ExplicitAbc X B d w w' a b) (v0 : 0 < v) : ExplicitAbc X (v * B) (d ^ v) (w * v) (w' * v) a b :=
  ⟨fun i => mono37 (bounded_integrality_closure _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.1 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul],
    fun i => mono37 (bounded_integrality_closure _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.2 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul]⟩
theorem explicit_relation_smul (h : ExplicitAbc X B d w w' a b) {σ τ : A → ℂ} (e : ∀ x, σ x ^ w = τ x ^ w') :
    ExplicitAbc X B d w w' (fun x => σ x • a x) fun x => τ x • b x :=
  ⟨fun i => mono37 ((bounded_integrality_closure _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.1 i)).2.2.2.2 τ) le_rfl fun x _ => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm], fun i => mono37
    ((bounded_integrality_closure _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.2 i)).2.2.2.2 σ) le_rfl fun x _ => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm]⟩
theorem cellsFromWires {f : A → ℂ} (h : IntegralBoundedRelation X B w' (fun x => d * f x ^ w) b) (h' : ∀ i, IntegralBoundedRelation X B v' (fun x => d' * b x i ^ v) c) (z : IsBoundedAlgebraic B d)
    (z' : IsBoundedAlgebraic B d') (v0 : 0 < v) (v1 : 0 < v') : IntegralBoundedRelation X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (w' * v')
      (fun x => d ^ (v + v') * d' ^ (w + w') * f x ^ (w * v)) c :=
  mono37 (span_products_mul_bounded (spanProducts_power_compose (ρ := 1) (d := d') h (fun i => mono37 (h' i) le_rfl fun _ _ => by simp only [one_smul]) v0 v1)
    (W.CramerKernelSpan.mul (W.CramerKernelSpan.pow z v') (W.CramerKernelSpan.pow z' w))) (le_of_eq (by push_cast; ring)) fun _ _ => by ring
theorem explicit_relation_trans (h : ExplicitAbc X B d w w' a b) (h' : ExplicitAbc X B d' v v' b c) (z : IsBoundedAlgebraic B d) (z' : IsBoundedAlgebraic B d') (w0 : 0 < w) (hWidthBound : 0 < w')
    (v0 : 0 < v) (v1 : 0 < v') :
    ExplicitAbc X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (d ^ (v + v') * d' ^ (w + w')) (w * v) (w' * v') a c :=
  ⟨fun i => cellsFromWires (h.1 i) h'.1 z z' v0 v1, fun i => mul_comm v w ▸ mono37 (cellsFromWires (h'.2 i) h.2 z' z hWidthBound w0)
    (le_of_eq (by push_cast; ring)) fun _ _ => by ring⟩
theorem uniform_basis_bound_of_explicit (h : ExplicitAbc X B d w w' a b) (d0 : d ≠ 0) (w0 : 0 < w) (hCombinedBoundNonneg : 0 ≤ B + w' * B') {x : A} (m : x ∈ X) (p : HasBoundedRepresentative B' (b x)) :
    HasBoundedRepresentative (B + w' * B') (a x) := by
  obtain ⟨n, s, s0, p⟩ := p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w' * d) w0
  refine ⟨fun o => ?_, t, ne_zero_pow w0.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ s0) d0)), fun i => isBoundedAlgebraic_root w0 hCombinedBoundNonneg (by
    rw [mul_pow, e, mul_assoc]; exact isBoundedAlgebraic_mul_of_le (le_of_mem_set (h.1 i) m) p)⟩
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have := (le_of_mem_set (h.2 i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : κ → ℂ) = 0 from rfl, norm_zero, zero_pow w0.ne', mul_zero] at this
  exact mul_ne_zero d0 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
omit [Fintype κ]
theorem uniform_basis_bound_of_smul {z : κ → ℂ} (h : HasBoundedRepresentative B (d • z)) : HasBoundedRepresentative B z := let ⟨n, s, s0, p⟩ := h
  ⟨right_ne_zero_of_smul n, s * d, mul_ne_zero s0 (left_ne_zero_of_smul n), fun i => by rw [mul_assoc]; exact p i⟩
theorem uniform_basis_bound_smul {z : κ → ℂ} (h : HasBoundedRepresentative B z) (d0 : d ≠ 0) : HasBoundedRepresentative B (d • z) := uniform_basis_bound_of_smul (d := d⁻¹) (by rwa [inv_smul_smul₀ d0])
end

variable {D₀ D E : Datum2} {t : Fin 2 → SquareMatrix D.n ℚ} {M M' B B' K K' N N' X X' w r : ℕ} {P P' : Vec2 D.n ℝ → Prop} {z : Vec2 D.n ℝ → Fin r → ℂ}
theorem scalar_embedding_comp {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {p : Matrix (Fin E.n) (Fin D.n) ℚ} (s : isIrreducibleDatum D) (a : AdmissibleExtension D₀ D ι N X)
    (b : AdmissibleExtension D E p N' X') : AdmissibleExtension D₀ E (p * ι) (N' * N) X' := by
  refine ⟨denomBound_mul b.1 a.1, ((rank_mul_le_right _ _).trans_eq a.2.1).antisymm ?_, fun x => by
    rw [Matrix.mul_assoc, a.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => reindexRat_mul p ι y ▸ b.2.2.2.1 _ (a.2.2.2.1 y m), b.2.2.2.2.1, fun v _ => ModularFunctionBounds.GaloisTransferData.gen b (fun ω o x =>
      (Submodule.mem_comap (f := ω.mulVecLin ∘ₗ p.mulVecLin)).1 (ModularFunctionBounds.GaloisTransferData.gen a (fun ω' o' x => Submodule.mem_comap.2 ?_) x)) v⟩
  · have := p.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range p.mulVecLin) = D.n from b.2.1, Module.finrank_fin_fun, add_eq_left,
      Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at this
    refine a.2.1.symm.trans_le ?_
    rw [rank, rank, mulVecLin_mul, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ this _).finrank_eq.le
  · obtain ⟨ω₁, o₁, e⟩ := ModularFunctionBounds.GaloisTransferData.exists_centralizer_transport s b o'
    refine Submodule.subset_span ⟨ω * ω₁, x, fun u => by rw [mul_assoc, o₁ u, ← mul_assoc, o u, mul_assoc], ?_⟩
    show ω *ᵥ p *ᵥ ω' *ᵥ ι *ᵥ x = _
    rw [mulVec_mulVec _ p, e]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
theorem scalar_embedding_of_basis_change {α : SquareMatrix D.n ℚ} (h : D.EquivariantBasisChanges D α) (d : hasBoundedDenominator N α) (k : |(killingMatrix2 D.L ℤ).det| ≤ X) : AdmissibleExtension D D α N X :=
  let ⟨_, p, _, e⟩ := d; ⟨d, h.1, h.2.2.1, h.2.2.2, k, (hom_bound_of_den_dvd h p e).2.2.2.2.2⟩
theorem den_mul_dvd_mul {a b c : ℕ} {α : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ} (p : 0 < N) (p' : 0 < N')
    (h : ∀ i j, (α i j).den ∣ N) (h' : ∀ i j, (β i j).den ∣ N') (i j) : ((α * β) i j).den ∣ N * N' := (den_dvd_iff_mul_mem_range (mul_pos p p')).2 (by
  rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
  exact sum_mem fun l _ => mul_mul_mul_comm (N : ℚ) _ _ _ ▸ mul_mem ((den_dvd_iff_mul_mem_range p).1 (h i l)) ((den_dvd_iff_mul_mem_range p').1 (h' l j)))
theorem mul_of_self {η : Matrix (Fin D.n) (Fin E.n) ℚ} {a : SquareMatrix E.n ℚ} (h : E.EquivariantBasisChanges D η) (i : E.EquivariantBasisChanges E a) : E.EquivariantBasisChanges D (η * a) :=
  ⟨(rank_mul_eq_left_of_isUnit_det a η (Z.logT.isUnit_det_of_basisChange i)).trans h.1, h.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, h.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => (congrArg (· ∈ D.X) (reindexRat_mul η a y)).mpr (h.2.2.2 _ (i.2.2.2 y m))⟩

def On2 (D : Datum2) (t : Fin 2 → SquareMatrix D.n ℚ) (B : ℕ) (y : Vec2 D.n ℝ) : Prop := ∃ l, HasCompatibleGaloisLift D B (t 0) l ∧ reindexRat l y = y ∧ SubFamily D B y
theorem On2.mono {y} (h : On2 D t B y) (l : B ≤ B') : On2 D t B' y :=
  h.imp fun _ a => ⟨a.1.imp fun _ b => ⟨⟨b.1.1, b.1.2.1, denomBound_mono b.1.2.2 l⟩, b.2⟩, a.2.1, mono27 a.2.2 l⟩
theorem On2.modularAction {y a} (h : On2 D t B y) (i : neatCompatibleMonoid D N a) (k : |(killingMatrix2 D.L ℤ).det| ≤ X) (l : N * B ≤ B') (l' : B * (X * N) ^ 2 * N ≤ B') :
    On2 D t B' (reindexRat a y) := by
  obtain ⟨f, ⟨α, b, e⟩, e', s⟩ := h
  have u := Z.logT.isUnit_det_of_basisChange i.1
  exact ⟨a * f * a⁻¹, ⟨a * α, ⟨ModularFunctionBounds.GaloisTransferData.basisChange_mul i.1 b.1, (congrArg (· ∈ W.FrameworkConditions D) (show realSquareMatrix (a * α) = realSquareMatrix a * realSquareMatrix α from
    Matrix.map_mul (f := Rat.castHom ℝ))).mpr (((SubdataAndModularForms.A.fourPermutations D).2.2.1 _ i.2.1).2.2 _ b.2.1), denomBound_mono (denomBound_mul i.2.2 b.2.2) l⟩, by
      rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, e, mul_assoc]⟩, by
    rw [← reindexRat_mul, nonsing_inv_mul_cancel_right _ _ u, reindexRat_mul, e'],
    mono27 (ModularFunctionBounds.GaloisTransferData.subFamily_transport i.1 i.2.2 (ModularFunctionBounds.GaloisTransferData.denomBound_inv i.1 k i.2.2) s) l'⟩
def SizeAtMost2 (D : Datum2) (t : Fin 2 → SquareMatrix D.n ℚ) (M B K : ℕ) (P : Vec2 D.n ℝ → Prop) : Prop :=
  ∃ k ≤ K, ∃ v, D.IsAutomorphicForm M k v ∧ (∃ y ∈ D.X, v y ≠ 0) ∧ ∀ y, On2 D t B y → v y ≠ 0 → P y
theorem SizeAtMost2.imp_of_const (h : SizeAtMost2 D t M B K P) (d : M ∣ M') (l : B' ≤ B) (l' : K ≤ K') (i : ∀ y ∈ D.X, P y → P' y) : SizeAtMost2 D t M' B' K' P' :=
  let ⟨k, a, v, b⟩ := h
  ⟨k, a.trans l', v, homogeneous_of_dvd_level b.1 d, b.2.1, fun y o n => i y o.choose_spec.2.2.1.1 (b.2.2 y (o.mono l) n)⟩
theorem eq_zero_of_eventually_zero_convex (monoElt : ModelChartReductionBridge) {f g : Vec2 D.n ℝ → ℂ} (h : D.IsHolomorphicAtIdentity f) (h' : D.IsHolomorphicAtIdentity g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, f y * g y = 0) :
    ∀ y ∈ D.X, f y = 0 := let ⟨_, b⟩ := (monoElt D).1; let ⟨_, c⟩ := ex monoElt b; let ⟨y, m, n⟩ := n
  (c.eq_zero_of_eventually_zero_convex h h' e).resolve_right fun o => n (o y m)
theorem SizeAtMost2.conj2 (monoElt : ModelChartReductionBridge) (h : SizeAtMost2 D t M B K P) (h' : SizeAtMost2 D t M B K' P') : SizeAtMost2 D t M B (K + K') fun y => P y ∧ P' y := by
  obtain ⟨k, l, v, f, ⟨y, m, n⟩, p⟩ := h
  obtain ⟨k', l', v', f', n', p'⟩ := h'
  refine ⟨_, add_le_add l l', _, homogeneous_mul f f', ?_, fun y o n => ⟨p y o (left_ne_zero_of_mul n), p' y o (right_ne_zero_of_mul n)⟩⟩
  by_contra! o
  exact n (eq_zero_of_eventually_zero_convex monoElt f.1.1 f'.1.1 n' o y m)
def IntegralBasisChange (D : Datum2) (M w : ℕ) {r : ℕ} (z : Vec2 D.n ℝ → Fin r → ℂ) : Prop :=
  LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.IsAutomorphicForm M w) z
theorem IntegralBasisChange.iff (h : IntegralBasisChange D M w z) (f) : D.IsAutomorphicForm M w f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y :=
  ⟨h.2.2 f, fun ⟨a, e⟩ => homogeneous_congr (homogeneous_sum2 Finset.univ fun i _ => homogeneous_const_mul (a i) (h.2.1 i)) e⟩
theorem holomorphic_growth_mono {S} (h : HolomorphicGrowth D M K S) (l : K' ≤ K) : HolomorphicGrowth D M K' S := ⟨h.1, fun k q => h.2 k (q.trans l)⟩
theorem log_balanced_count_mono {β lam} {H H' : ℝ} (h : logBalancedWordCount D M w z β lam K H) (l : K' ≤ K) (l' : H ≤ H') : logBalancedWordCount D M w z β lam K' H' :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ a => ⟨holomorphic_growth_mono a.1 l, fun y m => (a.2 y m).imp fun _ b =>
    ⟨b.1, fun i => W.CramerKernelSpan.mono (b.2.1 i) l', fun J => W.CramerKernelSpan.mono (b.2.2 J) l'⟩⟩⟩
open MvPolynomial W in
theorem wronskian_holomorphic_of_chart {β cd} (c : complementDigitSum D β cd) {s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ} (h : ∀ j, D.IsHolomorphicAtIdentity (s · j)) : D.IsHolomorphicAtIdentity (directionalJetDet D β s) := by
  have : directionalJetDet D β s = ∑ τ : Equiv.Perm (Fin (domainComplexDimension D + 1)), ((Equiv.Perm.sign τ : ℤ) : _ → ℂ) *
      ∏ i, (Fin.cons (s · (τ i)) fun a => directionalDeriv D (β a) (s · (τ i)) : Fin (domainComplexDimension D + 1) → _ → ℂ) i := funext fun y => by
    rw [directionalJetDet, det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun i _ => ?_)
    cases i using Fin.cases <;> rfl
  rw [this]
  refine (holomorphicAtIdentitySubalgebra D).sum_mem fun τ _ => (holomorphicAtIdentitySubalgebra D).mul_mem (intCast_mem _ _) ((holomorphicAtIdentitySubalgebra D).prod_mem fun i _ => ?_)
  cases i using Fin.cases
  exacts [h _, c.holomorphic_derivation (h _) _]
open MvPolynomial W in
theorem induced_by_period_of_wronskian_ne_zero {β cd y} (c : complementDigitSum D β cd) {s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ} (h : ∀ j, D.IsHolomorphicAtIdentity (s · j)) (hy : y ∈ D.X) (h0 : directionalJetDet D β s y ≠ 0) : IsNondegenerate2 D.X s := by
  intro n
  induction n with
  | zero =>
    intro P hP e
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)] at e ⊢
    rw [← eval_C (f := s y) (P.coeff 0), e y hy, map_zero]
  | succ n ih =>
    intro P hP e
    have h1 : ∀ j, pderiv j P = 0 := fun j => ih _ hP.pderiv ((c.eq_zero_of_eventually_zero_convex (wronskian_holomorphic_of_chart c h) (analytic_eval (RingHom.id ℂ) h _) fun x hx => by
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun hw => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hw
        (v := fun j => eval (s x) (pderiv j P)) (funext fun a => ?_)) j)
      cases a using Fin.cases with
      | zero => simpa [vecMul, dotProduct, e x hx, mul_comm] using congrArg (eval (s x)) hP.sum_X_mul_pderiv
      | succ a => exact (c.derivation_eval_poly h P hx a).symm.trans ((c.derivation_congr e hx a).trans (deriv_const _ _))).resolve_left
        fun e => h0 (e y hy))
    have h2 := hP.sum_X_mul_pderiv
    simp only [h1, mul_zero, Finset.sum_const_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left n.succ_ne_zero
theorem exists_independent_coordinate_subset (monoElt : ModelChartReductionBridge) {Δ} (h : CoordinateRankEmbedding D M w z Δ) : ∃ I : Fin (W.domainComplexDimension D + 1) → _, W.IsNondegenerate2 D.X fun y => z y ∘ I :=
  let ⟨β, b⟩ := (monoElt D).1; let ⟨_, c⟩ := ex monoElt b
  (h.theta_tangent_eq_zero_of_proportional β b _ EntrywiseAnalyticAt.P.base_point_mem_domain).imp fun I n => induced_by_period_of_wronskian_ne_zero c (fun j => (h.coordForm (I j)).1.1) EntrywiseAnalyticAt.P.base_point_mem_domain n

end PureShimura2.ModelValuationsAndHeights.T
