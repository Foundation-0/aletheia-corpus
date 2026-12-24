/- Reading edition
Sets up towers of congruence subgroups acting on a domain with automorphy factors, defines
orbits and form-cut closed sets, and proves invariance, translation and irreducible
decomposition lemmas.
-/

import P.PureShimura.Z.ZeroEstimatesAndHomogeneousElimination
import P.PureShimura.D.DimensionBoundsForFunctionSpaces

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.AutomorphicTower
open MvPolynomial hiding funext
open Siegel2.F ZeroEstimates2
open HodgeDecomposition (sub2 indep_of_no_homogeneous_relation ev)

def IsHomogeneouslyIntegral2 {A ι : Type} (Z : Set A) (k : ℕ) (f : A → ℂ) (z : A → ι → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial ι ℂ), P.Monic ∧
  (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ ∀ y ∈ Z, P.eval₂ (eval (z y)) (f y) = 0
def IndependenceTransferProperty : Prop := ∀ (A ι : Type) [Fintype ι] (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) (n : ℕ) (π : A → Fin n → ℂ) (z : A → ι → ℂ)
  (v w : ℕ), IsGradedFunctionAlgebra 𝓕 → IsIntegralZeroSet 𝓕 Z → 0 < v → 0 < w → (∀ i, (π · i) ∈ 𝓕 v) → (∀ i, (z · i) ∈ 𝓕 w) → IsHomogeneouslyDense Z π →
  (∀ f ∈ 𝓕 (w * v), IsHomogeneouslyIntegral2 Z v f z) → ∃ I : Fin n → ι, IsHomogeneouslyDense Z fun y => z y ∘ I
variable {G A ι : Type} [Group G] {K H : Subgroup G}
theorem exists_coset_representatives2 (h : K.relIndex H ≠ 0) : ∃ r : Fin (K.relIndex H) → G, (∀ q, r q ∈ H) ∧ (∀ g ∈ H, ∃ q, g * (r q)⁻¹ ∈ K) ∧
    ∀ q q', r q * (r q')⁻¹ ∈ K → q = q' := by
  have e : (H ⧸ K.subgroupOf H) ≃ Fin (K.relIndex H) := Nat.equivFinOfCardPos h
  refine ⟨fun q => ((e.symm q).out : H)⁻¹, fun q => inv_mem (Subtype.mem _), fun g m => ⟨e (QuotientGroup.mk ⟨g, m⟩⁻¹), ?_⟩,
    fun q q' a => e.symm.injective (Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 (by simpa [Subgroup.mem_subgroupOf] using a)))⟩
  simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk ⟨g, m⟩⁻¹ : H ⧸ K.subgroupOf H)).symm
theorem card_le_relIndex_of_injective [Fintype ι] (h : K.relIndex H ≠ 0) (g : ι → G) (m : ∀ i, g i ∈ H) (inj : ∀ i j, g i * (g j)⁻¹ ∈ K → i = j) :
    Fintype.card ι ≤ K.relIndex H := by
  obtain ⟨r, -, b, -⟩ := exists_coset_representatives2 h
  choose q hq using fun i => b _ (m i)
  refine (Fintype.card_le_of_injective q fun i j e => inj i j ?_).trans_eq (Fintype.card_fin _)
  simpa [e, mul_assoc] using mul_mem (hq i) (inv_mem (hq j))
theorem relIndex_le_card (s : Finset G) (h : ∀ g ∈ H, ∃ t ∈ s, g * t⁻¹ ∈ K) : K.relIndex H ≠ 0 ∧ K.relIndex H ≤ s.card := by
  choose t a b using fun q : H ⧸ K.subgroupOf H => h _ (inv_mem q.out.2)
  have i : Function.Injective fun q => (⟨t q, a q⟩ : s) := fun q q' e => Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 (by
    simpa [Subgroup.mem_subgroupOf, show t q = t q' from congrArg Subtype.val e, mul_assoc] using mul_mem (b q) (inv_mem (b q'))))
  haveI := Finite.of_injective _ i
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ i).trans_eq (by simp)⟩
theorem exists_homogenization5 {n : ℕ} (R : MvPolynomial (Fin n) ℂ) : ∃ N, ∃ P : MvPolynomial (Fin (n + 1)) ℂ, P.IsHomogeneous N ∧
    ∀ x, x 0 ≠ 0 → eval x P = x 0 ^ N * eval (fun i => x i.succ / x 0) R := by
  induction R using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, isHomogeneous_C _ _, by simp⟩
  | add p q a b =>
    obtain ⟨N, P, a, a'⟩ := a
    obtain ⟨M, Q, b, b'⟩ := b
    exact ⟨N + M, P * X 0 ^ M + X 0 ^ N * Q, (a.mul (isHomogeneous_X_pow _ _)).add ((isHomogeneous_X_pow _ _).mul b), fun x h => by
      simp only [map_add, map_mul, map_pow, eval_X, a' x h, b' x h]; ring⟩
  | mul_X p i a =>
    obtain ⟨N, P, a, a'⟩ := a
    exact ⟨N + 1, P * X i.succ, a.mul (isHomogeneous_X _ _), fun x h => by simp only [map_mul, eval_X, a' x h]; field_simp; ring⟩
theorem le_dim_iff_exists_indep (k1_2 : AdjointPairs) (k2 : OperatorAnticommutators) (tensor2 : ModelDimensionFormula) {κ : Type} [Fintype κ] {Ω W : Set A} {θ : A → κ → ℂ} {𝒯} (M : ImportedModel Ω θ 𝒯)
    (h : Subvariety2 Ω (coordForm θ) W) (n : ℕ) : n ≤ dim Ω (coordForm θ) W ↔ ∃ I : Fin (n + 1) → κ, IsHomogeneouslyDense W fun y => θ y ∘ I := by
  have e := fun c m => ((tensor2 _ _ _ _ _ M).2 W c h m).symm ▸ (k1_2 _ _ (((k2 _ _ _ _ _ M).2 c).1 W h m).1).1 n
  refine ⟨fun l => ?_, fun ⟨I, a⟩ => (e (I 0) (by_contra fun c => X_ne_zero 0 (a 1 _ (isHomogeneous_X _ _) fun y m => by
    simpa using by_contra fun q => c ⟨y, m, q⟩))).2 ⟨fun i => I i.succ, fun R m => ?_⟩⟩
  · obtain ⟨y, m⟩ := h.2.1
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (M.ne y (closed_subset_ambient2 h.1 m))
    obtain ⟨j, hj⟩ := (e c ⟨y, m, hc⟩).1 l
    refine ⟨Fin.cons c j, fun d P p z => ?_⟩
    have u : ∀ x : Fin (n + 1) → ℂ, x 0 ≠ 0 → aeval (fun i : Fin n => x i.succ / x 0) (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) P) =
        (x 0)⁻¹ ^ d * aeval x P := fun x x0 => by
      rw [comp_aeval_apply, ← OrbitClosuresAndStabilizers.degree_scaleCols_le p]
      exact congrArg (aeval · P) (funext (Fin.cases (by simp [x0]) fun i => by simp [div_eq_inv_mul]))
    have := hj (aeval (Fin.cons 1 X : Fin (n + 1) → _) P) (by
      rintro _ ⟨x, ⟨q, x0⟩, rfl⟩
      rw [aeval_rename]
      exact (u (θ x ∘ Fin.cons c j) x0).trans (mul_eq_zero_of_right _ (z x q)))
    refine (mul_eq_zero.1 (MvPolynomial.funext fun x => ?_)).resolve_left (X_ne_zero 0)
    rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
    intro x0
    have v := u x x0
    rw [this, map_zero] at v
    exact (mul_eq_zero.1 v.symm).resolve_left (pow_ne_zero _ (inv_ne_zero x0))
  · obtain ⟨N, P, p, q⟩ := exists_homogenization5 R
    have := a _ _ ((isHomogeneous_X ℂ 0).mul p) fun y hy => by
      rw [map_mul, eval_X, mul_eq_zero, or_iff_not_imp_left]
      intro x0
      have := m _ ⟨y, ⟨hy, x0⟩, rfl⟩
      rw [aeval_rename] at this
      exact (q _ x0).trans (mul_eq_zero_of_right _ this)
    rw [(mul_eq_zero.1 this).resolve_left (X_ne_zero 0)] at q
    exact MvPolynomial.funext fun v => by simpa using (q (Fin.cons 1 v) (by simp)).symm
theorem eq_zero_of_triangular [Fintype ι] {𝓕 : ℕ → Set (A → ℂ)} {B : Set A} {C k : ℕ} {m : ι → ι → A → ℂ} {u : ι → A → ℂ} {y₀ : A} (g : IsGradedFunctionAlgebra 𝓕) (I : IsIntegralZeroSet 𝓕 B)
    (hm : ∀ i j, m i j ∈ 𝓕 C) (hu : ∀ i, u i ∈ 𝓕 k) (hyPos : y₀ ∈ B) (d : ∀ i j, m i j y₀ = 0 ↔ i ≠ j)
    (z : ∀ y ∈ B, ∀ i, ∑ j, m i j y * u j y = 0) (i : ι) : ∀ y ∈ B, u i y = 0 := by
  classical
  refine IsIntegralZeroSet.nz I (OrbitClosuresAndStabilizers.det g hm) ⟨y₀, hyPos, ?_⟩ _ _ (hu i) fun y hy => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n =>
    congrFun (Matrix.eq_zero_of_mulVec_eq_zero n (v := fun j => u j y) (funext (z y hy))) i)
  rw [← Matrix.IsDiag.diagonal_diag (A := Matrix.of fun i j => m i j y₀) fun i j n => (d i j).2 n, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ e => (d i i).1 e rfl

variable [MulAction G A]
def hbMem (Δ : Subgroup G) (B : Set A) : Set A := {y | ∃ γ ∈ Δ, ∃ x ∈ B, y = γ • x}
def automorphicFunctions (Ω : Set A) (J : G → A → ℂ) (𝓜 : Subalgebra ℂ (A → ℂ)) (Δ : Subgroup G) (k : ℕ) : Set (A → ℂ) :=
  {f | f ∈ 𝓜 ∧ ∀ γ ∈ Δ, ∀ x ∈ Ω, f (γ • x) = J γ x ^ k * f x}
variable (G A) in
structure AuxiliaryBounds where
  Ω : Set A
  Γ : ℕ → Subgroup G
  normFiltration : ℕ → Set G
  J : G → A → ℂ
  𝓜 : Subalgebra ℂ (A → ℂ)
  r : ℕ → ℕ
  θ : ∀ a, A → Fin (r a) → ℂ
  𝒯 : ∀ a, Finset (Finset (Fin (r a)))
  k : ℕ → ℕ
  mem : ∀ (g : G), ∀ x ∈ Ω, g • x ∈ Ω
  spliceComm : ∀ g h, ∀ x ∈ Ω, J h x ≠ 0 ∧ J (g * h) x = J g (h • x) * J h x
  anti : Antitone Γ
  gammaMemZero : ∀ a, ∀ γ ∈ Γ a, γ ∈ normFiltration 0
  inv : ∀ r, ∀ g ∈ normFiltration r, g⁻¹ ∈ normFiltration r
  mul : ∀ r s, ∀ g ∈ normFiltration r, ∀ h ∈ normFiltration s, g * h ∈ normFiltration (r + s)
  all : ∀ g, ∃ r, g ∈ normFiltration r
  conjMem2 : ∀ r a b, a + 2 * r ≤ b → ∀ g ∈ normFiltration r, ∀ γ ∈ Γ b, g * γ * g⁻¹ ∈ Γ a
  fin : ∀ r a, ∃ s : Finset G, ∀ g ∈ normFiltration r, ∃ t ∈ s, g * t⁻¹ ∈ Γ a
  free : ∀ γ ∈ Γ 0, ∀ x ∈ Ω, γ • x = x → γ = 1
  hSlashMem2 : ∀ g k, ∀ f ∈ 𝓜, (fun x => f (g • x) / J g x ^ k) ∈ 𝓜
  hFinMod : ∀ a, GradedFunctionFramework Ω (θ a) (𝒯 a) (automorphicFunctions Ω J 𝓜 (Γ a)) (k a)
  sep : ∀ a, ∀ x ∈ Ω, ∀ y ∈ Ω, Siegel2.NonzeroScalarProportional (θ a x) (θ a y) → ∃ γ ∈ Γ a, y = γ • x
  n1 : hNPos4
  tensor2 : ModelDimensionFormula
theorem subset_gammaOrbit2 {B : Set A} : B ⊆ hbMem H B := fun x m => ⟨1, one_mem _, x, m, (one_smul _ _).symm⟩
theorem smul_mem_orbit {B : Set A} {g : G} {x : A} (h : g ∈ H) (m : x ∈ hbMem H B) : g • x ∈ hbMem H B :=
  let ⟨γ, a, y, b, e⟩ := m; ⟨g * γ, mul_mem h a, y, b, by rw [e, mul_smul]⟩
theorem orbit_subset_orbit {B B' : Set A} (l : K ≤ H) (h : B ⊆ hbMem H B') : hbMem K B ⊆ hbMem H B' := by
  rintro _ ⟨γ, a, y, b, rfl⟩; exact smul_mem_orbit (l a) (h b)
namespace AuxiliaryBounds
variable (T : AuxiliaryBounds G A) {a b N r k : ℕ} {g h γ : G} {f : A → ℂ} {W B Y : Set A} {x y : A}
abbrev F (a : ℕ) := automorphicFunctions T.Ω T.J T.𝓜 (T.Γ a)
abbrev approxClosure (a : ℕ) := Closed2 T.Ω (coordForm (T.θ a))
abbrev IsIrreducibleClosed (a : ℕ) := Subvariety2 T.Ω (coordForm (T.θ a))
abbrev complexDimension2 (a : ℕ) := dim T.Ω (coordForm (T.θ a))
def certificateBoxes (g : G) (k : ℕ) (f : A → ℂ) : A → ℂ := fun x => f (g • x) / T.J g x ^ k
theorem modular_uniform_below_budget {𝒞 : Set (Set A)} (h : 𝒞.Finite) (c : ∀ Y ∈ 𝒞, T.approxClosure a Y) : T.approxClosure a (⋃₀ 𝒞) ∧ ∀ W, T.IsIrreducibleClosed a W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y :=
  (T.n1 _ _ _ (T.tensor2 _ _ _ _ _ (T.hFinMod a).hFinMod.1).1).2.2.1 𝒞 h c
theorem relIndex_ne_zero3 (h : ∀ g ∈ H, g ∈ T.normFiltration r) (a : ℕ) : (T.Γ a).relIndex H ≠ 0 :=
  let ⟨s, e⟩ := T.fin r a; (relIndex_le_card s fun g m => e g (h g m)).1
variable {T}
theorem translate_smul2 (m : x ∈ T.Ω) : T.certificateBoxes g k f (h • x) = T.J h x ^ k * T.certificateBoxes (g * h) k f x := by
  rw [certificateBoxes, certificateBoxes, (T.spliceComm g h x m).2, mul_smul, mul_pow]
  have := (T.spliceComm g h x m).1
  have := (T.spliceComm g g _ (T.mem h x m)).1
  field_simp
theorem translate_mul_left (hf : f ∈ T.F a k) (c : γ ∈ T.Γ a) (m : x ∈ T.Ω) : T.certificateBoxes (γ * g) k f x = T.certificateBoxes g k f x := by
  rw [certificateBoxes, certificateBoxes, (T.spliceComm γ g x m).2, mul_smul, hf.2 γ c _ (T.mem g x m), mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero _ (T.spliceComm g γ _ (T.mem g x m)).1)]
theorem translate_equivariant (hf : f ∈ T.F a k) (c : g * γ * h⁻¹ ∈ T.Γ a) (m : x ∈ T.Ω) : T.certificateBoxes g k f (γ • x) = T.J γ x ^ k * T.certificateBoxes h k f x := by
  rw [translate_smul2 m, ← translate_mul_left (g := h) hf c m, inv_mul_cancel_right]
theorem translate_mem (l : g ∈ T.normFiltration r) (e : a + 2 * r ≤ b) (hf : f ∈ T.F a k) : T.certificateBoxes g k f ∈ T.F b k :=
  ⟨T.hSlashMem2 _ _ _ hf.1, fun γ c _ m => translate_equivariant hf (T.conjMem2 r a b e g l γ c) m⟩
theorem translate_eq_zero_iff (m : x ∈ T.Ω) : T.certificateBoxes g k f x = 0 ↔ f (g • x) = 0 :=
  div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (T.spliceComm g g x m).1))
theorem mem_forms_of_le (e : a ≤ b) (hf : f ∈ T.F a k) : f ∈ T.F b k := ⟨hf.1, fun γ c => hf.2 γ (T.anti e c)⟩
theorem approxClosure_iff : T.approxClosure a W ↔ W ⊆ T.Ω ∧ ∀ y ∈ T.Ω, y ∉ W → ∃ k, ∃ f ∈ T.F a k, (∀ x ∈ W, f x = 0) ∧ f y ≠ 0 :=
  OrbitClosuresAndStabilizers.closed_iff.trans (and_congr_right fun l => forall₃_congr fun y m _ => ⟨fun ⟨f, p, q⟩ => let ⟨_, d⟩ := coord_poly_mem_weight_space (T.hFinMod a) p; ⟨_, f, d, q⟩,
    fun ⟨k, f, p, q⟩ => let ⟨P, u, v⟩ := exists_homogeneous_zero_iff (T.hFinMod a) p
      ⟨_, ⟨k, P, u, fun _ => trivial, rfl⟩, fun x n => (v x (l n)).1 (q.1 x n), mt (v y m).2 q.2⟩⟩)
theorem gammaOrbit_subset_of_closed (c : T.approxClosure a W) : hbMem (T.Γ a) W ⊆ W := by
  rintro _ ⟨γ, p, x, m, rfl⟩
  by_contra n
  obtain ⟨k, f, u, v, w⟩ := (approxClosure_iff.1 c).2 _ (T.mem γ x (closed_subset_ambient2 c m)) n
  exact w (by rw [u.2 γ p x (closed_subset_ambient2 c m), v x m, mul_zero])
theorem approxClosure_preimage (l : g ∈ T.normFiltration r) (e : a + 2 * r ≤ b) (c : T.approxClosure a W) : T.approxClosure b {x | g • x ∈ W} := by
  have s : {x | g • x ∈ W} ⊆ T.Ω := fun x m => inv_smul_smul g x ▸ T.mem _ _ (closed_subset_ambient2 c m)
  refine approxClosure_iff.2 ⟨s, fun y m n => ?_⟩
  obtain ⟨k, f, u, v, w⟩ := (approxClosure_iff.1 c).2 _ (T.mem g y m) n
  exact ⟨k, _, translate_mem l e u, fun x q => (translate_eq_zero_iff (s q)).2 (v _ q), mt (translate_eq_zero_iff m).1 w⟩
theorem approxClosure_mono (e : a ≤ b) (c : T.approxClosure a W) : T.approxClosure b W := by simpa using approxClosure_preimage (T.gammaMemZero 0 1 (one_mem _)) e c
theorem closed_gammaOrbit_singleton (m : x ∈ T.Ω) : T.approxClosure a (hbMem (T.Γ a) {x}) := by
  refine approxClosure_iff.2 ⟨by rintro _ ⟨γ, -, _, rfl, rfl⟩; exact T.mem _ _ m, fun y p n => by_contra fun q => n ?_⟩
  obtain ⟨c, hc⟩ := Function.ne_iff.1 ((T.hFinMod a).hFinMod.1.ne y p)
  have e : ∀ i, T.θ a x c * T.θ a y i = T.θ a x i * T.θ a y c := fun i => by_contra fun u => q ⟨_, _,
    (sub2 (T.hFinMod a).inducedMap _).sub_mem ((sub2 (T.hFinMod a).inducedMap _).smul_mem (T.θ a x c) ((T.hFinMod a).hFinMod.2.2 i))
      ((sub2 (T.hFinMod a).inducedMap _).smul_mem (T.θ a x i) ((T.hFinMod a).hFinMod.2.2 c)), by
      rintro _ ⟨γ, s, _, rfl, rfl⟩
      have := fun i => ((T.hFinMod a).hFinMod.2.2 i).2 γ s _ m
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [this, this]; ring, sub_ne_zero.2 u⟩
  have x0 : T.θ a x c ≠ 0 := fun z => (T.hFinMod a).hFinMod.1.ne x m (funext fun i =>
    (mul_eq_zero.1 (by rw [← e, z, zero_mul])).resolve_right hc)
  obtain ⟨γ, s, t⟩ := T.sep a x m y p ⟨_, div_ne_zero hc x0, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff x0, mul_comm, e, mul_comm]⟩
  exact ⟨γ, s, x, rfl, t⟩
theorem exists_separating_functions [Fintype ι] (c : T.approxClosure a Y) (p : ι → A) (m : ∀ i, p i ∈ T.Ω ∧ p i ∉ Y) (inj : ∀ i j, ∀ γ ∈ T.Γ a, p i = γ • p j → i = j) (w : ℕ)
    (w0 : 0 < w) : ∃ C, ∃ χ : ι → A → ℂ, ∀ i, χ i ∈ T.F a (w * C) ∧ (∀ y ∈ Y, χ i y = 0) ∧ ∀ j, χ i (p j) = 0 ↔ i ≠ j := by
  choose d hd using fun i => exists_separating_form (T.hFinMod a) (W := {p i}) (T.modular_uniform_below_budget (𝒞 := insert Y ((fun j => hbMem (T.Γ a) {p j}) '' {j | j ≠ i})) (Set.toFinite _) (by
    rintro _ (rfl | ⟨j, -, rfl⟩); exacts [c, closed_gammaOrbit_singleton (m j).1])).1 (by simpa using (m i).1) fun l => by
    obtain ⟨_, rfl | ⟨j, n, rfl⟩, u⟩ := l rfl
    · exact (m i).2 u
    · obtain ⟨γ, s, _, rfl, t⟩ := u; exact n (inj i j γ s t).symm
  choose χ x1 hRootMem8 y hYEq11 hNotRoot2 using fun i => hd i (w * Finset.univ.sup d) ((Finset.le_sup (f := d) (Finset.mem_univ i)).trans
    (Nat.le_mul_of_pos_left _ w0))
  exact ⟨_, χ, fun i => ⟨mul_left_comm (T.k a) w _ ▸ x1 i, fun y q => hRootMem8 i y ⟨Y, .inl rfl, q⟩, fun j =>
    ⟨fun z e => hNotRoot2 i (by rw [show y i = p i from hYEq11 i]; exact e ▸ z), fun n => hRootMem8 i _ ⟨_, .inr ⟨j, n.symm, rfl⟩, subset_gammaOrbit2 rfl⟩⟩⟩⟩
theorem trace [Fintype ι] {ρ : ι → G} (r1 : ∀ q, ρ q ∈ T.Γ a) (r2 : ∀ g ∈ T.Γ a, ∃ q, g * (ρ q)⁻¹ ∈ T.Γ b)
    (hTrace8 : ∀ q q', ρ q * (ρ q')⁻¹ ∈ T.Γ b → q = q') (hf : f ∈ T.F b k) : ∑ q, T.certificateBoxes (ρ q) k f ∈ T.F a k := by
  refine ⟨sum_mem fun q _ => T.hSlashMem2 _ _ _ hf.1, fun γ c x m => ?_⟩
  choose e he using fun q => r2 _ (mul_mem (r1 q) c)
  rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Fintype.sum_bijective e (Finite.injective_iff_bijective.1 fun q q' u => hTrace8 q q' (by
    simpa [u, mul_assoc] using mul_mem (he q) (inv_mem (he q')))) _ _ fun q => translate_equivariant hf (he q) m
theorem eq_of_coset_reps_smul {ρ : ι → G} {β : G} (r1 : ∀ q, β * ρ q * β⁻¹ ∈ T.Γ 0) (l : ∀ γ ∈ T.Γ b, β * γ * β⁻¹ ∈ T.Γ 0)
    (hTrace8 : ∀ q q', ρ q * (ρ q')⁻¹ ∈ T.Γ b → q = q') (m : y ∈ T.Ω) (i j : ι) (γ : G) (c : γ ∈ T.Γ b) (e : ρ i • y = γ • ρ j • y) : i = j := by
  have := T.free _ (mul_mem (inv_mem (r1 i)) (mul_mem (l γ c) (r1 j))) _ (T.mem β y m) (by simp [mul_smul, ← e])
  refine hTrace8 i j (Set.mem_of_eq_of_mem ?_ c)
  rw [inv_mul_eq_one] at this
  rw [show ρ i = β⁻¹ * (β * ρ i * β⁻¹) * β by group, this]; group
theorem closed_gammaOrbit_and_translate (e : a ≤ b) (c : T.approxClosure b B) : T.approxClosure a (hbMem (T.Γ a) B) ∧ ∀ N r g W, T.IsIrreducibleClosed N W → g ∈ T.normFiltration r → b + 2 * r ≤ N →
    (∀ x ∈ W, g • x ∈ hbMem (T.Γ a) B) → ∃ γ ∈ T.Γ a, ∀ x ∈ W, (γ * g) • x ∈ B := by
  obtain ⟨ρ, r1, r2, hTrace8⟩ := exists_coset_representatives2 (T.relIndex_ne_zero3 (T.gammaMemZero a) b)
  have u : ∀ x, x ∈ hbMem (T.Γ a) B ↔ ∃ q, ρ q • x ∈ B := fun x => ⟨by
    rintro ⟨γ, p, x, m, rfl⟩
    obtain ⟨q, s⟩ := r2 _ (inv_mem p)
    exact ⟨q, gammaOrbit_subset_of_closed c ⟨_, inv_mem s, x, m, by simp [mul_smul]⟩⟩, fun ⟨q, s⟩ => ⟨_, inv_mem (r1 q), _, s, by simp⟩⟩
  have v := fun N r g (l : g ∈ T.normFiltration r) (e : b + 2 * r ≤ N) => T.modular_uniform_below_budget (a := N) (Set.finite_range fun q => {x | (ρ q * g) • x ∈ B}) (by
    rintro _ ⟨q, rfl⟩; exact approxClosure_preimage (T.mul _ _ _ (T.gammaMemZero _ _ (r1 q)) _ l) (by omega) c)
  refine ⟨?_, fun N r g W s l e' h => ?_⟩
  · have c' : T.approxClosure b (hbMem (T.Γ a) B) := by
      convert (v b 0 1 (T.gammaMemZero 0 1 (one_mem _)) le_rfl).1 using 1
      ext x; simp [u]
    refine approxClosure_iff.2 ⟨closed_subset_ambient2 c', fun y m n => ?_⟩
    obtain ⟨C, χ, x⟩ := exists_separating_functions c' (fun q => ρ q • y) (fun q => ⟨T.mem _ _ m, fun z => n (by simpa using smul_mem_orbit (inv_mem (r1 q)) z)⟩)
      (eq_of_coset_reps_smul (β := 1) (by simpa using fun q => T.anti a.zero_le (r1 q)) (by simpa using fun _ z => T.anti b.zero_le z) hTrace8 m) 1 one_pos
    obtain ⟨q, -⟩ := r2 1 (one_mem _)
    refine ⟨_, _, trace r1 r2 hTrace8 (x q).1, fun z p => ?_, ?_⟩ <;> rw [Finset.sum_apply]
    · exact Finset.sum_eq_zero fun i _ => (translate_eq_zero_iff (closed_subset_ambient2 c' p)).2 ((x q).2.1 _ (smul_mem_orbit (r1 i) p))
    · rw [Finset.sum_eq_single q (fun i _ z => (translate_eq_zero_iff m).2 (((x q).2.2 i).2 z.symm)) (by simp)]
      exact fun z => ((x q).2.2 q).1 ((translate_eq_zero_iff m).1 z) rfl
  · obtain ⟨_, ⟨q, rfl⟩, z⟩ := (v N r g l e').2 W s fun x m =>
      let ⟨q, z⟩ := (u _).1 (h x m); ⟨_, ⟨q, rfl⟩, by simpa [mul_smul] using z⟩
    exact ⟨_, r1 q, z⟩
theorem comp (c : T.approxClosure a Y) (l : g ∈ T.normFiltration r) (e : a + 2 * r ≤ N) (s : T.IsIrreducibleClosed N W) (h : ∀ x ∈ W, g • x ∈ Y) :
    ∃ C, Maximal (fun C => T.IsIrreducibleClosed a C ∧ C ⊆ Y) C ∧ ∀ x ∈ W, g • x ∈ C := by
  obtain ⟨p, q⟩ := (T.n1 _ _ _ (T.tensor2 _ _ _ _ _ (T.hFinMod a).hFinMod.1).1).2.1 Y c
  obtain ⟨_, ⟨C, u, rfl⟩, v⟩ := (T.modular_uniform_below_budget (p.image fun C => {x | g • x ∈ C}) (by rintro _ ⟨C, u, rfl⟩; exact approxClosure_preimage l e u.1.1.1)).2 W s
    fun x m => let ⟨C, u, v⟩ := q.subset (h x m); ⟨_, ⟨C, u, rfl⟩, v⟩
  exact ⟨C, u, v⟩
theorem tow (s : T.IsIrreducibleClosed a W) (e : a ≤ b) (c : T.approxClosure b Y) (l : W ⊆ hbMem (T.Γ a) Y) : ∃ B, T.IsIrreducibleClosed b B ∧ B ⊆ Y ∧ W ⊆ hbMem (T.Γ a) B := by
  obtain ⟨p, q⟩ := (T.n1 _ _ _ (T.tensor2 _ _ _ _ _ (T.hFinMod b).hFinMod.1).1).2.1 Y c
  obtain ⟨_, ⟨C, u, rfl⟩, v⟩ := (T.modular_uniform_below_budget (p.image (hbMem (T.Γ a))) (by rintro _ ⟨C, u, rfl⟩; exact (closed_gammaOrbit_and_translate e u.1.1.1).1)).2 W s
    fun x m => let ⟨γ, t, y, n, z⟩ := l m; let ⟨C, u, v⟩ := q.subset n; ⟨_, ⟨C, u, rfl⟩, γ, t, y, v, z⟩
  exact ⟨C, u.1.1, u.1.2, v⟩
theorem irreducible_gammaOrbit_preimage (s : T.IsIrreducibleClosed N B) (l : g ∈ T.normFiltration r) (e : a + 2 * r ≤ N) : T.IsIrreducibleClosed a (hbMem (T.Γ a) {x | g⁻¹ • x ∈ B}) := by
  have k : ∀ Y, T.approxClosure a Y → B ⊆ {x | g • x ∈ Y} → hbMem (T.Γ a) {x | g⁻¹ • x ∈ B} ⊆ Y := fun Y c h =>
    (orbit_subset_orbit le_rfl fun x m => subset_gammaOrbit2 (by simpa using h m)).trans (gammaOrbit_subset_of_closed c)
  refine ⟨(closed_gammaOrbit_and_translate (by omega) (approxClosure_preimage (T.inv _ _ l) le_rfl s.1)).1, s.2.1.elim fun x m => ⟨g • x, subset_gammaOrbit2 (by simpa using m)⟩,
    fun Y Z p q h => (s.2.2 _ _ (approxClosure_preimage l e p) (approxClosure_preimage l e q) fun x m => h (subset_gammaOrbit2 (by simpa using m))).imp (k Y p) (k Z q)⟩
theorem exists_irreducible_piece_through (s : T.IsIrreducibleClosed a W) (e : a ≤ b) (m : y ∈ W) : ∃ B, T.IsIrreducibleClosed b B ∧ y ∈ B ∧ B ⊆ W ∧ W ⊆ hbMem (T.Γ a) B := by
  obtain ⟨B, p, q, u⟩ := tow s e (approxClosure_mono e s.1) subset_gammaOrbit2
  obtain ⟨γ, c, x, n, rfl⟩ := u m
  exact ⟨_, irreducible_gammaOrbit_preimage p (T.gammaMemZero _ _ c) le_rfl, subset_gammaOrbit2 (by simpa using n), Set.Subset.trans (orbit_subset_orbit (T.anti e) fun z v => ⟨γ, c, γ⁻¹ • z, q v, by simp⟩)
    (gammaOrbit_subset_of_closed s.1), u.trans (orbit_subset_orbit le_rfl fun z v => ⟨_, inv_mem c, γ • z, subset_gammaOrbit2 (by simpa using v), by simp⟩)⟩
end AuxiliaryBounds
end PureShimura2.GeometricPointStabilizers.AutomorphicTower
