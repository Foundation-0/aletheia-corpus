/- Reading edition
Develops arithmetic of residue lifts and Jacobian determinant bounds, then uses a residue
multiplier criterion to advance a filtered submodule inclusion by one weight.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria
set_option autoImplicit false

namespace UniformBounds2.ValuationDescent2.ForwardStep
open IntermediateField Set DerivationHeights.Frame2.J BoundContext Submodule
variable {k Ω L S σ τ κ : Type} [Field k] [Field Ω] [Field L] [Field S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {O : ValuationSubring L} {φ : O →+* S}
def LevelFunction (φ : O →+* S) (a : L) (b : S) : Prop := ∃ h, φ ⟨a, h⟩ = b
namespace LevelFunction
variable {a a' : L} {b b' : S}
theorem mul (p : LevelFunction φ a b) (q : LevelFunction φ a' b') : LevelFunction φ (a * a') (b * b') := ⟨mul_mem p.1 q.1, (map_mul φ ⟨a, p.1⟩ ⟨a', q.1⟩).trans (congrArg₂ _ p.2 q.2)⟩
theorem add (p : LevelFunction φ a b) (q : LevelFunction φ a' b') : LevelFunction φ (a + a') (b + b') := ⟨add_mem p.1 q.1, (map_add φ ⟨a, p.1⟩ ⟨a', q.1⟩).trans (congrArg₂ _ p.2 q.2)⟩
theorem pow (p : LevelFunction φ a b) (n : ℕ) : LevelFunction φ (a ^ n) (b ^ n) := ⟨pow_mem p.1 n, (map_pow φ ⟨a, p.1⟩ n).trans (congrArg (· ^ n) p.2)⟩
theorem natCast3 (n : ℕ) : LevelFunction φ n n := ⟨natCast_mem O n, map_natCast φ n⟩
theorem one2 : LevelFunction φ 1 1 := ⟨one_mem O, map_one φ⟩
theorem abelianProd {ι : Type} [Fintype ι] {f : ι → L} {g : ι → S} (h : ∀ i, LevelFunction φ (f i) (g i)) : LevelFunction φ (∏ i, f i) (∏ i, g i) :=
  Finset.prod_hom_rel one2 fun i _ _ => (h i).mul
theorem det {m : Matrix σ σ L} {m' : Matrix σ σ S} (h : ∀ i j, LevelFunction φ (m i j) (m' i j)) : LevelFunction φ m.det m'.det := by
  have e : O.subtype (Matrix.of fun i j => (⟨m i j, (h i j).1⟩ : O)).det = m.det := O.subtype.map_det _
  exact e ▸ ⟨Subtype.property _, (φ.map_det _).trans (congrArg _ (Matrix.ext fun i j => (h i j).2))⟩
variable [IsLocalHom φ]
theorem val (p : LevelFunction φ a b) (n : b ≠ 0) : O.valuation a = 1 := (O.valuation_eq_one_iff ⟨a, p.1⟩).1 (.of_map φ _ (p.2.trans_ne n).isUnit)
theorem inv2 (p : LevelFunction φ a b) (n : b ≠ 0) : LevelFunction φ a⁻¹ b⁻¹ := by
  have m : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, p.val n, inv_one])
  have q := p.mul (⟨m, rfl⟩ : LevelFunction φ a⁻¹ _)
  rw [mul_inv_cancel₀ ((Valuation.ne_zero_iff _).1 ((p.val n).trans_ne one_ne_zero))] at q
  exact ⟨m, eq_inv_of_mul_eq_one_right (q.2.symm.trans (map_one φ))⟩
theorem controlled_approx_of_same_point (p : LevelFunction φ a b) (h : O.valuation (a' - a) < 1) : LevelFunction φ a' b := by
  have m := (O.valuation_le_one_iff _).1 h.le
  simpa using add (⟨m, by_contra fun n => h.ne (val ⟨m, rfl⟩ n)⟩ : LevelFunction φ (a' - a) 0) p
end LevelFunction

theorem det_eq_det_submatrix_of_identity_off (e : κ ↪ σ) (m : Matrix σ σ S) (h : ∀ a, ∀ b ∉ range e, m a b = if a = b then 1 else 0) : m.det = (m.submatrix e e).det := by
  classical
  rw [Matrix.twoBlockTriangular_det' m (· ∈ range e) fun i p j q => (h i j q).trans (ite_eq_right fun z : i = j => q (z ▸ p)),
    show Matrix.toSquareBlockProp m (fun i => ¬ i ∈ range e) = 1 from Matrix.ext fun a b => (h _ _ b.2).trans (if_congr Subtype.ext_iff.symm rfl rfl),
    Matrix.det_one, mul_one]
  let := Subtype.fintype (· ∈ range e)
  exact (Matrix.det_submatrix_equiv_self (Equiv.ofInjective e e.2) (Matrix.toSquareBlockProp m (· ∈ range e))).symm
variable [Algebra Ω L] {D : κ → Derivation Ω L L}
theorem augmented_det_scaled_coordinates (μ : L) (ξ : κ → L) : wronskian9 (D ·) (fun o => μ * o.elim 1 ξ) = μ ^ (Fintype.card κ + 1) * map_log_jacobian_det D ξ := by
  have e : wronskian9 (D ·) (·.elim 1 ξ) = map_log_jacobian_det D ξ := det_eq_det_submatrix_of_identity_off .some _ fun a b n => by
    cases b with
    | none => cases a <;> simp
    | some b => exact (n ⟨b, rfl⟩).elim
  rw [← e, ← Fintype.card_option, wronskian9, wronskian9, ← Matrix.det_smul]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (·.elim 0 fun a => D a μ / μ) none rfl fun a b => ?_
  cases a with
  | none => simp
  | some a =>
    simp only [Matrix.of_apply, Option.elim_some, Option.elim_none, Matrix.smul_apply, Derivation.leibniz, smul_eq_mul]
    rw [← mul_assoc, div_mul_cancel_of_imp fun z => by rw [z, map_zero], mul_comm (D a μ)]
section
variable {m : ℕ} {g : L} {γ γ' : O.ValueGroup}
theorem heightConductorBound_mul (h : HasLogJacobianValuationBound D O m g γ) (a : L) (l : O.valuation a * γ ≤ γ') : HasLogJacobianValuationBound D O m (a * g) γ' := h.imp fun _ u => ⟨u.1, (map_mul _ _ _).trans_le
  ((mul_le_mul_right u.2 _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left l _)))⟩
theorem semiconj (h : HasLogJacobianValuationBound D O m g γ) {a : L} (l : a ∈ O) : HasLogJacobianValuationBound D O m (a * g) γ := heightConductorBound_mul h a (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 l))
theorem of_mem_span (h : HasLogJacobianValuationBound D O m g γ) (o : Over Ω O) : ∀ g' ∈ span Ω {g}, HasLogJacobianValuationBound D O m g' γ := fun _ p =>
  (mem_span_singleton.1 p).elim fun c e => e ▸ (Algebra.smul_def c g).symm ▸ semiconj h (o c)
theorem segre_closed_of_polynomial_maps {D' : κ → Derivation Ω L L} {J : L} (c : ∀ v, map_log_jacobian_det D' v = J * map_log_jacobian_det D v) : HasLogJacobianValuationBound D' O m g γ ↔ HasLogJacobianValuationBound D O m g (γ * O.valuation J ^ m) :=
  exists_congr fun v => and_congr_right fun _ => by rw [c, map_mul, mul_pow, mul_assoc]
variable [CharZero Ω] (conductor_bounds_of_weight_zero_quotient : localJacobianBoundProperties) {y : κ → L} (f : TranscendenceBasisWithDualDerivations y D) (d : IsDiscreteValuationRingOver Ω O)
include conductor_bounds_of_weight_zero_quotient f d
theorem jacobian_bound_augmented_det {x : Option κ → L} (h : ∀ o, HasLogJacobianValuationBound D O m (x o) γ) : HasLogJacobianValuationBound D O ((Fintype.card κ + 1) * m + 1) (wronskian9 (D ·) x) (γ ^ (Fintype.card κ + 1)) := by
  obtain ⟨o, hMax⟩ := Finite.exists_max fun o => O.valuation (x o)
  have e : x ∘ Equiv.swap none o = fun b => x o * b.elim 1 fun a => x (Equiv.swap none o (some a)) / x o := funext fun b => by
    cases b with
    | none => simp
    | some a => exact (mul_div_cancel_of_imp' fun z => (Valuation.zero_iff _).1 (le_zero_iff.1 ((hMax _).trans_eq (by rw [z, map_zero])))).symm
  have q : wronskian9 (D ·) x = (Equiv.Perm.sign (Equiv.swap none o) : ℤ) * wronskian9 (D ·) (x ∘ Equiv.swap none o) :=
    (congrArg Matrix.det (Matrix.ext fun a b => by simp)).trans (Matrix.det_permute' (Equiv.swap none o) _)
  rw [q, e, augmented_det_scaled_coordinates, ← mul_one (γ ^ _)]
  refine semiconj (((conductor_bounds_of_weight_zero_quotient Ω L f.fg κ y D f O d).2.2 _ _ _ ((h o).imp fun _ u => ⟨u.1, ?_⟩)).2.1 1 _ 1 ⟨_, fun a => (O.valuation_le_one_iff _).1
    ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (hMax _) zero_le)), by rw [one_mul, pow_one]⟩) (intCast_mem O _)
  rw [map_pow, pow_mul', ← mul_pow]
  exact pow_le_pow_left' u.2 _
omit [Fintype κ] conductor_bounds_of_weight_zero_quotient d in
theorem finiteDimensional_and_separable_over_adjoin : FiniteDimensional (adjoin Ω (range y)) L ∧ Algebra.IsSeparable (adjoin Ω (range y)) L := by
  have := f.tb.isAlgebraic_field
  have := fg_top_iff.1 f.fg
  have := Algebra.EssFiniteType.of_comp Ω (adjoin Ω (range y)) L
  exact ⟨Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
theorem exists_prime_valuation_of_not_integral {i : κ} (v : IsValuationAdaptedBasis Ω O y i) (u : IsValuationUniformizer O (y i)) (h : HasLogJacobianValuationBound D O 1 g (O.valuation (y i)⁻¹)) : y i * g ∈ O := by
  rw [(conductor_bounds_of_weight_zero_quotient Ω L f.fg κ y D f O d).2.1 y i _ _ _ v u, show map_log_jacobian_det D y = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_inv₀,
    le_inv_mul_iff₀ ((Valuation.pos_iff _).2 u.1), map_one, one_pow, ← map_mul] at h
  exact (O.valuation_le_one_iff _).1 h
end

theorem curve_valuation_ratio_cases {ι : Type} [Algebra k L] (N : Set L) (N' : Submodule k L) (gen : ∀ A ∈ N, ∀ ξ : κ → L, (∀ o : Option κ, (A * ∏ a, ξ a) * o.elim 1 ξ ∈ N) → A * map_log_jacobian_det D ξ ∈ N')
    {x : ι → L} {ρ : L} {c : ℕ} (h : ∀ g ∈ toFamily2 k x ^ (c + Fintype.card κ + 1), ρ * g ∈ N) : ∀ g ∈ HasUniformBound k (D ·) x * toFamily2 k x ^ c, ρ * g ∈ N' := by
  refine (mul_le (P := N'.comap (LinearMap.mulLeft k ρ))).2 fun a p b q =>
    (span_le (p := (N'.comap (LinearMap.mulLeft k ρ)).comap (LinearMap.mulRight k b))).2 (range_subset_iff.2 fun I => ?_) p
  show ρ * (wronskian9 (D ·) (x ∘ I) * b) ∈ N'
  have mm : ∀ (J : κ → ι) o, ρ * (b * (∏ a, x (J a)) * x o) ∈ N := fun J o => h _ (by
    rw [pow_succ, pow_add, ← Finset.card_univ, ← Finset.prod_const]
    exact mul_mem_mul (mul_mem_mul q (Finset.prod_hom_rel (r := fun a (U : Submodule k L) => a ∈ U) (one_le.1 le_rfl)
      fun a _ _ => mul_mem_mul (subset_span ⟨J a, rfl⟩))) (subset_span ⟨o, rfl⟩))
  by_cases z : x (I none) = 0
  · rw [show wronskian9 (D ·) (x ∘ I) = 0 from Matrix.det_eq_zero_of_column_eq_zero none fun a => by cases a <;> simp [z], zero_mul, mul_zero]
    exact zero_mem _
  obtain ⟨ξ, e⟩ : ∃ ξ : κ → L, ∀ o, x (I o) = x (I none) * o.elim 1 ξ :=
    ⟨fun a => x (I (some a)) / x (I none), Option.forall.2 ⟨(mul_one _).symm, fun a => (mul_div_cancel₀ _ z).symm⟩⟩
  rw [show x ∘ I = _ from funext e, augmented_det_scaled_coordinates]
  convert gen _ (mm (fun _ => I none) (I none)) ξ fun o => ?_ using 1
  · rw [Finset.prod_const, Finset.card_univ]
    ring
  · convert mm (fun a => I (some a)) (I o) using 1
    rw [e o, Finset.prod_congr rfl fun a _ => e (some a), Finset.prod_mul_distrib]
    simp only [Option.elim_some]
    ring

variable [Algebra k L] [Algebra k S]
theorem commutant_bound_of_pow_sub (c : ∀ c : k, LevelFunction φ (algebraMap k L c) (algebraMap k S c)) {M : Submodule k L} (f : M.FG) {π : L} (h : ∀ g ∈ M, π * g ∈ O) :
    ∃ N : Submodule k S, N.FG ∧ ∀ b, b ∈ N ↔ ∃ g ∈ M, LevelFunction φ (π * g) b := by
  have := Module.Finite.iff_fg.2 f
  let ψ : M →ₗ[k] S := ⟨⟨fun g => φ ⟨_, h g g.2⟩, fun a b => (congrArg φ (Subtype.ext (mul_add π _ _))).trans (map_add φ _ _)⟩, fun a g =>
    (congrArg φ (Subtype.ext ((mul_smul_comm a π g.1).trans (Algebra.smul_def _ _)))).trans (((c a).mul ⟨h g g.2, rfl⟩).2.trans (Algebra.smul_def _ _).symm)⟩
  exact ⟨LinearMap.range ψ, Module.Finite.iff_fg.1 inferInstance, fun b => ⟨fun ⟨g, e⟩ => ⟨g, g.2, _, e⟩, fun ⟨g, m, _, e⟩ => ⟨⟨g, m⟩, e⟩⟩⟩
variable (k φ) in
def ResidueMultiplierCriterion (i : σ) : Prop := ∀ (u : σ → L) E (w : {j // j ≠ i} → S) Δ, TranscendenceBasisWithDualDerivations (k := k) u E → IsValuationAdaptedBasis k O u i → IsValuationUniformizer O (u i) → (∀ j, LevelFunction φ (u j.1) (w j)) → TranscendenceBasisWithDualDerivations (k := k) w Δ →
  ∀ g η A h r, LevelFunction φ g (A * ∏ j, h j) → LevelFunction φ (u i * η) (A ^ (r + 1) * (∏ j, h j) ^ r * map_log_jacobian_det Δ h) → ∃ m, LevelFunction φ (u i * m) (A * map_log_jacobian_det Δ h) ∧
    ∀ U, IsDiscreteValuationRingOver k U → ∀ a, ∀ β ≠ (0 : L), HasLogJacobianValuationBound E U a g (U.valuation β) → HasLogJacobianValuationBound E U ((r + 1) * a + 1) η (U.valuation β ^ (r + 1)) → HasLogJacobianValuationBound E U (a + 1) m (U.valuation β)

theorem forward_step_tagged_image [CharZero k] [Algebra k Ω] [IsScalarTower k Ω L] (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasisProps : adaptedBasisProperties) (hLocalJacobian : localJacobianBoundProperties) (rel : BoundedSeminormKernelGenerators) (log : JacobianOrPowerRatioBasis) {t : τ → Ω} {y : κ → L} {i : τ}
    {s : {j // j ≠ i} → S} {y' : κ → S} {Δ : κ → Derivation (adjoin k (range s)) S S} (residue_multiplier_criterion : ResidueMultiplierCriterion k φ (.inl i : τ ⊕ κ)) (fg : FinitelyGeneratedExtension k L)
    (coordWeight : IsValuationAdaptedBasis k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i)) (hSurj21 : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : k, LevelFunction φ (algebraMap k L c) (algebraMap k S c))
    (hs : ∀ j, LevelFunction φ (algebraMap Ω L (t j.1)) (s j)) (hy : ∀ j, LevelFunction φ (y j) (y' j)) (f : TranscendenceBasisWithDualDerivations y D) (f' : TranscendenceBasisWithDualDerivations y' Δ) {γ : ∀ U : ValuationSubring L, U.ValueGroup}
    (hGammaNe : ∀ U, γ U ≠ 0) {ι : Type} {x : ι → S} {ρ : S} {w c : ℕ} (h : ∀ b ∈ toFamily2 k x ^ (c + Fintype.card κ + 1), ρ * b ∈ φ '' {g | TaggedIndex D w γ g.1}) :
    ∀ b ∈ HasUniformBound k (Δ ·) x * toFamily2 k x ^ c, ρ * b ∈ φ '' {g | TaggedIndex D (w + 1) γ g.1} := by
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k S).injective
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hOverAll : ∀ U : ValuationSubring L, IsDiscreteValuationRingOver Ω U → Over k U := fun U d c => IsScalarTower.algebraMap_apply k Ω L c ▸ d.2 _
  refine curve_valuation_ratio_cases _ ⟨⟨⟨φ '' {g | TaggedIndex D (w + 1) γ g.1}, ?_⟩, 0, fun U _ => ⟨0, fun _ => zero_mem U, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩ ?_ h
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, fun U d => ((hLocalJacobian Ω L f.fg κ y D f U d).2.2 _ _ _ (p U d)).1 _ (q U d), map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    exact ⟨⟨_, (cs a).1⟩ * b, fun U d => semiconj (q U d) (hOverAll U d a), by rw [map_mul, (cs a).2, Algebra.smul_def]⟩
  rintro _ ⟨g₁, G₁, rfl⟩ ξ H
  choose g G hg using H
  generalize hz : Sum.elim (algebraMap Ω L ∘ t) y = z at coordWeight
  have hzInl : ∀ j, z (.inl j) = algebraMap Ω L (t j) := fun _ => hz ▸ rfl
  obtain ⟨-, hLevel, ⟨π, un⟩, up, -, hTransfer⟩ := hAdaptedBasisProps k L fg _ O z _ coordWeight
  obtain ⟨D₀, f₀⟩ := (hDualDerivations k L fg _ z coordWeight.1).1.exists
  obtain ⟨E, hE⟩ := (hDualDerivations k L fg _ _ (up π un).1).1.exists
  obtain ⟨hNe, hAux⟩ := (hDualDerivations k L fg _ z coordWeight.1).2 _ E hE
  obtain ⟨v, hvLevel⟩ : ∃ v : {j : τ ⊕ κ // j ≠ .inl i} → S, ∀ j, LevelFunction φ (z j.1) (v j) := ⟨_, fun j => ⟨hLevel j.1, rfl⟩⟩
  obtain ⟨hIndepV, tb⟩ := hTransfer S φ v hSurj21 lo cs hvLevel
  obtain ⟨Γ, hGamma⟩ := (hDualDerivations k S hIndepV _ v tb).1.exists
  obtain ⟨⟨e, e0, ε⟩, hLog⟩ := log k L fg _ z D₀ f₀ O _ π E coordWeight un hE
  obtain ⟨r1, r2⟩ := rel k Ω L _ κ z D₀ D .inr f₀ (hz ▸ f) (Sum.forall.2 ⟨fun j _ => ⟨_, (hzInl j).symm⟩, fun a n => (n ⟨a, rfl⟩).elim⟩)
  let n : κ ↪ {j : τ ⊕ κ // j ≠ .inl i} := ⟨fun a => ⟨.inr a, Sum.inr_ne_inl⟩, fun _ _ q => Sum.inr_injective (congrArg Subtype.val q)⟩
  have hInduct : ∀ P : {j : τ ⊕ κ // j ≠ .inl i} → Prop, (∀ j q, P ⟨.inl j, q⟩) → ∀ j ∉ range n, P j := fun P p =>
    Subtype.forall.2 (Sum.forall.2 ⟨fun j q _ => p j q, fun a _ q => (q ⟨a, rfl⟩).elim⟩)
  have hComp : v ∘ n = y' := funext fun a => by
    subst hz
    exact (hvLevel (n a)).2.symm.trans (hy a).2
  have hRel := (rel k _ S _ κ v Γ Δ n hGamma (hComp ▸ f') (hInduct _ fun j q => ⟨⟨_, subset_adjoin k _ ⟨⟨j, fun p => q (congrArg _ p)⟩, rfl⟩⟩, by
    subst hz
    exact (hs _).2.symm.trans (hvLevel ⟨.inl j, q⟩).2⟩)).1
  have hDetLevel : LevelFunction φ (wronskian9 (D ·) fun o => (g o).1) ((φ g₁ * ∏ a, ξ a) ^ (Fintype.card κ + 1) * map_log_jacobian_det Δ ξ) := augmented_det_scaled_coordinates (D := Δ) _ ξ ▸ LevelFunction.det
    (Option.forall.2 ⟨fun o => ⟨_, hg o⟩, fun a o => show LevelFunction φ (D a (g o).1) (Δ a _) from r1 a (g o).1 ▸ (hLog S φ v Γ lo cs hvLevel hGamma (n a) (g o)).imp fun _ q =>
      q.trans ((hRel a _).trans (congrArg _ (hg o)))⟩)
  obtain ⟨T, T', b, hT, hProdEq, hJacEq⟩ : ∃ (T : Ω) (T' : S) (b : _ → S), LevelFunction φ (algebraMap Ω L T) T' ∧ ∏ j, b j = T' * ∏ a, ξ a ∧ map_log_jacobian_det Γ b = map_log_jacobian_det Δ ξ := by
    refine ⟨∏ j : {j : τ ⊕ κ // j ≠ .inl i}, Sum.elim t (fun _ => 1) j.1, _, fun j => Sum.elim (fun _ => v j) (fun _ => (1 : S)) j.1 * Sum.elim (fun _ => (1 : S)) ξ j.1,
      ?_, Finset.prod_mul_distrib.trans (congrArg _
      (Fintype.prod_of_injective n n.2 _ _ (hInduct _ fun _ _ => rfl) fun _ => rfl).symm), (det_eq_det_submatrix_of_identity_off n _ fun a => hInduct _ fun j q => ?_).trans
        (congrArg _ (Matrix.ext fun a a' => (hRel a _).trans (congrArg _ (one_mul _))))⟩
    · rw [map_prod]
      exact LevelFunction.abelianProd (Subtype.forall.2 (Sum.forall.2 ⟨fun j q => show LevelFunction φ (algebraMap Ω L (t j)) _ from hzInl j ▸ hvLevel ⟨.inl j, q⟩,
        fun a _ => show LevelFunction φ (algebraMap Ω L 1) 1 from (map_one (algebraMap Ω L)).symm ▸ LevelFunction.one2⟩))
    · exact (congrArg (Γ a) (mul_one _)).trans (hGamma.dual a _)
  have heNe : (e : S) ≠ 0 := Nat.cast_ne_zero.2 e0.ne'
  have re := (LevelFunction.natCast3 (φ := φ) e).controlled_approx_of_same_point ε
  have t0 := coordWeight.1.1.ne_zero (.inl i)
  rw [hzInl] at re t0
  have hUpdateSelf := Function.update_self (β := fun _ => L) (.inl i) π z
  obtain ⟨m, hm, am⟩ := residue_multiplier_criterion _ E v Γ hE (up π un) (hUpdateSelf.symm ▸ un) (fun j => (Function.update_of_ne j.2 π z).symm ▸ hvLevel j) hGamma (algebraMap Ω L T * (g none).1)
    (map_log_jacobian_det E z * algebraMap Ω L ((e : Ω)⁻¹ * T ^ (Fintype.card κ + 1) / t i) * ((wronskian9 (D ·) fun o => (g o).1) * g₁.1)) (φ g₁) b (Fintype.card κ + 1)
    (by
      convert hT.mul ⟨_, hg none⟩ using 1
      rw [hProdEq, Option.elim_none]
      ring) (by
      convert (((LevelFunction.natCast3 e).inv2 heNe).mul re).mul ((hT.pow (Fintype.card κ + 1)).mul (hDetLevel.mul ⟨g₁.2, rfl⟩)) using 1
      · rw [hUpdateSelf, map_div₀, map_mul, map_inv₀, map_natCast, map_pow]
        ring
      · rw [hProdEq, hJacEq, inv_mul_cancel₀ heNe]
        ring)
  rw [hUpdateSelf, hJacEq] at hm
  have q : LevelFunction φ ((map_log_jacobian_det E z)⁻¹ * algebraMap Ω L (e * t i) * m) (φ g₁ * map_log_jacobian_det Δ ξ) := by
    convert ((LevelFunction.natCast3 e).mul (re.inv2 heNe)).mul hm using 1
    · rw [map_mul, map_natCast]
      have := un.1
      field_simp
    · rw [mul_inv_cancel₀ heNe, one_mul]
  refine ⟨⟨_, q.1⟩, fun U d => ?_, q.2⟩
  obtain ⟨β, hβ⟩ := U.valuation_surjective (γ U)
  have hValNe := (Valuation.ne_zero_iff U.valuation).2 hNe
  have l : ∀ a, U.valuation (algebraMap Ω L a) ≤ 1 := fun a => (U.valuation_le_one_iff _).2 (d.2 a)
  have eβ : U.valuation (β / map_log_jacobian_det E z ^ w) * U.valuation (map_log_jacobian_det E z) ^ w = γ U := by rw [map_div₀, map_pow, hβ, div_mul_cancel₀ _ (pow_ne_zero _ hValNe)]
  have A := am U ⟨d.1, hOverAll U d⟩ w (β / map_log_jacobian_det E z ^ w) (div_ne_zero ((Valuation.ne_zero_iff _).1 (hβ.trans_ne (hGammaNe U))) (pow_ne_zero _ hNe))
  rw [segre_closed_of_polynomial_maps (hAux D₀ f₀), segre_closed_of_polynomial_maps (hAux D₀ f₀), segre_closed_of_polynomial_maps (hAux D₀ f₀), r2 U d, r2 U d, r2 U d, pow_succ _ w, pow_succ _ (_ * w), pow_mul', ← mul_assoc (U.valuation _ ^ _), ← mul_assoc (U.valuation _), ← mul_pow, eβ,
    Nat.succ_mul, add_right_comm] at A
  refine heightConductorBound_mul (A (semiconj (G none U d) (d.2 T)) (heightConductorBound_mul (((hLocalJacobian Ω L f.fg κ y D f U d).2.2 _ _ _ (jacobian_bound_augmented_det hLocalJacobian f d fun o => G o U d)).2.1 _ _ _ (G₁ U d)) _ ?_)) _ ?_
  · rw [← pow_succ, mul_comm, map_mul]
    exact mul_le_mul_right (mul_le_of_le_one_right' (l _)) _
  · rw [map_mul, map_inv₀, mul_right_comm, mul_comm (γ U), inv_mul_cancel_left₀ hValNe]
    exact mul_le_of_le_one_right' (l _)

end UniformBounds2.ValuationDescent2.ForwardStep
