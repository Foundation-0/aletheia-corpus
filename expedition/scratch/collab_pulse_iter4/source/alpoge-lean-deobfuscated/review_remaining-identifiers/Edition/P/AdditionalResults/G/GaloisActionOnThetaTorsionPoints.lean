/- Reading edition
Studies how ring automorphisms fixing a number field act on torsion points through a
theta-type structure, proving composition, kernel uniqueness, local constancy and
uniqueness of the induced compatible pairing.
-/

import P.AdditionalResults.T.ThetaProportionalityUnderConjugation
import P.AdditionalResults.C.CountableCoverOfGaloisStabilizers
import P.AdditionalResults.L.LatticeBasesAndIntegralBilinearForms
import P.AdditionalResults.N.NormalizingConjugateThetaToGaussian
import P.AdditionalResults.E.ExponentialNaturalMultiples

namespace Jacobian2.J

open Matrix AbelianVarietyArithmetic ThetaArithmetic ThetaArithmetic.T Torsion5 Transcendence.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : ComplexSubfield}
  {e : AlgNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}
namespace GaloisTorsion

open Transcendence.K.PiIExponential
open IntegralBilinearForms (mem_lattice_iff_exists_shift standardProductBasis standard_product_basis_mem_lattice lattice_le_of_basis_mem2 hbStep bilin_eq_of_nsmul_basis_eq)
variable {j : V (Fin g) →+ A} {φ : AbelianVarietyArithmetic.Invariant2 (e '' M) →* Module.End ℤ A} {τ : RingAut ℂ}
  {a a' a'' b b' : V (Fin g)} {n : ℕ}

variable (j φ) in
def GaloisMapsTo (σ : RingAut ℂ) (a a' : V (Fin g)) : Prop :=
  ∃ h : σ ∈ AbelianVarietyArithmetic.Invariant2 (e '' M), φ ⟨σ, h⟩ (j a) = j a'

theorem smul_up_eq_self (hσ : ∀ z ∈ M, σ (e z) = e z) : σ ∈ AbelianVarietyArithmetic.Invariant2 (e '' M) := by
  rintro _ ⟨z, hz, rfl⟩
  exact hσ z hz

theorem inv2 (s : AbelianVarietyArithmetic.Invariant2 (e '' M)) (y : A) : φ s (φ s⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem inj (s : AbelianVarietyArithmetic.Invariant2 (e '' M)) : Function.Injective (φ s) :=
  Function.LeftInverse.injective (g := φ s⁻¹) fun y => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem exists_related_image_and_preimage (h : GaloisUniformization Ω j φ) (hσ : ∀ z ∈ M, σ (e z) = e z) (a : V (Fin g)) :
    (∃ a', GaloisMapsTo j φ σ a a') ∧ ∃ a', GaloisMapsTo j φ σ a' a :=
  ⟨(h.mem ⟨σ, smul_up_eq_self hσ⟩ a).imp fun _ k => ⟨_, k.symm⟩,
    (h.mem (⟨σ, smul_up_eq_self hσ⟩ : AbelianVarietyArithmetic.Invariant2 _)⁻¹ a).imp fun _ k => ⟨smul_up_eq_self hσ, (congrArg _ k).trans (inv2 _ _)⟩⟩

theorem nsmul_eq_zero_iff_of_related (_ : ∀ z ∈ M, σ (e z) = e z) (k : GaloisMapsTo j φ σ a a') (n : ℕ) :
    j (n • a) = 0 ↔ j (n • a') = 0 := by
  rw [map_nsmul, map_nsmul, ← k.2, ← map_nsmul (φ _), map_eq_zero_iff _ (inj _)]

theorem related_mul3 (h : GaloisMapsTo j φ σ a a') (k : GaloisMapsTo j φ τ a' a'') : GaloisMapsTo j φ (τ * σ) a a'' :=
  ⟨mul_mem k.1 h.1, by
    rw [← k.2, ← h.2, ← Module.End.mul_apply, ← map_mul]
    rfl⟩

theorem galoisMapsTo_one (a : V (Fin g)) : GaloisMapsTo j φ 1 a a := ⟨one_mem _, LinearMap.congr_fun φ.map_one _⟩

theorem related_sub_mem_ker (h : GaloisMapsTo j φ σ a a') (k : GaloisMapsTo j φ σ a a'') : a' - a'' ∈ j.ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  exact h.2.symm.trans k.2

theorem related_determined_on_finset (h : GaloisUniformization Ω j φ) (hn : n ≠ 0) (ha : j (n • a) = 0) : ∃ S : Finset AlgNumbers,
    ∀ σ τ : RingAut ℂ, (∀ z ∈ M, σ (e z) = e z) → (∀ z ∈ M, τ (e z) = e z) →
      (∀ z ∈ S, σ (e z) = τ (e z)) → ∀ a', GaloisMapsTo j φ σ a a' → GaloisMapsTo j φ τ a a' := by
  obtain ⟨S, hS⟩ := h.tor n (j a) hn (map_nsmul j n a ▸ ha)
  refine ⟨S, fun σ τ hσ hτ q a' m => ⟨smul_up_eq_self hτ, ?_⟩⟩
  have := hS ((⟨σ, smul_up_eq_self hσ⟩ : AbelianVarietyArithmetic.Invariant2 _)⁻¹ * ⟨τ, smul_up_eq_self hτ⟩) fun z hz => σ.symm_apply_eq.2 (q z hz).symm
  rw [← m.2, ← inv2 ⟨σ, smul_up_eq_self hσ⟩ (φ _ (j a)), ← Module.End.mul_apply (φ _⁻¹), ← map_mul, this]

open ThetaMultiplierCorrection (hermitian_pair_add_add hermitian_pair_swap) in
theorem conj (h : GaloisUniformization Ω j φ) (hσ : ∀ z ∈ M, σ (e z) = e z) :
    ∃ (A : LinearMap.BilinForm ℝ (V (Fin g))) (F : V (Fin g) → ℂ),
      (∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n) ∧
      ((∀ a b, A a b = 16 * sym a b) → IsHolomorphicAtIdentity Ω 1 F ∧ ∀ l ∈ j.ker, translateWitt 1 (16 • l) F = F) ∧
      ∀ n : ℕ, n ≠ 0 → ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 →
        GaloisMapsTo j φ σ a (U a) ∧ σ (thetaChar Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ (ex (16 * sym a b)) = ex (A (U a) (U b)) := by
  classical
  obtain ⟨P, hP⟩ := h.sg.exists_differential_equiv_rat
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : IsFullLattice2 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := ThetaMultiplierCorrection.mem_lattice_iff_exists_shift (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (localShiftPoint l) = 0 ↔ ‖P.symm (P (localShiftPoint l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (standardProductBasis g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (standardProductBasis g i), map_smul, map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (standard_product_basis_mem_lattice i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × V (Fin g)) :=
    ((φ ⟨σ, smul_up_eq_self hσ⟩).toAddMonoidHom.comp (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have hMemG {z a} : (z, a) ∈ G ↔ φ ⟨σ, smul_up_eq_self hσ⟩ (j a) = j (P.symm z) := Iff.rfl
  have cg : ConjugateThetaData Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (exists_related_image_and_preimage h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (exists_related_image_and_preimage h hσ a).1.elim fun a' k => ⟨P a', hMemG.2 (by rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [hMemG, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [hMemG, map_zero, map_zero, map_eq_zero_iff _ (inj _)]; rfl,
    fun x => (h.holomorphic ⟨σ, smul_up_eq_self hσ⟩ x).imp fun q k => k.mono fun z k => ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, hComparison, hBoundedDef, hScalarsFormula, hEvalNeg⟩ := cg.normalize_to_quadric
  let η : V (Fin g) → ℂ := fun a => Complex.exp (-(Real.pi / 2) * hermitianForm H (P a) (P a))
  have hDiffPi := differentiable_pi.1 hComparison.diff
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (hermitianForm H (P a) (P b)).im)
    (fun _ _ _ => by simp [hermitianForm, mulVec_add]) (fun _ _ _ => by simp [hermitianForm, mulVec_smul])
    (fun _ _ _ => by simp [hermitianForm]) fun _ _ _ => by simp [hermitianForm]
  have pe' : ∀ l, j l = 0 → ∀ a, η (a + l) • ϑ (P (a + l)) = ex (A a l) • η a • ϑ (P a) :=
    fun l hl a => by
      simp only [η, map_add, hBoundedDef (P l) ⟨l, hl, rfl⟩, smul_smul, ex]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add, hermitian_pair_add_add, hermitian_pair_swap hComparison.hHerm2 (P a) (P l)]
      congr 1
      have := Complex.sub_conj (hermitianForm H (P a) (P l))
      push_cast at this
      change _ = _ * ((hermitianForm H (P a) (P l)).im : ℂ) + _
      linear_combination (Real.pi / 2 : ℂ) * this
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := hScalarsFormula 0 0 G.zero_mem
    exact (level_four_addition_law h.sg).ne 0 (funext fun b => by simpa [z] using congrFun hc b)
  refine ⟨A, fun a => η ((4⁻¹ : ℝ) • a) * ϑ (P ((4⁻¹ : ℝ) • a)) 0, fun a ha b hb =>
    (AuxIndex2.scaled_adjoint_product_nonneg hComparison lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩,
    fun k => ⟨?_, fun l hl => funext fun a => ?_⟩, fun n n0 => ?_⟩
  · obtain ⟨f, f1, f2⟩ := ThetaMultiplierCorrection.holomorphic h.sg hComparison.hHerm2 fun a b => hP ▸ k a b
    refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ ((4⁻¹ : ℂ) • z) 0,
      ((f1.const_mul _).cexp).mul ((hDiffPi 0).comp (by fun_prop)), fun a => ?_⟩
    have e : P ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℂ) • remaining_condition Ω a := by
      rw [map_smul, hP, ← Complex.coe_smul]
      norm_num
    simp only [η, e, f2, ex, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [hermitianForm, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp
    ring
  · have e := congrFun (pe' (4 • l) (by rw [map_nsmul, show j l = 0 from hl, smul_zero])
      ((4⁻¹ : ℝ) • a)) 0
    rw [translateWitt, show (4⁻¹ : ℝ) • (a + 16 • l) = (4⁻¹ : ℝ) • a + 4 • l by module]
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [e, ← mul_assoc, ← PiIExponential.ex_add, k, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      PiIExponential.sym_smul_left, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right, PiIExponential.sym_antisymm l]
    push_cast
    rw [show _ + _ = (0 : ℂ) by ring, PiIExponential.ex_zero, one_mul]
  · obtain ⟨U, d, hU⟩ := hEvalNeg n n0
    refine ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, d, fun a ha => ?_⟩
    obtain ⟨u1, hu1Spec, hUSpec⟩ := hU a ha
    have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
    refine ⟨⟨smul_up_eq_self hσ, u1⟩, ?_, fun b hb => (hUSpec b hb).trans (by rw [← p a, ← p b]; rfl)⟩
    beta_reduce
    rw [show ∀ x : V (Fin g), (4⁻¹ : ℝ) • 4 • x = x from fun x => by module]
    simp only [η, p]
    refine Eq.trans (congrArg σ ?_) ((congrFun hu1Spec 0).trans (mul_assoc _ _ _))
    have : point2 (0 : LayeredIndex (Fin g) 4) = 0 := by ext <;> simp [point2]
    rw [Transcendence.K.scaledTranslatedThetaChar, this, PiIExponential.translate_zero2, Nat.cast_smul_eq_nsmul]

variable (j) in
def Int (B : LinearMap.BilinForm ℝ (V (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, B a b = n

variable (j φ) in
def ThetaCompatible (B : LinearMap.BilinForm ℝ (V (Fin g))) (σ : RingAut ℂ) : Prop :=
  ∀ (n : ℕ) a b a' b', n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → GaloisMapsTo j φ σ a a' → GaloisMapsTo j φ σ b b' →
    σ (ex (16 * sym a b) ^ (2 * n)) = ex (B a' b') ^ (2 * n)

variable {B B' : LinearMap.BilinForm ℝ (V (Fin g))}

theorem pairing_consistent_of_linear_lift (hσ : ∀ z ∈ M, σ (e z) = e z) (hB : Int j B) (h : ∀ n : ℕ, n ≠ 0 →
    ∃ U : V (Fin g) →ₗ[ℝ] V (Fin g), ∀ a, j (n • a) = 0 → GaloisMapsTo j φ σ a (U a) ∧
      ∀ b, j (n • b) = 0 → σ (ex (16 * sym a b)) = ex (B (U a) (U b))) : ThetaCompatible j φ B σ := by
  intro n a b a' b' n0 ha hb m m'
  obtain ⟨U, hU⟩ := h n n0
  obtain ⟨x, hx⟩ := hB _ (related_sub_mem_ker m (hU a ha).1) _ ((nsmul_eq_zero_iff_of_related hσ m' n).1 hb)
  obtain ⟨y, hy⟩ := hB _ ((nsmul_eq_zero_iff_of_related hσ (hU a ha).1 n).1 ha) _ (related_sub_mem_ker m' (hU b hb).1)
  rw [map_pow, (hU a ha).2 b hb, ← ex_nat_mul, ← ex_nat_mul]
  simp only [map_nsmul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub] at hx hy
  simp only [nsmul_eq_mul] at hx hy
  refine (ex_eq_of_sub_even (x + y) ?_).symm
  have : ((n * (B a' b' - B (U a) (U b)) : ℝ) : ℂ) = (x + y : ℝ) := by
    rw [← hx, ← hy]
    congr 1
    ring
  push_cast at this ⊢
  linear_combination 2 * this

theorem consistent_pairing_unique (h : GaloisUniformization Ω j φ) (hσ : ∀ z ∈ M, σ (e z) = e z) (k : ThetaCompatible j φ B σ)
    (k' : ThetaCompatible j φ B' σ) : B = B' := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine bilin_eq_of_nsmul_basis_eq m0 fun i i' => ?_
  have h1 := hm _ (standard_product_basis_mem_lattice i)
  have h2 := hm _ (standard_product_basis_mem_lattice i')
  generalize m • standardProductBasis g i = x at h1
  generalize m • standardProductBasis g i' = y at h2
  obtain ⟨n, hn⟩ := exists_nat_gt |B x y - B' x y|
  have n1 : (0 : ℝ) < n := (abs_nonneg _).trans_lt hn
  have n0 : n ≠ 0 := by exact_mod_cast n1.ne'
  have c : ∀ x : V (Fin g), n • (n : ℝ)⁻¹ • x = x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n1.ne']
  obtain ⟨a, ha⟩ := (exists_related_image_and_preimage h hσ ((n : ℝ)⁻¹ • x)).2
  obtain ⟨b, hb⟩ := (exists_related_image_and_preimage h hσ ((n : ℝ)⁻¹ • y)).2
  have a1 := (nsmul_eq_zero_iff_of_related hσ ha n).2 (by rwa [c])
  have hEq := (nsmul_eq_zero_iff_of_related hσ hb n).2 (by rwa [c])
  have q := (k n a b _ _ n0 a1 hEq ha hb).symm.trans (k' n a b _ _ n0 a1 hEq ha hb)
  rw [← ex_nat_mul, ← ex_nat_mul] at q
  obtain ⟨z, hz⟩ := exists_int_of_ex_two_mul (r := (B x y - B' x y) / n) (mul_right_cancel₀
    (ex_ne_zero2 ((2 * n : ℕ) * (B' ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y) : ℝ))) (by
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0
      rw [← ex_add2, one_mul, ← q]
      congr 1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring))
  have : |(z : ℝ)| < 1 := by rwa [← hz, abs_div, abs_of_pos n1, div_lt_one n1]
  rw [Int.abs_lt_one_iff.1 (show |z| < 1 by exact_mod_cast this), Int.cast_zero,
    div_eq_zero_iff] at hz
  exact sub_eq_zero.1 (hz.resolve_right n1.ne')

theorem exists_root_of_pow_eq (h : GaloisUniformization Ω j φ) (n0 : n ≠ 0) (ha : j (n • a) = 0) (hb : j (n • b) = 0) :
    ∃ z, e z = ex (16 * sym a b) ^ (2 * n) := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_exists_shift.1 (h.ker.1 ha)
  obtain ⟨l', hl'⟩ := mem_lattice_iff_exists_shift.1 (h.ker.1 hb)
  have := sym_latticePoint l l'
  rw [hl, hl', ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left,
    sym_smul_right] at this
  refine mem_range_of_is_algebraic e (@IsAlgebraic.of_pow _ _ _ _ e.toAlgebra _ n (Nat.pos_of_ne_zero n0) ?_)
  rw [← pow_mul, ← ex_nat_mul, ex_eq_of_sub_even (t := 0) (16 * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) (by
    have := congrArg ((↑) : ℝ → ℂ) this
    push_cast at this ⊢
    linear_combination 32 * this), ex_zero]
  exact @isAlgebraic_one _ _ _ _ e.toAlgebra _

theorem left_independent_input_proof (h : GaloisUniformization Ω j φ) : {B | Int j B}.Countable := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine Set.Countable.mono (fun B k => ?_) (Set.Countable.preimage
    (f := fun (B : LinearMap.BilinForm ℝ (V (Fin g))) (i : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g)) =>
      B (m • standardProductBasis g i.1) (m • standardProductBasis g i.2)) (Set.countable_univ_pi fun _ =>
      Set.countable_range ((↑) : ℤ → ℝ)) fun B B' k => bilin_eq_of_nsmul_basis_eq m0 fun i i' => congrFun k (i, i'))
  intro i _
  obtain ⟨z, hz⟩ := k _ (hm _ (standard_product_basis_mem_lattice i.1)) _ (hm _ (standard_product_basis_mem_lattice i.2))
  exact ⟨z, hz.symm⟩

theorem exists_finset_standard_pairing_consistent (h : GaloisUniformization Ω j φ) : ∃ S : Finset AlgNumbers, ∀ γ : absoluteGaloisGroup M, (∀ z ∈ S, γ.1 z = z) →
    ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → ThetaCompatible j φ (hbStep g) σ := by
  have hFixesImage : ∀ {γ : absoluteGaloisGroup M} {σ : RingAut ℂ}, (∀ z, σ (e z) = e (γ.1 z)) → ∀ z ∈ M, σ (e z) = e z :=
    fun {γ σ} h z hz => by rw [h, γ.2 z hz]
  have := (left_independent_input_proof h).to_subtype
  have fin : ∀ (n : ℕ) a b, n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → ∃ S : Finset AlgNumbers,
      ∀ (γ γ' : absoluteGaloisGroup M) (σ σ' : RingAut ℂ), (∀ z, σ (e z) = e (γ.1 z)) →
      (∀ z, σ' (e z) = e (γ'.1 z)) → (∀ z ∈ S, γ'.1 z = γ.1 z) →
      (∀ a', GaloisMapsTo j φ σ a a' → GaloisMapsTo j φ σ' a a') ∧ (∀ b', GaloisMapsTo j φ σ b b' → GaloisMapsTo j φ σ' b b') ∧
        σ (ex (16 * sym a b) ^ (2 * n)) = σ' (ex (16 * sym a b) ^ (2 * n)) := fun n a b n0 ha hb => by
    classical
    obtain ⟨S, hS⟩ := related_determined_on_finset h n0 ha
    obtain ⟨S', hS'⟩ := related_determined_on_finset h n0 hb
    obtain ⟨z, hz⟩ := exists_root_of_pow_eq h n0 ha hb
    exact ⟨insert z (S ∪ S'), fun γ γ' σ σ' h₃ h₄ h₅ => ⟨hS σ σ' (hFixesImage h₃) (hFixesImage h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], hS' σ σ' (hFixesImage h₃) (hFixesImage h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], by rw [← hz, h₃, h₄, h₅ z (by simp)]⟩⟩
  obtain ⟨B, γ₀, S, -, k⟩ := exists_agreement_set_in_closed_cover (M := M) (ι := {B | Int j B}) ∅
    (fun B => {γ | ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → ThetaCompatible j φ B.1 σ})
    (fun γ _ => by
      obtain ⟨σ₀, h₀⟩ := exists_places_dvd_norm_prod_le e γ.1
      obtain ⟨B, F, a1, -, a2⟩ := conj h (hFixesImage h₀)
      refine ⟨⟨B, a1⟩, fun σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      obtain ⟨u₁, hMaxAtTriple, u₃⟩ := hS γ γ σ σ₀ hσ h₀ fun _ _ => rfl
      exact u₃.trans (pairing_consistent_of_linear_lift (hFixesImage h₀) a1 (fun n n0 => let ⟨U, _, k⟩ := a2 n n0
        ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) n a b a' b' n0 ha hb (u₁ _ m) (hMaxAtTriple _ m')))
    fun B γ _ q => by
      simp only [Set.mem_ofPred_eq, ThetaCompatible, not_forall] at q
      obtain ⟨σ, hσ, n, a, b, a', b', n0, ha, hb, m, m', q⟩ := q
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      refine ⟨S, fun γ' _ h₂ h₃ => ?_⟩
      obtain ⟨σ', h'⟩ := exists_places_dvd_norm_prod_le e γ'.1
      obtain ⟨u₁, hMaxAtTriple, u₃⟩ := hS γ γ' σ σ' hσ h' h₂
      exact q (u₃.trans (h₃ σ' h' n a b a' b' n0 ha hb (u₁ _ m) (hMaxAtTriple _ m')))
  refine ⟨S, fun γ hγ σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
  obtain ⟨σ₀, h₀⟩ := exists_places_dvd_norm_prod_le e γ₀.1
  obtain ⟨a'', q⟩ := (exists_related_image_and_preimage h (hFixesImage h₀) a').1
  obtain ⟨b'', q'⟩ := (exists_related_image_and_preimage h (hFixesImage h₀) b').1
  have e1 := k γ₀ (by simp) (fun _ _ => rfl) σ₀ h₀ n a' b' a'' b'' n0 ((nsmul_eq_zero_iff_of_related (hFixesImage hσ) m n).1 ha)
    ((nsmul_eq_zero_iff_of_related (hFixesImage hσ) m' n).1 hb) q q'
  have e2 := k (γ₀ * γ) (by simp) (fun z hz => congrArg γ₀.1 (hγ z hz)) (σ₀ * σ)
    (fun z => (congrArg σ₀ (hσ z)).trans (h₀ _)) n a b a'' b'' n0 ha hb (related_mul3 m q) (related_mul3 m' q')
  refine (σ₀.injective (e2.trans e1.symm)).trans ?_
  simp [hbStep]

end GaloisTorsion

open GaloisTorsion Transcendence.K.PiIExponential in
open IntegralBilinearForms (mem_lattice_iff_exists_shift standardProductBasis standard_product_basis_mem_lattice lattice_le_of_basis_mem2 hbStep bilin_eq_of_nsmul_basis_eq) in
theorem GaloisUniformization.extendedGroupLaw [NumberField M] {j : V (Fin g) →+ A} {φ : AbelianVarietyArithmetic.Invariant2 (e '' M) →* Module.End ℤ A}
    (h : GaloisUniformization Ω j φ) :
    ∃ S : Finset AlgNumbers, ∀ σ : AbelianVarietyArithmetic.Invariant2 (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), (∀ l ∈ standardLattice2 g, U l ∈ standardLattice2 g) ∧ ∀ a, n • a ∈ standardLattice2 g →
        φ σ (j a) = j (U a) ∧ σ.1 (thetaChar Ω a) = d * thetaChar Ω (U a) ∧
          ∀ b, n • b ∈ standardLattice2 g → σ.1 (ex (sym a b)) = ex (sym (U a) (U b)) := by
  classical
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨S₀, h₀⟩ := exists_finset_standard_pairing_consistent h
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by omega
  have c1 : ((2 * c : ℕ) : ℝ) ≠ 0 := by positivity
  have inv : ∀ {k : ℕ} (x : V (Fin g)), (k : ℝ) ≠ 0 → k • (k : ℝ)⁻¹ • x = x := fun x hk => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hk]
  choose S hS using fun i => related_determined_on_finset h (n := m * (2 * c))
    (a := ((2 * c : ℕ) : ℝ)⁻¹ • standardProductBasis g i) (by positivity) (by
      rw [mul_smul, inv _ c1]
      exact hm _ (standard_product_basis_mem_lattice i))
  refine ⟨S₀ ∪ Finset.univ.biUnion S, fun ⟨σ, h₁⟩ h₂ n n0 => ?_⟩
  obtain ⟨γ, hσ⟩ := exists_restriction_to_algebraic e (K := M) fun z hz => h₁ _ ⟨z, hz, rfl⟩
  have hγ (z) (hz : z ∈ S₀ ∪ Finset.univ.biUnion S) : γ.1 z = z :=
    e.injective ((hσ z).symm.trans (h₂ z hz))
  have hFixesImage : ∀ z ∈ M, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  obtain ⟨B, F, a1, a2, a3⟩ := conj h hFixesImage
  obtain rfl := consistent_pairing_unique h hFixesImage (pairing_consistent_of_linear_lift hFixesImage a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩)
    (h₀ γ (fun z hz => hγ z (Finset.mem_union_left _ hz)) σ hσ)
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  obtain ⟨U, d, hU⟩ := a3 (m * (n * (2 * c)) * 4) (by positivity)
  let Λ : AddSubgroup (V (Fin g)) := (standardLattice2 g).comap (nsmulAddMonoidHom (n * (2 * c)))
  have four : ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by
    simpa only [Nat.cast_ofNat] using inv (k := 4) x (by norm_num)
  have l1 : ∀ a ∈ Λ, j ((m * (n * (2 * c)) * 4) • (4 : ℝ)⁻¹ • a) = 0 := fun a ha => by
    rw [mul_smul, four, mul_smul]
    exact hm _ ha
  have hURel : ∀ a ∈ Λ, GaloisMapsTo j φ σ a (U a) := fun a ha => (hU a (by
    rw [mul_smul, smul_comm, map_nsmul, mul_smul, hm ((n * (2 * c)) • a) ha, smul_zero])).1
  have hDivMem : ∀ {k : ℕ} a, k ∣ n * (2 * c) → k • a ∈ standardLattice2 g → a ∈ Λ := fun a ⟨r, hr⟩ ha => by
    change (n * (2 * c)) • a ∈ standardLattice2 g
    rw [hr, mul_comm, mul_smul]
    exact nsmul_mem ha r
  have u0 : ∀ i, ((2 * c : ℕ) : ℝ)⁻¹ • (U (standardProductBasis g i) - standardProductBasis g i) ∈ standardLattice2 g := fun i => by
    have := h.ker.1 (related_sub_mem_ker (hURel _ (hDivMem _ (dvd_mul_left _ _) ((inv _ c1).symm ▸ standard_product_basis_mem_lattice i)))
      (hS i 1 σ (fun _ _ => rfl) hFixesImage (fun z hz => ((hσ z).trans (congrArg e (hγ z
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))))).symm) _
        (galoisMapsTo_one _)))
    rwa [map_smul, ← smul_sub] at this
  have u1 : ∀ l, ∃ l', U (localShiftPoint l) = localShiftPoint l + ((2 * c : ℕ) : ℝ) • localShiftPoint l' := fun l => by
    obtain ⟨l', e⟩ := mem_lattice_iff_exists_shift.1 (lattice_le_of_basis_mem2 (G := (standardLattice2 g).comap
      (((2 * c : ℕ) : ℝ)⁻¹ • (U - LinearMap.id)).toAddMonoidHom) u0 (mem_lattice_iff_exists_shift.2 ⟨l, rfl⟩))
    exact ⟨l', by
      rw [e]
      exact eq_add_of_sub_eq' (smul_inv_smul₀ c1 _).symm⟩
  have hSymEq : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (ex (sym a b)) = ex (sym (U a) (U b)) := fun a ha b hb => by
    have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [hbStep, LinearMap.mk₂_apply] at this
    simp only [map_smul, sym_smul_left, sym_smul_right] at this
    convert this using 3 <;> push_cast <;> ring
  have : NeZero c := ⟨c0⟩
  obtain ⟨d', hd⟩ := ThetaConjugation.exists_scalar_map_thetaChar_eq (σ := σ) (m := c) h.sg h.sg (hc ▸ ⟨8 * m, by ring⟩) h.sg.holomorphic f1
    h.sg.thetaChar_ne_zero (fun l => by
      rw [← Int.cast_natCast, ← latticePoint_zsmul, h.sg.translate_lattice_thetaChar, Even.neg_one_zpow ⟨8 * m * c * (l.1 ⬝ᵥ l.2), by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc]
        push_cast
        ring⟩, one_smul])
    (fun l => by
      rw [Nat.cast_smul_eq_nsmul, hc, mul_smul]
      exact f2 _ (hm _ (mem_lattice_iff_exists_shift.2 ⟨l, rfl⟩))) U Λ (c := d)
    (fun l => (u1 l).elim fun l' e => ⟨(c : ℤ) • l', by
      rw [e, latticePoint_add, latticePoint_zsmul, latticePoint_zsmul, smul_smul]
      push_cast
      rfl⟩)
    (fun l l' e => (u1 l).elim fun l'' e' => ⟨l' + (-2 : ℤ) • l'', by
      rw [latticePoint_add, latticePoint_zsmul, smul_add, ← e, e']
      push_cast
      module⟩)
    (fun a ha => by
      have := (hU _ (l1 a ha)).2.1
      rwa [← map_nsmul, four] at this) hSymEq
    (fun l => hDivMem _ (one_dvd _) (by simpa using mem_lattice_iff_exists_shift.2 ⟨l, rfl⟩))
    fun b => hDivMem (k := c) _ ⟨n * 2, by ring⟩ ((equivariant b).elim fun l e =>
      mem_lattice_iff_exists_shift.2 ⟨l, by rw [← e, Nat.cast_smul_eq_nsmul]⟩)
  have hNMem : ∀ a, n • a ∈ standardLattice2 g → a ∈ Λ := fun a => hDivMem a (dvd_mul_right _ _)
  refine ⟨U, d', fun l hl => ?_, fun a ha => ⟨(hURel a (hNMem a ha)).2, hd a (hNMem a ha),
    fun b hb => hSymEq a (hNMem a ha) b (hNMem b hb)⟩⟩
  obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_shift.1 hl
  obtain ⟨l', e⟩ := u1 l
  rw [e, Nat.cast_smul_eq_nsmul]
  exact add_mem hl (nsmul_mem (mem_lattice_iff_exists_shift.2 ⟨l', rfl⟩) _)

end Jacobian2.J
