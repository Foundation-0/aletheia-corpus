/- Reading edition
Factors Jacobian matrices of derivations through block and elementary column matrices and
computes their determinants, deriving how Jacobian determinants and volume forms transform
under scaled automorphisms.
-/

import Mathlib
import P.PureShimura.V.ValuedFieldChartsAndDerivationBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModPFrobenius
open PureShimura2.MatrixGroup

theorem derivation_sum_smul_apply5 {F : Type} [Field F] {ι : Type} (s : Finset ι) (r : ι → F)
    (e : ι → Derivation ℤ F F) (x : F) :
    (∑ a ∈ s, r a • e a) x = ∑ a ∈ s, r a * e a x := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
    smul_eq_mul]

theorem exists_coeffs_derivation_pullback {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Derivation ℤ Ω Ω) :
    ∃ c : Fin n → Ω, ∀ f : F, D (φ f) = ∑ a, c a * φ (d a f) := by
  letI : Algebra F Ω := φ.toAlgebra
  let Λ : KaehlerDifferential ℤ F →ₗ[F] (Fin n → F) :=
    LinearMap.pi fun a => (d a).liftKaehlerDifferential
  have hΛ : ∀ f : F, Λ (KaehlerDifferential.D ℤ F f) = fun a => d a f := by
    intro f; funext a
    simp only [Λ, LinearMap.pi_apply, Derivation.liftKaehlerDifferential_comp_D]
  have hKerLambda : LinearMap.ker Λ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ω hω
    have hDualVanishes : ∀ μ : Module.Dual F (KaehlerDifferential ℤ F), μ ω = 0 := by
      intro μ
      have hμ : μ = ∑ a, d.repr (μ.compDer (KaehlerDifferential.D ℤ F)) a •
          (d a).liftKaehlerDifferential := by
        refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation ℤ F) (fun x => ?_)
        have h1 : μ (KaehlerDifferential.D ℤ F x) = (μ.compDer (KaehlerDifferential.D ℤ F)) x := rfl
        conv_lhs => rw [h1, ← d.sum_repr (μ.compDer (KaehlerDifferential.D ℤ F))]
        rw [derivation_sum_smul_apply5, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
      rw [hμ, LinearMap.sum_apply]
      refine Finset.sum_eq_zero (fun a _ => ?_)
      rw [LinearMap.smul_apply]
      have e : (d a).liftKaehlerDifferential ω = Λ ω a := rfl
      rw [e, hω]; simp
    first
    | exact (Module.forall_dual_apply_eq_zero_iff F ω).1 hDualVanishes
    | exact (Module.forall_dual_apply_eq_zero_iff F).1 hDualVanishes
    | exact Module.eq_zero_of_forall_dual_eq_zero F hDualVanishes
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective Λ hKerLambda
  let δ : Derivation ℤ F Ω := D.compAlgebraMap F
  refine ⟨fun a => δ.liftKaehlerDifferential (G (Pi.single a 1)), fun f => ?_⟩
  have e1 : D (φ f) = δ.liftKaehlerDifferential (KaehlerDifferential.D ℤ F f) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]; rfl
  have e2 : KaehlerDifferential.D ℤ F f = G (Λ (KaehlerDifferential.D ℤ F f)) :=
    (LinearMap.congr_fun hG (KaehlerDifferential.D ℤ F f)).symm
  have hSingleExpansion : (fun a => d a f) = ∑ a, d a f • (Pi.single a (1 : F) : Fin n → F) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  rw [e1, e2, hΛ, hSingleExpansion, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, map_smul, Algebra.smul_def]
  exact mul_comm _ _

def shearBlockMatrix {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons 1 v : Fin (n + 1) → Ω)
    (fun a => (Fin.cons 0 (fun b => y * P a b) : Fin (n + 1) → Ω)) : Fin (n + 1) → Fin (n + 1) → Ω)

def elementaryColumnMatrix {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of (Fin.cons (Fin.cons q (fun _ => 0) : Fin (n + 1) → Ω)
    (fun a => (Fin.cons (w a) (fun b => if a = b then 1 else 0) : Fin (n + 1) → Ω)) :
      Fin (n + 1) → Fin (n + 1) → Ω)

def consColumnMatrix {Ω : Type} [Field Ω] {n : ℕ} (u : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Ω :=
  Matrix.of fun i => (Fin.cons (u i) (c i) : Fin (n + 1) → Ω)

theorem det_shearBlockMatrix {Ω : Type} [Field Ω] {n : ℕ} (y : Ω) (v : Fin n → Ω) (P : Matrix (Fin n) (Fin n) Ω) :
    (shearBlockMatrix y v P).det = y ^ n * P.det := by
  have h0 : ∀ i : Fin n, shearBlockMatrix y v P i.succ 0 = 0 := by intro i; simp [shearBlockMatrix]
  have hs : (shearBlockMatrix y v P).submatrix (Fin.succAbove 0) Fin.succ = y • P := by
    ext a b; simp [shearBlockMatrix, Fin.succAbove_zero]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_smul,
    Fintype.card_fin]
  simp [shearBlockMatrix]

theorem det_elementaryColumnMatrix {Ω : Type} [Field Ω] {n : ℕ} (q : Ω) (w : Fin n → Ω) : (elementaryColumnMatrix q w).det = q := by
  have h0 : ∀ j : Fin n, elementaryColumnMatrix q w 0 j.succ = 0 := by intro j; simp [elementaryColumnMatrix]
  have hs : (elementaryColumnMatrix q w).submatrix Fin.succ (Fin.succAbove 0) = 1 := by
    ext a b; simp [elementaryColumnMatrix, Fin.succAbove_zero, Matrix.one_apply]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Matrix.det_one]
  simp [elementaryColumnMatrix]

theorem consColumnMatrix_update_eq_mul {Ω : Type} [Field Ω] {n : ℕ} (u u' : Fin (n + 1) → Ω) (c : Fin (n + 1) → Fin n → Ω)
    (q : Ω) (w : Fin n → Ω) (hu : ∀ i, u' i = u i * q + ∑ a, c i a * w a) :
    consColumnMatrix u' c = consColumnMatrix u c * elementaryColumnMatrix q w := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [consColumnMatrix, elementaryColumnMatrix, hu]
  · simp [consColumnMatrix, elementaryColumnMatrix]

theorem jacobian_factorization {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Fin n → Derivation ℤ F F) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (c : Fin (n + 1) → Fin n → Ω) (hc : ∀ i f, D i (φ f) = ∑ a, c i a * φ (d a f))
    (Z : Fin (n + 1) → Ω) (s : Fin n → F) (hDataZ : ∀ b, Z b.succ = Z 0 * φ (s b)) :
    (Matrix.of fun i b => D i (Z b)) = consColumnMatrix (fun i => D i (Z 0)) c *
      shearBlockMatrix (Z 0) (fun b => φ (s b)) ((Matrix.of fun a b => d a (s b)).map φ) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun b => ?_) j
  · simp [consColumnMatrix, shearBlockMatrix]
  · simp only [consColumnMatrix, shearBlockMatrix, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Matrix.map_apply]
    rw [hDataZ b, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have e : ∀ x : Fin n, c i x * (Z 0 * φ (d x (s b))) = Z 0 * (c i x * φ (d x (s b))) :=
      fun x => by ring
    simp only [e]
    ring

theorem jacobian_det_transform {F Ω : Type} [Field F] [Field Ω] (φ : F →+* Ω) {n : ℕ}
    (d : Module.Basis (Fin n) F (Derivation ℤ F F)) (D : Fin (n + 1) → Derivation ℤ Ω Ω)
    (Y Y' : Fin (n + 1) → Ω) (t t' : Fin n → F) (r : F)
    (ht : ∀ b, φ (t b) = Y b.succ / Y 0) (ht' : ∀ b, φ (t' b) = Y' b.succ / Y' 0)
    (hr : φ r = Y' 0 / Y 0) (h1 : (Matrix.of fun i b => D i (Y b)) = 1) :
    Y' 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det =
      Y 0 ^ (n + 1) * φ (Matrix.of fun a b => d a (t b)).det *
        (Matrix.of fun i b => D i (Y' b)).det := by
  have hYZeroNe : Y 0 ≠ 0 := by
    intro h0
    have e := congrFun (congrFun h1 0) 0
    simp [h0] at e
  choose c hc using fun i => exists_coeffs_derivation_pullback φ d (D i)
  have key : ∀ (Z : Fin (n + 1) → Ω) (s : Fin n → F), Z 0 ≠ 0 → (∀ b, φ (s b) = Z b.succ / Z 0) →
      (Matrix.of fun i b => D i (Z b)).det =
        (consColumnMatrix (fun i => D i (Z 0)) c).det * (Z 0 ^ n * φ (Matrix.of fun a b => d a (s b)).det) := by
    intro Z s hZZeroNe hs
    have hDataZ : ∀ b, Z b.succ = Z 0 * φ (s b) := by
      intro b; rw [hs b, mul_div_left_comm, div_self hZZeroNe, mul_one]
    rw [jacobian_factorization φ d D c hc Z s hDataZ, Matrix.det_mul, det_shearBlockMatrix, RingHom.map_det]
    rfl
  have hYDetEq := key Y t hYZeroNe ht
  rw [h1, Matrix.det_one] at hYDetEq
  by_cases hYPrime : Y' 0 = 0
  · have hz : (Matrix.of fun i b => D i (Y' b)).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 0 (fun i => by simp [hYPrime])
    rw [hz, hYPrime]; simp
  · have hYPrimeZero : Y' 0 = Y 0 * φ r := by rw [hr, mul_div_left_comm, div_self hYZeroNe, mul_one]
    have hKeyPrime := key Y' t' hYPrime ht'
    have hGK : consColumnMatrix (fun i => D i (Y' 0)) c =
        consColumnMatrix (fun i => D i (Y 0)) c * elementaryColumnMatrix (φ r) (fun a => Y 0 * φ (d a r)) := by
      apply consColumnMatrix_update_eq_mul
      intro i
      show D i (Y' 0) = D i (Y 0) * φ r +  ∑ a, c i a * (Y 0 * φ (d a r))
      rw [hYPrimeZero, Derivation.leibniz, hc i, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
      have e : ∀ x : Fin n, c i x * (Y 0 * φ (d x r)) = Y 0 * (c i x * φ (d x r)) :=
        fun x => by ring
      simp only [e]; ring
    rw [hGK, Matrix.det_mul, det_elementaryColumnMatrix] at hKeyPrime
    rw [hKeyPrime, hYPrimeZero]
    linear_combination ((Y 0 * φ r) ^ (n + 1) * φ (Matrix.of fun a b => d a (t' b)).det) * hYDetEq

theorem eq_of_ev_eq (T : AuxiliaryBounds) {f f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := by
  by_contra hNonzero
  have h0 : f - f' ≠ 0 := sub_ne_zero.mpr hNonzero
  have hl : LinearIndepOn AlgNumbers id ({f - f'} : Set T.R) := by
    first
    | exact LinearIndepOn.singleton h0
    | exact (linearIndepOn_singleton_iff AlgNumbers).mpr h0
  have hc := T.ind _ hl
  have hz : (fun x => T.ev x (f - f')) = 0 := by funext x; simp [map_sub, h x]
  exact LinearIndependent.ne_zero (⟨f - f', Set.mem_singleton _⟩ : ({f - f'} : Set T.R)) hc hz

theorem isHomogeneous_map_of_twist (T : AuxiliaryBounds) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[AlgNumbers] T.R} (hP : encodedChartWitness s g Φ) {j : ℕ} {f : T.R}
    (hf : T.extendedDegree j f) : T.extendedDegree j (Φ f) := by
  intro u x
  show T.ev (u • x) (Φ f) = u.1 ^ j * T.ev x (Φ f)
  rw [hP (u • x) f, hP x f, T.stabilizer_proj_eq_of_cond_indep g u x, smul_smul, mul_comm s u, ← smul_smul]
  exact hf u (s • g • x)

theorem ratio_homogeneous_mem_range (T : AuxiliaryBounds) {j : ℕ} {p q : T.R} (hp : T.extendedDegree j p) (hq : T.extendedDegree j q) :
    T.ι p / T.ι q ∈ T.φ.range := (T.mem_const_range_iff _).2 ⟨j, p, q, hp, hq, rfl⟩

theorem ext_algebraMap2 (T : AuxiliaryBounds) (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := by
  first
  | exact IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f
  | simp [AuxiliaryBounds.ext, IsFractionRing.ringEquivOfRingEquiv_algebraMap]

theorem ext_div2 (T : AuxiliaryBounds) (Φ : T.R ≃+* T.R) (p q : T.R) :
    T.ext Φ (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := by
  rw [map_div₀, ext_algebraMap2, ext_algebraMap2]

theorem ext_algEquiv_algebraMap (T : AuxiliaryBounds) (Φ : T.R ≃ₐ[AlgNumbers] T.R) (f : T.R) :
    T.ext Φ.toRingEquiv (T.ι f) = T.ι (Φ f) := ext_algebraMap2 T _ f

theorem ext_algEquiv_div (T : AuxiliaryBounds) (Φ : T.R ≃ₐ[AlgNumbers] T.R) (p q : T.R) :
    T.ext Φ.toRingEquiv (T.ι p / T.ι q) = T.ι (Φ p) / T.ι (Φ q) := ext_div2 T _ p q

theorem scaling_homogeneous_eq_smul (T : AuxiliaryBounds) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : AlgNumbers}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) {j : ℕ} {f : T.R}
    (hf : T.extendedDegree j f) : Ψ f = algebraMap AlgNumbers T.R (a ^ j) * f := by
  apply eq_of_ev_eq T
  intro x
  rw [hΨ, map_mul (T.ev x), AlgHom.commutes, show T.ev (s • x) f = s.1 ^ j * T.ev x f from hf s x]
  simp [ha]

theorem ext_fixes_degreeZero (T : AuxiliaryBounds) (Ψ : T.R ≃+* T.R) {s : ℂˣ} {a : AlgNumbers}
    (hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f) (ha : a.1 = s.1) :
    ∀ y ∈ T.φ.range, T.ext Ψ y = y := by
  intro y hy
  obtain ⟨j, p, q, hp, hq, rfl⟩ := (T.mem_const_range_iff y).1 hy
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact s.ne_zero (by rw [← ha]; rfl)
  have hNonzero : T.ι (algebraMap AlgNumbers T.R (a ^ j)) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω),
      map_ne_zero_iff _ (algebraMap AlgNumbers T.R).injective]
    exact pow_ne_zero _ ha0
  rw [ext_div2, scaling_homogeneous_eq_smul T Ψ hΨ ha hp, scaling_homogeneous_eq_smul T Ψ hΨ ha hq, map_mul T.ι, map_mul T.ι,
    mul_div_mul_left _ _ hNonzero]

theorem ext_volume_transform (T : AuxiliaryBounds) {s : ℂˣ} {g : T.G} {Φ : T.R ≃ₐ[AlgNumbers] T.R} {a : AlgNumbers} (hC : T.IsCanonicalAction)
    (hP : encodedChartWitness s g Φ) (ha : a.1 = s.1) (t t'' : Fin T.n → T.F)
    (ht : ∀ b, T.φ (t'' b) = T.ext Φ.toRingEquiv (T.φ (t b))) :
    T.ext Φ.toRingEquiv (T.detPowerForm t) = algToOmega T a * T.detPowerForm t'' := by
  let Ψ : T.R ≃+* T.R := (T.ρ g).toRingEquiv.trans Φ.toRingEquiv
  have hΨ : ∀ x f, T.ev x (Ψ f) = T.ev (s • x) f := by
    intro x f
    show T.ev x (Φ (T.ρ g f)) = _
    rw [hP x (T.ρ g f), ← T.stabilizer_proj_eq_of_cond_indep g s x, T.ev_smul_action]
  have hinv : ∀ f, T.ρ g (T.ρ g⁻¹ f) = f := by
    intro f
    first
    | simp
    | (show (T.ρ g * T.ρ g⁻¹) f = f; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
  have hcomp : ∀ ω, T.ext Φ.toRingEquiv ω = T.ext Ψ (T.ext (T.ρ g⁻¹).toRingEquiv ω) := by
    intro ω
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) ω
    rw [ext_div2, ext_div2, ext_div2]
    show T.ι (Φ p) / T.ι (Φ q) = T.ι (Φ (T.ρ g (T.ρ g⁻¹ p))) / T.ι (Φ (T.ρ g (T.ρ g⁻¹ q)))
    rw [hinv, hinv]
  obtain ⟨-, hInvCondition, hc3⟩ := hC g⁻¹
  have hfix := ext_fixes_degreeZero T Ψ hΨ ha
  have hExtMemRange : ∀ b, T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (t b)) ∈ T.φ.range := by
    intro b
    obtain ⟨j, p, q, hp, hq, e⟩ := (T.mem_const_range_iff _).1 (RingHom.mem_range_self T.φ (t b))
    rw [e, ext_div2]
    exact ratio_homogeneous_mem_range T (hInvCondition j p hp) (hInvCondition j q hq)
  have hvol : T.detPowerForm t'' = T.ext (T.ρ g⁻¹).toRingEquiv (T.detPowerForm t) :=
    hc3 t t'' fun b => by rw [ht b, hcomp, hfix _ (hExtMemRange b)]
  rw [hcomp, ← hvol]
  simp only [AuxiliaryBounds.detPowerForm]
  rw [map_mul (T.ext Ψ), ext_algebraMap2, hfix _ (RingHom.mem_range_self T.φ _),
    scaling_homogeneous_eq_smul T Ψ hΨ ha T.hNeZeroUnit.2, pow_one, map_mul T.ι]
  exact mul_assoc _ _ _

theorem polynomial_relations_of_derivations : existsUnitJacobianMinor := by
  intro T m m' s g Φ s' g' Φ' a a' hC hP hP' ha ha' I I' D hD
  have hz : ∀ b, T.extendedDegree 1 (Φ (m.z (I b))) := fun b => isHomogeneous_map_of_twist T hP (m.hOneLeZ2 _)
  have hz' : ∀ b, T.extendedDegree 1 (Φ' (m'.z (I' b))) := fun b => isHomogeneous_map_of_twist T hP' (m'.hOneLeZ2 _)
  choose t ht using fun b : Fin T.n => RingHom.mem_range.1 (ratio_homogeneous_mem_range T (m.hOneLeZ2 (I b.succ)) (m.hOneLeZ2 (I 0)))
  choose t' ht' using fun b : Fin T.n =>
    RingHom.mem_range.1 (ratio_homogeneous_mem_range T (m'.hOneLeZ2 (I' b.succ)) (m'.hOneLeZ2 (I' 0)))
  choose u hu using fun b : Fin T.n => RingHom.mem_range.1 (ratio_homogeneous_mem_range T (hz b.succ) (hz 0))
  choose u' hu' using fun b : Fin T.n => RingHom.mem_range.1 (ratio_homogeneous_mem_range T (hz' b.succ) (hz' 0))
  obtain ⟨r, hr⟩ := RingHom.mem_range.1 (ratio_homogeneous_mem_range T (hz' 0) (hz 0))
  have hJImage : T.ι (Φ (m.J I)) = algToOmega T a * (T.ι (Φ (m.z (I 0))) ^ (T.k * (T.n + 1)) * T.detPowerForm u) := by
    have e := congrArg (T.ext Φ.toRingEquiv) (m.jac I t ht)
    rw [ext_algEquiv_algebraMap, map_mul (T.ext Φ.toRingEquiv), map_pow (T.ext Φ.toRingEquiv), ext_algEquiv_algebraMap,
      ext_volume_transform T hC hP ha t u (fun b => by rw [hu b, ht b, ext_algEquiv_div])] at e
    rw [e]; ring
  have hJ' : T.ι (Φ' (m'.J I')) =
      algToOmega T a' * (T.ι (Φ' (m'.z (I' 0))) ^ (T.k * (T.n + 1)) * T.detPowerForm u') := by
    have e := congrArg (T.ext Φ'.toRingEquiv) (m'.jac I' t' ht')
    rw [ext_algEquiv_algebraMap, map_mul (T.ext Φ'.toRingEquiv), map_pow (T.ext Φ'.toRingEquiv), ext_algEquiv_algebraMap,
      ext_volume_transform T hC hP' ha' t' u' (fun b => by rw [hu' b, ht' b, ext_algEquiv_div])] at e
    rw [e]; ring
  have core := jacobian_det_transform T.φ T.d D (fun b => T.ι (Φ (m.z (I b)))) (fun b => T.ι (Φ' (m'.z (I' b))))
    u u' r hu hu' hr hD
  beta_reduce at core
  have hk := congrArg (· ^ T.k) core
  simp only [mul_pow] at hk
  rw [hJImage, hJ']
  simp only [AuxiliaryBounds.detPowerForm, map_mul T.φ, map_pow T.φ]
  rw [pow_mul', pow_mul']
  linear_combination (algToOmega T a * algToOmega T a' * T.ι T.ν * T.φ ↑T.h) * hk

end PureShimura2.ModPFrobenius
