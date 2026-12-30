module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.Steinberg
public import AbcConjecture.Foundations.HarderNarasimhan.SteinbergExtension.Specialization

@[expose] public section

open scoped TensorProduct BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.SteinbergExtension
open Matrix
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def pushUnits (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : (P ⊗[K] A)ˣ →* (R ⊗[K] A)ˣ :=
  Units.map (push A φ : P ⊗[K] A →* R ⊗[K] A)

def const (R : Type) [CommRing R] [Algebra K R] : Aˣ →* (R ⊗[K] A)ˣ :=
  Units.map ((Algebra.TensorProduct.includeRight : A →ₐ[K] R ⊗[K] A) : A →* R ⊗[K] A)

@[simp] theorem coe_pushUnits (φ : P →ₐ[K] R) (z : (P ⊗[K] A)ˣ) : (pushUnits A φ z).1 = push A φ z.1 := rfl
@[simp] theorem coe_const (a : Aˣ) : (const (K := K) R a).1 = (1 : R) ⊗ₜ a.1 := rfl

theorem Sep.units_ext_of_pushUnits_eq (hP : Sep K P) {z z' : (P ⊗[K] A)ˣ} (h : ∀ φ : P →ₐ[K] K, pushUnits A φ z = pushUnits A φ z') : z = z' :=
  Units.ext (hP.ext fun φ => congrArg Units.val (h φ))

structure OnePar (K A : Type) [Field K] [Ring A] [Algebra K A] where
  N : ℕ
  U : ℕ → A
  e : K → Aˣ
  e_add : ∀ a b, e (a + b) = e a * e b
  e_eq : ∀ a, (e a).1 = ∑ l ∈ Finset.range N, a ^ l • U l

namespace OnePar
variable (p : OnePar K A)

def ser (α : R) : R ⊗[K] A := ∑ l ∈ Finset.range p.N, (α ^ l) ⊗ₜ p.U l

theorem push_ser (φ : P →ₐ[K] R) (α : P) : push A φ (p.ser α) = p.ser (φ α) := by
  simp [ser, map_sum]

theorem ser_base (a : K) : (p.ser (algebraMap K R a) : R ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := by
  rw [p.e_eq, TensorProduct.tmul_sum, ser]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, ← map_pow, Algebra.algebraMap_eq_smul_one]

theorem ser_self (a : K) : (p.ser a : K ⊗[K] A) = 1 ⊗ₜ (p.e a).1 := p.ser_base a

theorem ser_zero : (p.ser (0 : R) : R ⊗[K] A) = 1 := by
  have h : p.e 0 = 1 := by simpa using p.e_add 0 0
  have := p.ser_base (R := R) 0
  rwa [map_zero, h] at this

theorem ser_add [Infinite K] (a b : R) : (p.ser (a + b) : R ⊗[K] A) = p.ser a * p.ser b := by
  obtain ⟨φ, -, -, a', b', -, -, rfl, rfl⟩ := exists_generic (K := K) 1 1 a b
  have : (p.ser (a' + b') : Gen K ⊗[K] A) = p.ser a' * p.ser b' := sep_gen.ext fun ψ => by
    simp [push_ser, ser_self, p.e_add]
  simpa [push_ser] using congrArg (push A φ) this

def unit [Infinite K] (α : R) : (R ⊗[K] A)ˣ :=
  ⟨p.ser α, p.ser (-α), by rw [← ser_add, add_neg_cancel, ser_zero], by rw [← ser_add, neg_add_cancel, ser_zero]⟩

variable [Infinite K]
@[simp] theorem coe_unit (α : R) : (p.unit α).1 = p.ser α := rfl
theorem unit_add (a b : R) : p.unit (a + b) = p.unit a * p.unit b := Units.ext (p.ser_add a b)
theorem pushUnits_unit (φ : P →ₐ[K] R) (α : P) : pushUnits A φ (p.unit α) = p.unit (φ α) := Units.ext (p.push_ser φ α)
theorem unit_base (a : K) : p.unit (algebraMap K R a) = const R (p.e a) := Units.ext (p.ser_base a)
theorem unit_self (a : K) : p.unit a = const K (p.e a) := p.unit_base a
end OnePar

def weylOfUnit {G : Type} [Group G] (u v : R → G) (t : Rˣ) : G := u t * v (-(t⁻¹ : Rˣ)) * u t

theorem weyl_eq {F G : Type} [Field F] [Group G] (u v : F → G) (t : Fˣ) : weyl u v t = weylOfUnit u v t := by
  simp [weyl, weylOfUnit]

theorem sl_ext {g h : SpecialLinearGroup (Fin 2) R} (e : (g : Matrix (Fin 2) (Fin 2) R) = h) : g = h :=
  Subtype.ext e
theorem coe_lowerM (a : R) : (lowerM a : Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl
theorem coe_upperM (a : R) : (upperM a : Matrix (Fin 2) (Fin 2) R) = !![1, a; 0, 1] := rfl
theorem coe_diagonalMatrix (t : Rˣ) : (diagonalSL2 t : Matrix (Fin 2) (Fin 2) R) = !![((t⁻¹ : Rˣ) : R), 0; 0, (t : R)] := rfl

theorem lowerM_add (a b : R) : lowerM (a + b) = lowerM a * lowerM b := by
  apply sl_ext
  simp [coe_lowerM]

theorem upperM_add (a b : R) : upperM (a + b) = upperM a * upperM b := by
  apply sl_ext
  simp [coe_upperM, add_comm]

theorem map_lowerM (f : P →+* R) (a : P) : SpecialLinearGroup.map f (lowerM a) = lowerM (f a) := by
  apply sl_ext
  change (!![1, 0; a, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, 0; f a, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem map_upperM (f : P →+* R) (a : P) : SpecialLinearGroup.map f (upperM a) = upperM (f a) := by
  apply sl_ext
  change (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) P).map f = !![1, f a; 0, 1]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem coe_weylOfUnit (t : Rˣ) : ((weylOfUnit lowerM upperM t : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
    !![0, -((t⁻¹ : Rˣ) : R); (t : R), 0] := by
  simp [weylOfUnit, coe_lowerM, coe_upperM]

theorem weylOfUnit_mul_lower (t : Rˣ) (a : R) :
    weylOfUnit lowerM upperM t * lowerM a = upperM (-a * (t⁻¹ : Rˣ) ^ 2) * weylOfUnit lowerM upperM t := by
  apply sl_ext
  simp [coe_weylOfUnit, coe_lowerM, coe_upperM, pow_two, mul_assoc, mul_comm a]

theorem weylOfUnit_mul_upper (t : Rˣ) (b : R) :
    weylOfUnit lowerM upperM t * upperM b = lowerM (-(t ^ 2 * b)) * weylOfUnit lowerM upperM t := by
  apply sl_ext
  have : (t : R) ^ 2 * b * (t⁻¹ : Rˣ) = t * b := by
    rw [pow_two, mul_right_comm, Units.mul_inv_cancel_right]
  simp [coe_weylOfUnit, coe_lowerM, coe_upperM, this]

theorem weylOfUnit_mul_inv_eq_diagonal (t : Rˣ) : weylOfUnit lowerM upperM t * (weylOfUnit lowerM upperM 1)⁻¹ = diagonalSL2 t := by
  rw [mul_inv_eq_iff_eq_mul]
  apply sl_ext
  simp [coe_weylOfUnit, coe_diagonalMatrix]

theorem diagonalMatrix_mul (s t : Rˣ) : diagonalSL2 (s * t) = diagonalSL2 s * diagonalSL2 t := by
  apply sl_ext
  simp [coe_diagonalMatrix, mul_comm]

structure Rep (K A : Type) [Field K] [Ring A] [Algebra K A] where
  ρ : SpecialLinearGroup (Fin 2) K →* Aˣ
  u : OnePar K A
  v : OnePar K A
  u_e : ∀ a, u.e a = ρ (lowerM a)
  v_e : ∀ a, v.e a = ρ (upperM a)

namespace Rep
variable [Infinite K] (r : Rep K A)

def n₀ (t : Rˣ) : (R ⊗[K] A)ˣ := weylOfUnit r.u.unit r.v.unit t

theorem pushUnits_weylElement (φ : P →ₐ[K] R) (t : Pˣ) : pushUnits A φ (r.n₀ t) = r.n₀ (Units.map (φ : P →* R) t) := by
  simp [n₀, weylOfUnit, OnePar.pushUnits_unit]

theorem n₀_self (t : Kˣ) : r.n₀ t = const K (r.ρ (weylOfUnit lowerM upperM t)) := by
  simp only [n₀, weylOfUnit, OnePar.unit_self, r.u_e, r.v_e, map_mul]

theorem n₀_u (t : Rˣ) (a : R) : r.n₀ t * r.u.unit a = r.v.unit (-a * (t⁻¹ : Rˣ) ^ 2) * r.n₀ t := by
  obtain ⟨φ, -, t', a', -, -, rfl, rfl, -⟩ := exists_generic (K := K) 1 t a 0
  have : r.n₀ t' * r.u.unit a' = r.v.unit (-a' * (t'⁻¹ : (Gen K)ˣ) ^ 2) * r.n₀ t' := sep_gen.units_ext_of_pushUnits_eq fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (weylOfUnit_mul_lower (Units.map (ψ : Gen K →* K) t') (ψ a'))
    simpa [pushUnits_weylElement, OnePar.pushUnits_unit, n₀_self, OnePar.unit_self, r.u_e, r.v_e] using this
  simpa [pushUnits_weylElement, OnePar.pushUnits_unit] using congrArg (pushUnits A φ) this

theorem n₀_v (t : Rˣ) (b : R) : r.n₀ t * r.v.unit b = r.u.unit (-(t ^ 2 * b)) * r.n₀ t := by
  obtain ⟨φ, -, t', b', -, -, rfl, rfl, -⟩ := exists_generic (K := K) 1 t b 0
  have : r.n₀ t' * r.v.unit b' = r.u.unit (-(t' ^ 2 * b')) * r.n₀ t' := sep_gen.units_ext_of_pushUnits_eq fun ψ => by
    have := congrArg (fun g => const (K := K) K (r.ρ g)) (weylOfUnit_mul_upper (Units.map (ψ : Gen K →* K) t') (ψ b'))
    simpa [pushUnits_weylElement, OnePar.pushUnits_unit, n₀_self, OnePar.unit_self, r.u_e, r.v_e] using this
  simpa [pushUnits_weylElement, OnePar.pushUnits_unit] using congrArg (pushUnits A φ) this

def h₀ (t : Rˣ) : (R ⊗[K] A)ˣ := r.n₀ t * (r.n₀ 1)⁻¹

theorem pushUnits_torusElement (φ : P →ₐ[K] R) (t : Pˣ) : pushUnits A φ (r.h₀ t) = r.h₀ (Units.map (φ : P →* R) t) := by
  simp [h₀, pushUnits_weylElement]

theorem h₀_self (t : Kˣ) : r.h₀ t = const K (r.ρ (diagonalSL2 t)) := by
  simp only [h₀, n₀_self, ← weylOfUnit_mul_inv_eq_diagonal, map_mul, map_inv]

theorem h₀_mul (s t : Rˣ) : r.h₀ (s * t) = r.h₀ s * r.h₀ t := by
  obtain ⟨φ, s', t', -, -, rfl, rfl, -, -⟩ := exists_generic (K := K) s t 0 0
  have : r.h₀ (s' * t') = r.h₀ s' * r.h₀ t' := sep_gen.units_ext_of_pushUnits_eq fun ψ => by
    simp [pushUnits_torusElement, h₀_self, diagonalMatrix_mul]
  simpa [pushUnits_torusElement] using congrArg (pushUnits A φ) this

theorem coe_h₀ (I : Finset ℤ) (w : ℤ → ℤ) (π : ℤ → A)
    (h : ∀ t : Kˣ, (r.ρ (diagonalSL2 t)).1 = ∑ i ∈ I, (t : K) ^ w i • π i) (t : Rˣ) :
    (r.h₀ t).1 = ∑ i ∈ I, ((t ^ w i : Rˣ) : R) ⊗ₜ π i := by
  obtain ⟨φ, -, t', -, -, -, rfl, -, -⟩ := exists_generic (K := K) 1 t 0 0
  have hp : ∀ {S : Type} [CommRing S] [Algebra K S] (ψ : Gen K →ₐ[K] S),
      push A ψ (∑ i ∈ I, ((t' ^ w i : (Gen K)ˣ) : Gen K) ⊗ₜ π i) =
        ∑ i ∈ I, ((Units.map (ψ : Gen K →* S) t' ^ w i : Sˣ) : S) ⊗ₜ π i := by
    intro S _ _ ψ
    simp only [map_sum, push_tmul, ← map_zpow]
    rfl
  have : (r.h₀ t').1 = ∑ i ∈ I, ((t' ^ w i : (Gen K)ˣ) : Gen K) ⊗ₜ π i := sep_gen.ext fun ψ => by
    rw [hp, ← coe_pushUnits, pushUnits_torusElement, h₀_self, coe_const, h, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul, Units.val_zpow_eq_zpow_val, smul_eq_mul, mul_one]
  rw [← hp, ← this, ← coe_pushUnits, pushUnits_torusElement]

theorem exists_ext (F : Type) [Field F] [Algebra K F] :
    ∃ ϱ : SpecialLinearGroup (Fin 2) F →* (F ⊗[K] A)ˣ, (∀ a, ϱ (lowerM a) = r.u.unit a) ∧
      (∀ b, ϱ (upperM b) = r.v.unit b) ∧ (∀ t, ϱ (diagonalSL2 t) = r.h₀ t) ∧
      ∀ g, ϱ (SpecialLinearGroup.map (algebraMap K F) g) = const F (r.ρ g) := by
  have hw : ∀ (t : F) (ht : t ≠ 0), weyl r.u.unit r.v.unit t = r.n₀ (Units.mk0 t ht) := fun t ht =>
    weyl_eq r.u.unit r.v.unit (Units.mk0 t ht)
  have hw₁ : weyl r.u.unit r.v.unit (1 : F) = r.n₀ 1 := weyl_eq r.u.unit r.v.unit (1 : Fˣ)
  obtain ⟨ϱ, hu, hv⟩ := steinberg (F := F) r.u.unit r.v.unit r.u.unit_add r.v.unit_add
    (fun t ht a => by rw [hw t ht, n₀_u]; simp [div_eq_mul_inv])
    (fun t ht b => by rw [hw t ht, n₀_v]; simp)
    (fun s hs t ht => by
      rw [hw s hs, hw t ht, hw _ (mul_ne_zero hs ht), hw₁, Units.mk0_mul]
      exact (r.h₀_mul _ _).symm)
  refine ⟨ϱ, hu, hv, fun t => ?_, fun g => ?_⟩
  · simp only [← weylOfUnit_mul_inv_eq_diagonal, h₀, n₀, weylOfUnit, map_mul, map_inv, hu, hv]
  · have := MonoidHom.eq_of_eqOn_dense (closure_elementary (A := K))
      (f := ϱ.comp (SpecialLinearGroup.map (algebraMap K F))) (g := (const F).comp r.ρ) (by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · simp only [MonoidHom.comp_apply, map_lowerM, hu, OnePar.unit_base, r.u_e]
        · simp only [MonoidHom.comp_apply, map_upperM, hv, OnePar.unit_base, r.v_e])
    exact DFunLike.congr_fun this g
end Rep
end AbcFoundations.JetTheory.SteinbergExtension
