module

public import Physics.Cascade.Gauge

@[expose] public section

namespace Physics.EightCurrent
noncomputable section
open Gauge FieldTheory.Vacuum.ConcreteWeyl
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 2600000

abbrev Eight := Matrix (Fin 8) (Fin 8) ℂ
abbrev Three := Matrix (Fin 3) (Fin 3) ℂ
abbrev Columns := Matrix (Fin 2) (Fin 8) ℂ

/-- The columns of Affine.eight with the common time phase removed. -/
def T (r : ℂ) (z : Pair) : Columns := fun i =>
  ![r * (clifford 0 *ᵥ z) i,r * (clifford 1 *ᵥ z) i,r * (clifford 2 *ᵥ z) i,
    (1 : Two) i 0,(1 : Two) i 1,
    r * (clifford 0 *ᵥ Affine.mate z) i,r * (clifford 1 *ᵥ Affine.mate z) i,
    r * (clifford 2 *ᵥ Affine.mate z) i]

def observe (M : Eight) (r : ℂ) (z : Pair) : Two := T r z * M * (T r z)ᴴ

def Invisible (M : Eight) : Prop :=
  ∀ r : ℂ, r * star r = 1 → ∀ z, unitPoint z → observe M r z = 0

def low (D : Three) : Two :=
  !![-D.trace + I*(D 1 2-D 2 1), D 2 0-D 0 2 + I*(D 0 1-D 1 0);
     D 0 2-D 2 0 + I*(D 0 1-D 1 0), -D.trace - I*(D 1 2-D 2 1)]

def K (D : Three) : Eight :=
  !![D 0 0,D 0 1,D 0 2,0,0,0,0,0;
     D 1 0,D 1 1,D 1 2,0,0,0,0,0;
     D 2 0,D 2 1,D 2 2,0,0,0,0,0;
     0,0,0,low D 0 0,low D 0 1,0,0,0;
     0,0,0,low D 1 0,low D 1 1,0,0,0;
     0,0,0,0,0,D 0 0,D 0 1,D 0 2;
     0,0,0,0,0,D 1 0,D 1 1,D 1 2;
     0,0,0,0,0,D 2 0,D 2 1,D 2 2]

def spare (M : Eight) : Three := fun i j => M (i.natAdd 5) (j.natAdd 5)

end
end Physics.EightCurrent
namespace Physics.EightCurrent
noncomputable section
open Gauge
open scoped Matrix
set_option maxHeartbeats 2400000

abbrev Blocks := Five × Matrix (Fin 5) (Fin 3) ℂ × Matrix (Fin 3) (Fin 5) ℂ

def blocks (M : Eight) : Blocks :=
  (M.submatrix (Fin.castAdd 3) (Fin.castAdd 3), M.submatrix (Fin.castAdd 3) (Fin.natAdd 5),
    M.submatrix (Fin.natAdd 5) (Fin.castAdd 3))

def slot : Fin 8 → Fin 5 ⊕ Fin 3 := (finSumFinEquiv : Fin 5 ⊕ Fin 3 ≃ Fin 8).symm

@[simp] theorem slot_left (i : Fin 5) : slot (i.castAdd 3) = .inl i :=
  finSumFinEquiv_symm_apply_castAdd (n := 3) i

@[simp] theorem slot_right (i : Fin 3) : slot (i.natAdd 5) = .inr i :=
  finSumFinEquiv_symm_apply_natAdd (m := 5) i

def assemble : Blocks →ₗ[ℂ] Eight where
  toFun x := (Matrix.fromBlocks x.1 x.2.1 x.2.2 (0 : Three)).submatrix
    slot slot
  map_add' x y := by
    ext i j
    cases i using Fin.addCases (m:=5) (n:=3) <;>
      cases j using Fin.addCases (m:=5) (n:=3) <;> simp
  map_smul' a x := by
    ext i j
    cases i using Fin.addCases (m:=5) (n:=3) <;>
      cases j using Fin.addCases (m:=5) (n:=3) <;> simp

def invisibleMap : Three →ₗ[ℂ] Eight where
  toFun := K
  map_add' D E := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K,low,Matrix.trace_add] <;> ring
  map_smul' a D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K,low,Matrix.trace_smul] <;> ring

/-- Subtract the unique matrix hidden from the currents that sets the three-by-three block to zero. -/
def normalize : Eight →ₗ[ℂ] Blocks where
  toFun M := blocks (M - K (spare M))
  map_add' M N := by
    change blocks (M + N - invisibleMap (spare M + spare N)) = _
    rw [map_add,add_sub_add_comm]
    rfl
  map_smul' a M := by
    change blocks (a • M - invisibleMap (a • spare M)) = _
    rw [map_smul,← smul_sub]
    rfl

structure Kernel : Prop where
  kernel : ∀ M, Invisible M ↔ ∃! D, M = K D
  spare_K : ∀ D, spare (K D) = D
  trace_K : ∀ D, (K D).trace = 0
  spare_assemble : ∀ x, spare (assemble x) = 0
  trace_assemble : ∀ x, (assemble x).trace = x.1.trace
  blocks_assemble : ∀ x, blocks (assemble x) = x
  injective : Function.Injective assemble
  assemble_blocks : ∀ M, assemble (normalize M) = M - K (spare M)

end
end Physics.EightCurrent
namespace Physics.EightCurrent
noncomputable section
open Gauge FieldTheory.Vacuum.ConcreteWeyl FieldTheory.Vacuum.Geometry
open Complex (I)
open scoped Matrix
set_option maxHeartbeats 3000000
/-- The compression before either unit constraint is imposed. -/
theorem observe_K (D : Three) (r : ℂ) (z : Pair) :
    observe (K D) r z = (1-r*star r*(∑ i, z i * star (z i))) • low D := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [observe,K,T,low,Matrix.trace,Matrix.mul_apply,
    Matrix.one_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Affine.mate,clifford,
    spinA,spinB,spinC,Complex.star_def] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring


def history : Eight →ₗ[ℂ] ({r : ℂ // r * star r = 1} → {z : Pair // unitPoint z} → Two) where
  toFun M r z := observe M r z
  map_add' M N := by
    funext r z
    simp [observe,Matrix.mul_add,Matrix.add_mul]
  map_smul' a M := by
    funext r z
    simp [observe,Matrix.mul_smul,Matrix.smul_mul]

structure Facts : Prop where
  reduction : Kernel
  injectiveK : Function.Injective K
  rank : Module.finrank ℂ (LinearMap.range history) = 55
/-- Scalar, skew and symmetric traceless coordinates, in that order.
The symmetry here is transpose symmetry over ℂ. -/
def sectors : (ℂ × (Fin 3 → ℂ) × (Fin 5 → ℂ)) ≃ₗ[ℂ] Three where
  toFun x :=
    let (c,a,b) := x
    !![c+b 0, b 2+a 0, b 3+a 1;
       b 2-a 0, c+b 1, b 4+a 2;
       b 3-a 1, b 4-a 2, c-b 0-b 1]
  invFun D :=
    let c := D.trace / 3
    (c, ![(D 0 1-D 1 0)/2,(D 0 2-D 2 0)/2,(D 1 2-D 2 1)/2],
      ![D 0 0-c,D 1 1-c,(D 0 1+D 1 0)/2,(D 0 2+D 2 0)/2,(D 1 2+D 2 1)/2])
  map_add' := by
    rintro ⟨c,a,b⟩ ⟨d,u,v⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' := by
    rintro r ⟨c,a,b⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  left_inv := by
    rintro ⟨c,a,b⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Matrix.trace,Fin.sum_univ_succ]; ring
    · funext i; fin_cases i <;> simp
    · funext i; fin_cases i <;> simp [Matrix.trace,Fin.sum_univ_succ] <;> ring
  right_inv := by
    intro D
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.trace,Fin.sum_univ_succ] <;> ring

theorem low_zero_iff (D : Three) : low D = 0 ↔ Dᵀ = D ∧ D.trace = 0 := by
  constructor
  · intro h
    have a := congrFun (congrFun h 0) 0
    have b := congrFun (congrFun h 0) 1
    have c := congrFun (congrFun h 1) 0
    have d := congrFun (congrFun h 1) 1
    norm_num [low] at a b c d
    have x : D 0 1 = D 1 0 := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination (b+c)/2
    have y : D 0 2 = D 2 0 := by linear_combination (c-b)/2
    have z : D 1 2 = D 2 1 := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination (a-d)/2
    refine ⟨?_,by linear_combination -(a+d)/2⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x,y,z]
  · rintro ⟨s,t⟩
    have e (i j) : D i j = D j i := congrFun (congrFun s j) i
    ext i j
    fin_cases i <;> fin_cases j <;> simp [low,t,e 0 1,e 0 2,e 1 2]

/-- The five coordinates that are lost even before the unit restrictions. -/
def silentPart : (Fin 5 → ℂ) →ₗ[ℂ] Three where
  toFun b := sectors (0,0,b)
  map_add' b c := by rw [← map_add]; simp
  map_smul' t b := by simp [← map_smul]

theorem silentPart_iff (D : Three) :
    D ∈ LinearMap.range silentPart ↔ Dᵀ = D ∧ D.trace = 0 := by
  constructor
  · rintro ⟨b,rfl⟩
    rw [← low_zero_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [silentPart,sectors,low,Matrix.trace,Fin.sum_univ_succ]
  · rintro ⟨s,t⟩
    refine ⟨(sectors.symm D).2.2,?_⟩
    change sectors (0,0,(sectors.symm D).2.2) = D
    apply sectors.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have e (i j) : D i j = D j i := congrFun (congrFun s j) i
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [sectors,t]
    · funext i
      fin_cases i <;> simp [sectors,e 0 1,e 0 2,e 1 2]

/-- The whole complex time parameter and the whole ambient doublet. -/
def ambient : Eight →ₗ[ℂ] (ℂ → Pair → Two) where
  toFun := observe
  map_add' M N := by
    funext r z
    simp [observe,Matrix.mul_add,Matrix.add_mul]
  map_smul' c M := by
    funext r z
    simp [observe,Matrix.mul_smul,Matrix.smul_mul]

/-- For a hidden coefficient, one evaluation away from the unit locus suffices. -/
theorem ambient_zero_iff (D : Three) :
    ambient (K D) = 0 ↔ Dᵀ = D ∧ D.trace = 0 := by
  rw [← low_zero_iff]
  constructor
  · intro h
    have e : observe (K D) 0 0 = 0 := congrFun (congrFun h 0) 0
    simpa [observe_K] using e
  · intro h
    funext r z
    change observe (K D) r z = 0
    rw [observe_K,h,smul_zero]

theorem ambient_kernel (d : Facts) :
    LinearMap.ker ambient = LinearMap.range (invisibleMap.comp silentPart) := by
  ext M
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro h
    have inv : Invisible M := fun r _ z _ => congrFun (congrFun h r) z
    obtain ⟨D,rfl,-⟩ := (d.reduction.kernel M).mp inv
    obtain ⟨b,rfl⟩ := (silentPart_iff D).mpr ((ambient_zero_iff D).mp h)
    exact ⟨b,rfl⟩
  · rintro ⟨b,rfl⟩
    exact (ambient_zero_iff _).mpr ((silentPart_iff _).mp ⟨b,rfl⟩)

/-- Of the nine hidden coordinates, four reappear off the sphere. -/
theorem ambient_rank (data : Facts) :
    Module.finrank ℂ (LinearMap.range history) = 55 ∧
    Module.finrank ℂ (LinearMap.ker ambient) = 5 ∧
    Module.finrank ℂ (LinearMap.range ambient) = 59 := by
  have inj : Function.Injective silentPart := by
    intro b c h
    change sectors (0,0,b) = sectors (0,0,c) at h
    exact congrArg (fun x : ℂ × (Fin 3 → ℂ) × (Fin 5 → ℂ) => x.2.2) (sectors.injective h)
  have k : Module.finrank ℂ (LinearMap.ker ambient) = 5 := by
    rw [ambient_kernel data,LinearMap.finrank_range_of_inj
      (f := invisibleMap.comp silentPart) (data.injectiveK.comp inj)]
    simp
  refine ⟨data.rank,k,?_⟩
  have e := ambient.finrank_range_add_finrank_ker
  rw [k,show Module.finrank ℂ Eight = 64 by simp [Eight,Module.finrank_matrix]] at e
  omega

#print axioms observe_K
#print axioms sectors
#print axioms low_zero_iff
#print axioms silentPart
#print axioms silentPart_iff
#print axioms ambient
#print axioms ambient_zero_iff
#print axioms ambient_kernel
#print axioms ambient_rank
