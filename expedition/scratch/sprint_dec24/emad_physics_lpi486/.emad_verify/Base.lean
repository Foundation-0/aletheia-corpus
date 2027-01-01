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

structure Data : Prop where
  reduction : Kernel
  injectiveK : Function.Injective K
  rank : Module.finrank ℂ (LinearMap.range history) = 55
end
end Physics.EightCurrent
