module
public import Base
@[expose] public section
namespace Physics.BeforeProjection
noncomputable section
open Gauge EightCurrent Matrix
open Complex (I)
set_option maxHeartbeats 3000000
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

theorem ambient_kernel (d : EightCurrent.Data) :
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
theorem ambient_rank (d : EightCurrent.Data) :
    Module.finrank ℂ (LinearMap.range history) = 55 ∧
    Module.finrank ℂ (LinearMap.ker ambient) = 5 ∧
    Module.finrank ℂ (LinearMap.range ambient) = 59 := by
  have data := d
  have inj : Function.Injective silentPart := by
    intro b c h
    exact congrArg (fun x : ℂ × (Fin 3 → ℂ) × (Fin 5 → ℂ) => x.2.2) (sectors.injective h)
  have k : Module.finrank ℂ (LinearMap.ker ambient) = 5 := by
    rw [ambient_kernel d,LinearMap.finrank_range_of_inj
      (f := invisibleMap.comp silentPart) (data.injectiveK.comp inj)]
    simp
  refine ⟨data.rank,k,?_⟩
  have e := ambient.finrank_range_add_finrank_ker
  rw [k,show Module.finrank ℂ Eight = 64 by simp [Eight,Module.finrank_matrix]] at e
  omega
