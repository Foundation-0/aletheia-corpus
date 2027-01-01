module
public import Physics.Scalar.Spectrum
@[expose] public section
namespace Physics.BeforeProjection
noncomputable section
open Matrix
open Complex (I)
set_option maxHeartbeats 3000000
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
abbrev Three := Matrix (Fin 3) (Fin 3) ℂ
def low (D : Three) : Two :=
  !![-D.trace + I*(D 1 2-D 2 1), D 2 0-D 0 2 + I*(D 0 1-D 1 0);
     D 0 2-D 2 0 + I*(D 0 1-D 1 0), -D.trace - I*(D 1 2-D 2 1)]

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
    · funext i; fin_cases i <;> simp <;> ring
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
      simp [silentPart,sectors,low,Matrix.trace,Fin.sum_univ_succ] <;> ring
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
