module
public import Base
@[expose] public section
namespace Physics.Higgs
noncomputable section
open Gauge
def size (z : Pair) := Complex.normSq (z 0) + Complex.normSq (z 1)
def pairing (z w : Pair) := ((z 0).re*(w 0).re + (z 0).im*(w 0).im) +
  ((z 1).re*(w 1).re + (z 1).im*(w 1).im)
end
end Physics.Higgs
namespace Physics.BeforeProjection
noncomputable section
open Gauge EightCurrent Higgs Matrix
open Complex (I)
set_option maxHeartbeats 3000000
def axis (k : Fin 3) : Three := Matrix.single k k 1
def hidden (k : Fin 3) := K (axis k)
theorem compression (k : Fin 3) (z : Pair) :
    observe (hidden k) 1 z = ((Higgs.size z:ℂ)-1) • (1:Two) := by
  have h : (Higgs.size z:ℂ) = z 0 * star (z 0) + z 1 * star (z 1) := by
    rw [Higgs.size,Complex.ofReal_add,Complex.star_def,
      Complex.mul_conj,Complex.mul_conj]
  rw [h]
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [observe,hidden,axis,K,low,EightCurrent.T,Matrix.single_apply,Matrix.trace,
      Matrix.mul_apply,Matrix.one_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
      Affine.mate,clifford,spinA,spinB,spinC,Complex.star_def] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem unit_iff (z : Pair) : unitPoint z ↔ Higgs.size z = 1 := by
  rw [unitPoint,Fin.sum_univ_two,Complex.star_def,Complex.mul_conj,
    Complex.mul_conj,← Complex.ofReal_add,Complex.ofReal_eq_one]
  rfl

def response (k : Fin 3) (z : Pair) := observe (hidden k) 1 z *ᵥ z

theorem cubic (k : Fin 3) (z : Pair) : response k z = (Higgs.size z - 1) • z := by
  rw [response,compression,Matrix.smul_mulVec,Matrix.one_mulVec,
    ← Complex.coe_smul,Complex.ofReal_sub,Complex.ofReal_one]

theorem stiffness (k : Fin 3) {z : Pair} (hz : unitPoint z) (w : Pair) :
    HasDerivAt (fun t : ℝ => response k (z + t • w)) ((2*pairing z w) • z) 0 := by
  have form (t : ℝ) : Higgs.size (z + t • w) = Higgs.size z + 2*pairing z w*t + Higgs.size w*t^2 := by
    simp [Higgs.size,pairing,Complex.normSq_apply,Complex.real_smul]
    ring
  have d : HasDerivAt (fun t : ℝ => Higgs.size (z + t • w)) (2*pairing z w) 0 := by
    simp_rw [form]
    simpa using! (((hasDerivAt_id' (0:ℝ)).const_mul (2*pairing z w)).const_add (Higgs.size z)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (Higgs.size w))
  simp_rw [cubic]
  have h := (d.sub_const 1).smul (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z)
  simpa only [zero_smul,add_zero,(unit_iff z).mp hz,sub_self,zero_add] using! h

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
    change sectors (0,0,b) = sectors (0,0,c) at h
    exact congrArg (fun x : ℂ × (Fin 3 → ℂ) × (Fin 5 → ℂ) => x.2.2) (sectors.injective h)
  have k : Module.finrank ℂ (LinearMap.ker ambient) = 5 := by
    rw [ambient_kernel d,LinearMap.finrank_range_of_inj
      (f := invisibleMap.comp silentPart) (data.injectiveK.comp inj)]
    simp
  refine ⟨data.rank,k,?_⟩
  have e := ambient.finrank_range_add_finrank_ker
  rw [k,show Module.finrank ℂ Eight = 64 by simp [Eight,Module.finrank_matrix]] at e
  omega
/-- Apply the compressed matrix to the doublet, at phase one. -/
def field (D : Three) (z : Pair) : Pair := observe (K D) 1 z *ᵥ z

theorem field_eq (D : Three) (z : Pair) :
    field D z = (1-Higgs.size z) • (low D *ᵥ z) := by
  have e : (Higgs.size z : ℂ) = ∑ i, z i * star (z i) := by
    rw [Higgs.size,Fin.sum_univ_two,Complex.ofReal_add,Complex.star_def,
      Complex.mul_conj,Complex.mul_conj]
  rw [field,observe_K,Matrix.smul_mulVec,← Complex.coe_smul,Complex.ofReal_sub,
    Complex.ofReal_one,e,star_one,one_mul,one_mul]

/-- A scalar coefficient contributes three copies of a single axis.
The trace-one representative therefore gives the normalized gradient. -/
theorem trace_field (c : ℂ) (z : Pair) :
    field (c • (1 : Three)) z = (3*c) • response 0 z := by
  have e : low (c • (1 : Three)) = (-(3*c)) • (1 : Two) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [low,Matrix.trace,Matrix.one_apply,Fin.sum_univ_succ] <;> ring
  rw [field_eq,e,Matrix.smul_mulVec,Matrix.one_mulVec,cubic,smul_comm,neg_smul,
    ← neg_smul,neg_sub]

theorem radial_complement {z : Pair} (hz : unitPoint z) (w : Pair) :
    let tangent := w - pairing z w • z
    pairing z tangent = 0 ∧
    HasDerivAt (fun t : ℝ => field ((1/3:ℂ) • (1 : Three)) (z + t • w))
      ((2:ℝ) • (w - tangent)) 0 := by
  intro tangent
  constructor
  · have e : pairing z z = 1 := by
      simpa [pairing,Higgs.size,Complex.normSq_apply] using (unit_iff z).mp hz
    have lin : pairing z tangent = pairing z w - pairing z w * pairing z z := by
      simp [tangent,pairing,Complex.real_smul]
      ring
    rw [lin,e,mul_one,sub_self]
  · simp_rw [trace_field]
    rw [show w - tangent = pairing z w • z from sub_sub_cancel _ _,smul_smul]
    simpa using stiffness 0 hz w

/-- Line derivatives of a potential for (1 − |z|²) A z would fix its
values along rays. On |z|² = 2 the resulting potential is constant. -/
theorem tangent_test (A : Two) (V : Pair → ℝ)
    (d : ∀ z w : Pair, HasDerivAt (fun t : ℝ => V (z + t • w))
      ((1-Higgs.size z)*pairing (A *ᵥ z) w) 0)
    (z w : Pair) (hz : Higgs.size z = 2) (hw : pairing z w = 0) :
    pairing (A *ᵥ z) w = 0 := by
  have ray (u : Pair) : V u = V 0 + (2-Higgs.size u)/4 * pairing (A *ᵥ u) u := by
    let p := pairing (A *ᵥ u) u
    let F (t : ℝ) := V (t • u) - (t^2/2 - Higgs.size u*t^4/4)*p
    have df (t : ℝ) : HasDerivAt F 0 t := by
      have a := (d (t • u) u).scomp_of_eq t
        (show HasDerivAt (fun s : ℝ => s - t) 1 t from (hasDerivAt_id' t).sub_const t) (by simp)
      have b : HasDerivAt (fun s : ℝ => V (s • u)) ((1-Higgs.size u*t^2)*(t*p)) t := by
        have sz : Higgs.size (t • u) = Higgs.size u*t^2 := by
          simp [Higgs.size,Complex.normSq_apply,Complex.real_smul]
          ring
        have pair : pairing (A *ᵥ (t • u)) u = t*p := by
          rw [Matrix.mulVec_smul]
          simp [p,pairing,Complex.real_smul]
          ring
        simpa [Function.comp_def,← add_smul,add_comm t,sz,pair] using! a
      have id := hasDerivAt_id' t
      convert b.sub ((((id.pow 2).div_const 2).sub
        (((id.pow 4).const_mul (Higgs.size u)).div_const 4)).mul_const p) using 1
      ring
    have e := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt)
      (fun t => (df t).deriv) 1 0
    simp [F,p] at e
    linear_combination e
  have form (t : ℝ) : Higgs.size (z + t • w) = 2 + Higgs.size w*t^2 := by
    have e : Higgs.size (z + t • w) = Higgs.size z + 2*pairing z w*t + Higgs.size w*t^2 := by
      simp [Higgs.size,pairing,Complex.normSq_apply,Complex.real_smul]
      ring
    rw [e,hz,hw]
    ring
  let g (t : ℝ) := pairing (A *ᵥ (z + t • w)) (z + t • w)
  have dg : DifferentiableAt ℝ g 0 := by
    simp only [g,Matrix.mulVec_add,Matrix.mulVec_smul,pairing,Pi.add_apply,Pi.smul_apply,
      Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    fun_prop
  have dv : HasDerivAt (fun t : ℝ => V (z + t • w)) 0 0 := by
    simp_rw [fun t : ℝ => ray (z + t • w),form]
    have b := (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (Higgs.size w)).const_add 2
    simpa [g] using! ((((b.const_sub 2).div_const 4).mul dg.hasDerivAt).const_add (V 0))
  have e := (d z w).unique dv
  rw [hz] at e
  linarith

/-- A traceless compression with a scalar primitive must vanish. -/
theorem traceless_gradient (A : Two) (tr : A.trace = 0) (V : Pair → ℝ)
    (d : ∀ z w : Pair, HasDerivAt (fun t : ℝ => V (z + t • w))
      ((1-Higgs.size z)*pairing (A *ᵥ z) w) 0) : A = 0 := by
  have e := tangent_test A V d
  have a := e ![1+I,0] ![0,1] (by norm_num [Higgs.size,Complex.normSq_apply]) (by simp [pairing])
  have b := e ![1+I,0] ![0,I] (by norm_num [Higgs.size,Complex.normSq_apply]) (by simp [pairing])
  have c := e ![0,1+I] ![1,0] (by norm_num [Higgs.size,Complex.normSq_apply]) (by simp [pairing])
  have f := e ![0,1+I] ![I,0] (by norm_num [Higgs.size,Complex.normSq_apply]) (by simp [pairing])
  have g := e ![1,1] ![1,-1] (by norm_num [Higgs.size]) (by norm_num [pairing])
  have h := e ![1,1] ![I,-I] (by norm_num [Higgs.size]) (by norm_num [pairing])
  have r := congrArg Complex.re tr
  have i := congrArg Complex.im tr
  norm_num [Matrix.trace_fin_two,pairing,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at a b c f g h r i
  ext j k
  fin_cases j <;> fin_cases k <;> apply Complex.ext <;> simp <;> linarith

/-- A nonzero skew coefficient is detected off the sphere and its field
admits no scalar potential, even without any normalization at the events. -/
theorem skew_response {D : Three} (skew : Dᵀ = -D) (nz : D ≠ 0) :
    (∃ z, ¬unitPoint z ∧ field D z ≠ 0) ∧
    ¬∃ V : Pair → ℝ, ∀ z w : Pair, HasDerivAt (fun t : ℝ => V (z + t • w))
      (pairing (field D z) w) 0 := by
  have diag (i) : D i i = 0 := by
    have e : D i i = -D i i := congrFun (congrFun skew i) i
    linear_combination e/2
  have tr : (low D).trace = 0 := by
    simp [Matrix.trace,low,Fin.sum_univ_succ,diag]
    ring
  have no : ¬∃ V : Pair → ℝ, ∀ z w : Pair, HasDerivAt (fun t : ℝ => V (z + t • w))
      (pairing (field D z) w) 0 := by
    rintro ⟨V,d⟩
    have e : low D = 0 := by
      apply traceless_gradient _ tr V
      intro z w
      convert d z w using 1
      rw [field_eq]
      simp [pairing,Complex.real_smul]
      ring
    have sym := ((low_zero_iff D).mp e).1
    apply nz
    ext i j
    have eq : D i j = -D i j := congrFun (congrFun (sym.symm.trans skew) i) j
    rw [Matrix.zero_apply]
    linear_combination eq/2
  refine ⟨?_,no⟩
  by_contra! h
  apply no
  refine ⟨fun _ => 0, fun z w => ?_⟩
  have zero : field D z = 0 := by
    by_cases hz : unitPoint z
    · rw [field_eq,(unit_iff z).mp hz,sub_self,zero_smul]
    exact h z hz
  simpa [zero,pairing] using hasDerivAt_const (0:ℝ) (0:ℝ)
