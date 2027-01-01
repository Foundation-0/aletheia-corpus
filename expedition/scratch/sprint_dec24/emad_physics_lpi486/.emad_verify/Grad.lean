module
public import Physics.Cascade.Gauge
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
open Gauge Higgs Matrix
open Complex (I)
set_option maxHeartbeats 1200000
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
