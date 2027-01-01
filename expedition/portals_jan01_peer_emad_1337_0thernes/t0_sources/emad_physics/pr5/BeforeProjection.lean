module

public import Derivations.ComparisonCascade
public import Derivations.Higgs
public import Physics.Cascade.Response
public import Physics.Cascade.EightCurrent
public import Physics.Cascade.EightCircle
import all Physics.Cascade.Response
import all Physics.Cascade.EightCurrent
import all Physics.Cascade.EightCircle

@[expose] public section

namespace Physics.BeforeProjection
noncomputable section
open EightCurrent Gauge Higgs Matrix
open FieldTheory.Vacuum.Geometry FieldTheory.Vacuum.ConcreteWeyl
open Complex (I)
set_option maxHeartbeats 3000000

def axis (k : Fin 3) : Three := Matrix.single k k 1
def hidden (k : Fin 3) := K (axis k)

theorem distinct : Function.Injective axis := by
  intro i j h
  by_contra e
  have d := congrArg (fun A : Three => A i i) h
  simp [axis,Matrix.single_apply] at d
  exact e d.symm

theorem loss (d : EightCurrent.Facts) (pulse : EightPulse.Facts) :
    (∀ k, (hidden k).trace = 0 ∧ silent (hidden k) ∧ history (hidden k) = 0 ∧
      EightPulse.decode (EightPulse.read (hidden k)) = axis k) ∧
    Function.Injective (EightPulse.read ∘ hidden) := by
  constructor
  · intro k
    have inv : Invisible (hidden k) := (d.reduction.kernel _).mpr
      ⟨axis k,rfl,fun _ h => d.injectiveK h.symm⟩
    exact ⟨d.reduction.trace_K _,(d.physical _).mpr inv,
      funext fun r => funext fun z => inv r.val r.property z.val z.property,pulse.inverse _⟩
  · intro i j h
    apply distinct
    rw [← pulse.inverse (axis i),← pulse.inverse (axis j)]
    exact congrArg EightPulse.decode h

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

theorem event (d : EightEvent.Facts) (k : Fin 3) (z : Pair) :
    EightEvent.Null (EightEvent.graph (EightEvent.chart 1 z)) ↔
      observe (hidden k) 1 z = 0 := by
  constructor
  · intro h
    rw [d.evaluation] at h
    have e := h (axis k)
    rw [conjTranspose_conjTranspose] at e
    exact e
  · rw [compression,smul_eq_zero,or_iff_left one_ne_zero,sub_eq_zero,Complex.ofReal_eq_one]
    intro h
    exact (d.planes (d.unitary (by simp) ((unit_iff z).mpr h))).1

def response (k : Fin 3) (z : Pair) := observe (hidden k) 1 z *ᵥ z

theorem cubic (k : Fin 3) (z : Pair) : response k z = (Higgs.size z - 1) • z := by
  rw [response,compression,Matrix.smul_mulVec,Matrix.one_mulVec,
    ← Complex.coe_smul,Complex.ofReal_sub,Complex.ofReal_one]

def energy (z : Pair) : ℝ := (Higgs.size z - 1)^2/4

theorem differential (k : Fin 3) (z w : Pair) :
    HasDerivAt (fun t : ℝ => energy (z + t • w)) (pairing (response k z) w) 0 := by
  have e : energy = potential (1/4) (-1) 1 := by
    funext x
    unfold energy potential
    ring
  rw [e,cubic]
  convert variation (1/4) (-1) 1 z w using 1
  simp [pairing,Complex.real_smul]
  ring

def Primitive (k : Fin 3) (V : Pair → ℝ) : Prop :=
  (∀ z, unitPoint z → V z = 0) ∧ ∀ z w : Pair,
    HasDerivAt (fun t : ℝ => V (z + t • w)) (pairing (response k z) w) 0

theorem unique (p : EightPulse.Facts) (k : Fin 3) (V : Pair → ℝ) :
    Primitive k V ↔ V = energy := by
  have zero (z : Pair) (h : unitPoint z) : energy z = 0 := by
    simp [energy,(unit_iff z).mp h]
  constructor
  · rintro ⟨h,d⟩
    funext z
    let u := EightPulse.origin
    let v := z - u
    let f (t : ℝ) := V (u + t • v) - energy (u + t • v)
    have df (t : ℝ) : HasDerivAt f 0 t := by
      have a := (d (u+t • v) v).sub (differential k (u+t • v) v)
      rw [sub_self] at a
      have g : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
      have b := a.scomp_of_eq t g (by simp)
      simpa [f,Function.comp_def,add_assoc,← add_smul,add_comm t] using! b
    have e := is_const_of_deriv_eq_zero (fun t => (df t).differentiableAt)
      (fun t => (df t).deriv) 1 0
    simpa [f,v,u,h _ p.points.1,zero _ p.points.1,sub_eq_zero] using e
  · rintro rfl
    exact ⟨zero,differential k⟩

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

theorem radial (k : Fin 3) {z : Pair} (hz : unitPoint z) :
    HasDerivAt (fun t : ℝ => response k (z + t • z)) ((2:ℝ) • z) 0 := by
  have e : pairing z z = 1 := by
    simpa [pairing,Higgs.size,Complex.normSq_apply] using (unit_iff z).mp hz
  simpa [e] using stiffness k hz z

theorem spin_test {z : Pair} (hz : unitPoint z) (acc : Pair) :
    Higgs.balance energy z acc ↔ acc = -((3/4:ℝ) • z) := by
  have e : energy = potential (1/4) (-1) 1 := by
    funext x
    unfold energy potential
    ring
  rw [e,Higgs.equation,(unit_iff z).mp hz,add_eq_zero_iff_eq_neg]
  norm_num

end
end Physics.BeforeProjection

namespace Physics.ThermalGauge
noncomputable section
open Matrix Equilibrium.Heat Gauge
open scoped Matrix

def correlation (p : Profile) (b : Temp) : Five := fun i j => p.family b (Response.pair i j)

def gap (b : Temp) : ℝ := Response.occ b.val (3/2) - Response.occ b.val (5/2)

theorem gap_pos (b : Temp) : 0 < gap b := by
  apply sub_pos.mpr
  exact one_div_lt_one_div_of_lt (by positivity) (add_lt_add_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by norm_num) b.property)) _)

private theorem diagonalForm (b : Temp) :
    correlation resolved b = (Response.occ b.val (5/2) : ℂ) • (1 : Five) +
      (gap b : ℂ) • diagonal w := by
  ext i j
  change state b.val (Response.pair i j) = _
  rw [Response.expected Affine.facts b.property]
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply,smul_eq_mul]
  by_cases e : i = j
  · subst j
    fin_cases i <;> simp [Response.gap5,w,gap]
  · simp [e]

theorem centralizer (b : Temp) (U : Five) :
    U * correlation resolved b = correlation resolved b * U ↔ blocks U := by
  have nz : (gap b : ℂ) ≠ 0 := by exact_mod_cast (gap_pos b).ne'
  rw [diagonalForm,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,add_right_inj,smul_right_inj nz]
  constructor
  · intro h i j ne
    have eq := congrFun (congrFun h i) j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm] at eq
    exact by_contra fun u => ne (mul_right_cancel₀ u eq.symm)
  · intro h
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
    by_cases e : w i = w j
    · rw [e]
    · rw [h i j e,mul_zero,mul_zero]

abbrev U (n : ℕ) := ↥(Matrix.unitaryGroup (Fin n) ℂ)

def centered (C : Five) : Five := (5:ℂ) • (C - (C.trace/5) • (1 : Five))

def normalize (A : Five) : Five := ((A^2).trace / (A^3).trace) • A

def chargeMatrix (C : Five) : Five := normalize (centered C)

private theorem normalize_smul (A : Five) {a : ℂ} (ha : a ≠ 0) :
    normalize (a • A) = normalize A := by
  rw [normalize,normalize,smul_pow,smul_pow,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,smul_smul]
  congr 1
  rw [mul_div_mul_comm, mul_right_comm,div_mul_eq_mul_div,
    ← pow_succ,div_self (pow_ne_zero _ ha),one_mul]

private theorem centered_affine (C : Five) (a d : ℂ) :
    centered (a • C + d • (1 : Five)) = a • centered C := by
  rw [centered,centered,trace_add,trace_smul,trace_smul,trace_one,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul]
  push_cast
  module

theorem affine (C : Five) {a : ℂ} (ha : a ≠ 0) (d : ℂ) :
    chargeMatrix (a • C + d • (1 : Five)) = chargeMatrix C := by
  rw [chargeMatrix,chargeMatrix,centered_affine,normalize_smul _ ha]

theorem conjugate (C : Five) (u : U 5) :
    chargeMatrix (u.val * C * u.valᴴ) = u.val * chargeMatrix C * u.valᴴ := by
  have left : u.valᴴ * u.val = 1 := (Matrix.mem_unitaryGroup_iff'.mp u.property)
  have right : u.val * u.valᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp u.property)
  have tr (B : Five) : (u.val * B * u.valᴴ).trace = B.trace := by
    rw [trace_mul_cycle,left,Matrix.one_mul]
  have powers (B : Five) (n : ℕ) : (u.val * B * u.valᴴ)^n = u.val * B^n * u.valᴴ := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Matrix.mul_one,right]
    | succ n ih =>
      rw [pow_succ,ih,pow_succ,← Matrix.mul_assoc,← Matrix.mul_assoc,
        Matrix.mul_assoc (u.val * B^n),left,Matrix.mul_one,Matrix.mul_assoc u.val]
  have e : centered (u.val * C * u.valᴴ) = u.val * centered C * u.valᴴ := by
    rw [centered,centered,tr,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,right]
  rw [chargeMatrix,chargeMatrix,e,normalize,normalize,powers,powers,tr,tr,
    Matrix.mul_smul,Matrix.smul_mul]

theorem projection (b : Temp) :
    let C := correlation resolved b
    (centered C ^ 3).trace ≠ 0 ∧ chargeMatrix C = centered (diagonal w) := by
  let Y := centered (diagonal w)
  have form : Y = diagonal (fun i => 5*w i - 2) := by
    have t : (∑ i, w i) = 2 := by norm_num [w,Fin.sum_univ_succ]
    dsimp only [Y,centered]
    rw [trace_diagonal,t]
    ext i j
    simp only [Matrix.smul_apply,Matrix.one_apply,Matrix.sub_apply,diagonal_apply,smul_eq_mul]
    split <;> ring
  have h₂ : (Y^2).trace = 30 := by
    rw [form,Matrix.diagonal_pow,trace_diagonal]
    norm_num [w,Fin.sum_univ_succ]
  have h₃ : (Y^3).trace = 30 := by
    rw [form,Matrix.diagonal_pow,trace_diagonal]
    norm_num [w,Fin.sum_univ_succ]
  have nz : (gap b : ℂ) ≠ 0 := by exact_mod_cast (gap_pos b).ne'
  have e : centered (correlation resolved b) = (gap b : ℂ) • Y := by
    rw [diagonalForm,add_comm,centered_affine]
  dsimp only
  rw [chargeMatrix,e,normalize_smul Y nz,smul_pow,trace_smul,smul_eq_mul,h₃,normalize,h₂,h₃]
  exact ⟨mul_ne_zero (pow_ne_zero _ nz) (by norm_num),by rw [div_self (by norm_num : (30:ℂ) ≠ 0),one_smul]⟩

theorem recovered (b : Temp) :
    let C := correlation resolved b
    (centered C ^ 3).trace ≠ 0 ∧
      chargeMatrix C = diagonal (fun i => (hypercharge i : ℂ)) := by
  refine ⟨(projection b).1,(projection b).2.trans ?_⟩
  rw [centered,trace_diagonal]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,diagonal_apply,smul_eq_mul]
  split
  · fin_cases i <;> norm_num [w,hypercharge,Fin.sum_univ_succ]
  · simp

abbrev Blocks := U 3 × U 2
abbrev slots : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv

def restrictBlocks (M : Five) := M.submatrix slots slots

def combine (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) : Five :=
  (fromBlocks A 0 0 B).submatrix slots.symm slots.symm

private theorem restrict_inj : Function.Injective restrictBlocks :=
  submatrix_injective slots.surjective slots.surjective

private theorem restrict_combine (A B) :
    restrictBlocks (combine A B) = fromBlocks A 0 0 B := by
  ext i j
  simp [restrictBlocks,combine]

theorem unitary_iff (A B) :
    combine A B ∈ unitaryGroup (Fin 5) ℂ ↔
      A ∈ unitaryGroup (Fin 3) ℂ ∧ B ∈ unitaryGroup (Fin 2) ℂ := by
  rw [combine,show unitaryGroup (Fin 5) ℂ = unitary (Five) from rfl,submatrix_equiv_mem_unitary]
  simp only [Unitary.mem_iff,star_eq_conjTranspose,fromBlocks_conjTranspose,conjTranspose_zero,
    fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
  rw [← Matrix.fromBlocks_one (l := Fin 3) (m := Fin 2) (α := ℂ)]
  simp only [fromBlocks_inj,true_and]
  tauto

def embed : Blocks →* U 5 where
  toFun p := ⟨combine p.1.val p.2.val,(unitary_iff ..).mpr ⟨p.1.property,p.2.property⟩⟩
  map_one' := by
    apply Subtype.ext
    change combine 1 1 = 1
    rw [combine,Matrix.fromBlocks_one,submatrix_one_equiv]
  map_mul' a b := by
    apply Subtype.ext
    change combine (a.1.val * b.1.val) (a.2.val * b.2.val) =
      combine a.1.val a.2.val * combine b.1.val b.2.val
    simp only [combine,submatrix_mul_equiv,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

theorem embed_injective : Function.Injective embed := by
  intro a b h
  have e := congrArg (fun u : U 5 => restrictBlocks u.val) h
  change restrictBlocks (combine a.1.val a.2.val) = restrictBlocks (combine b.1.val b.2.val) at e
  rw [restrict_combine,restrict_combine,fromBlocks_inj] at e
  exact Prod.ext (Subtype.ext e.1) (Subtype.ext e.2.2.2)

theorem determinant (a : Blocks) : (embed a).val.det = a.1.val.det * a.2.val.det := by
  change (combine a.1.val a.2.val).det = _
  rw [combine,det_submatrix_equiv_self,det_fromBlocks_zero₂₁]

private theorem left (i : Fin 3) : w (slots (.inl i)) = 0 := by fin_cases i <;> rfl
private theorem right (i : Fin 2) : w (slots (.inr i)) = 1 := by fin_cases i <;> rfl

theorem blocks_iff (u : U 5) : blocks u.val ↔ ∃ p, embed p = u := by
  constructor
  · intro h
    let M := restrictBlocks u.val
    have eq : combine M.toBlocks₁₁ M.toBlocks₂₂ = u.val := by
      apply restrict_inj
      rw [restrict_combine]
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j => rfl
        | inr j => exact (h _ _ (by rw [left,right]; exact zero_ne_one)).symm
      | inr i =>
        cases j with
        | inl j => exact (h _ _ (by rw [right,left]; exact one_ne_zero)).symm
        | inr j => rfl
    have hu := (unitary_iff _ _).mp (eq.symm ▸ u.property)
    exact ⟨(⟨_,hu.1⟩,⟨_,hu.2⟩),Subtype.ext eq⟩
  · rintro ⟨p,rfl⟩ i j ne
    obtain ⟨i,rfl⟩ := slots.surjective i
    obtain ⟨j,rfl⟩ := slots.surjective j
    change restrictBlocks (combine p.1.val p.2.val) i j = 0
    rw [restrict_combine]
    cases i <;> cases j <;> first | rfl | simp [left,right] at ne

def det (n : ℕ) : U n →* ℂ where
  toFun u := u.val.det
  map_one' := Matrix.det_one
  map_mul' u v := Matrix.det_mul u.val v.val

theorem det_val (n : ℕ) (u : U n) : det n u = u.val.det := rfl

def S32 : Subgroup Blocks :=
  ((det 3).comp (MonoidHom.fst _ (U 2)) * (det 2).comp (MonoidHom.snd (U 3) _)).ker

theorem mem_S32 (p : Blocks) : p ∈ S32 ↔ p.1.val.det * p.2.val.det = 1 := Iff.rfl

def stabilizer (C : Five) : Subgroup (U 5) where
  carrier := {u | Commute u.val C}
  one_mem' := Commute.one_left C
  mul_mem' := fun ha hb => Commute.mul_left ha hb
  inv_mem' := by
    intro u h
    change Commute u.val C at h
    change (u⁻¹).val * C = C * (u⁻¹).val
    have e : (u⁻¹).val * u.val = 1 := congrArg Subtype.val (inv_mul_cancel u)
    have d : u.val * (u⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel u)
    calc
      _ = (u⁻¹).val * (C * u.val) * (u⁻¹).val := by rw [Matrix.mul_assoc,Matrix.mul_assoc,d,mul_one]
      _ = _ := by rw [← h.eq,← Matrix.mul_assoc,e,one_mul]

def special (C : Five) : Subgroup (U 5) := stabilizer C ⊓ (det 5).ker

theorem mem_stabilizer (C : Five) (u : U 5) :
    u ∈ stabilizer C ↔ u.val * C * u.valᴴ = C := by
  have left : u.valᴴ * u.val = 1 := (Matrix.mem_unitaryGroup_iff'.mp u.property)
  have right : u.val * u.valᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp u.property)
  change u.val * C = C * u.val ↔ _
  constructor
  · intro e
    rw [e,Matrix.mul_assoc,right,mul_one]
  · intro e
    have t := congrArg (fun x => x * u.val) e
    simpa only [Matrix.mul_assoc,left,Matrix.mul_one] using t

private theorem special_iff (C : Five) (u : U 5) :
    u ∈ special C ↔ u ∈ stabilizer C ∧ u.val.det = 1 := by
  rw [special,Subgroup.mem_inf,MonoidHom.mem_ker,det_val]

theorem mem_special (C : Five) (u : U 5) :
    u ∈ special C ↔ u.val ∈ Gauge.SU ∧ u.val * C * u.valᴴ = C := by
  rw [special_iff,Matrix.mem_specialUnitaryGroup_iff,and_iff_right u.property,← mem_stabilizer]
  exact and_comm

private theorem unitaryIso (b : Temp) :
    ∃ e : Blocks ≃* stabilizer (correlation resolved b), ∀ p, (e p).val = embed p := by
  have h (u : U 5) : u ∈ stabilizer (correlation resolved b) ↔ ∃ p, embed p = u :=
    (centralizer b u.val).trans (blocks_iff u)
  let f : Blocks →* stabilizer (correlation resolved b) :=
    embed.codRestrict _ fun p => (h _).mpr ⟨p,rfl⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ e => embed_injective (congrArg Subtype.val e),fun u => ?_⟩
    obtain ⟨p,e⟩ := (h u.val).mp u.property
    exact ⟨p,Subtype.ext e⟩
  exact ⟨MulEquiv.ofBijective f bij,fun _ => rfl⟩

private theorem specialIso (b : Temp) :
    ∃ e : S32 ≃* special (correlation resolved b), ∀ p, (e p).val = embed p.val := by
  have h (u : U 5) : u ∈ special (correlation resolved b) ↔ ∃ p : S32, embed p.val = u := by
    rw [special_iff]
    change (u.val * correlation resolved b = correlation resolved b * u.val ∧ u.val.det = 1) ↔ _
    rw [centralizer,blocks_iff]
    constructor
    · rintro ⟨⟨p,rfl⟩,h⟩
      exact ⟨⟨p,(mem_S32 p).mpr ((determinant p).symm.trans h)⟩,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨⟨p.val,rfl⟩,(determinant p.val).trans ((mem_S32 p.val).mp p.property)⟩
  let f : S32 →* special (correlation resolved b) :=
    (embed.comp S32.subtype).codRestrict _ fun p => (h _).mpr ⟨p,rfl⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ e => Subtype.ext (embed_injective (congrArg Subtype.val e)),fun u => ?_⟩
    obtain ⟨p,e⟩ := (h u.val).mp u.property
    exact ⟨p,Subtype.ext e⟩
  exact ⟨MulEquiv.ofBijective f bij,fun _ => rfl⟩

structure Recovery (p : Profile) (b : Temp) : Prop where
  positive : 0 < gap b
  cubic : (centered (correlation p b) ^ 3).trace ≠ 0
  charge : chargeMatrix (correlation p b) = diagonal (fun i => (hypercharge i : ℂ))
  unitary : ∃ e : Blocks ≃* stabilizer (correlation p b), ∀ x, (e x).val = embed x
  determinantOne : ∃ e : S32 ≃* special (correlation p b), ∀ x, (e x).val = embed x.val

universe u v

theorem fromSolution {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (h : ℝ) (b : Temp) :
    Recovery (y.2.2 h) b := by
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  exact ⟨gap_pos b,(recovered b).1,(recovered b).2,unitaryIso b,specialIso b⟩

end
end Physics.ThermalGauge

namespace Physics.ThermalGauge
noncomputable section
open Matrix Gauge Equilibrium.Heat
open Complex (I)
open scoped Matrix

def Central (C M : Five) : Prop :=
  ∃ u : special C, u ∈ Subgroup.center (special C) ∧ u.val.val = M

private theorem member (b : Temp) (u : U 5) :
    u ∈ special (correlation resolved b) ↔ u.val ∈ Gauge.SU ∧ blocks u.val := by
  have e : u ∈ stabilizer (correlation resolved b) ↔ blocks u.val := centralizer b u.val
  rw [mem_special,← mem_stabilizer,e]

private theorem central_iff (b : Temp) (M : Five) :
    Central (correlation resolved b) M ↔
      M ∈ Gauge.SU ∧ blocks M ∧ ∀ V ∈ Gauge.SU, blocks V → Commute M V := by
  constructor
  · rintro ⟨u,h,rfl⟩
    have a := (member b u.val).mp u.property
    refine ⟨a.1,a.2,fun V v p => ?_⟩
    let z : U 5 := ⟨V,v.1⟩
    let w : special (correlation resolved b) := ⟨z,(member b z).mpr ⟨v,p⟩⟩
    exact congrArg (fun x : special (correlation resolved b) => x.val.val)
      ((Subgroup.mem_center_iff.mp h) w).symm
  · rintro ⟨a,h,t⟩
    let z : U 5 := ⟨M,a.1⟩
    refine ⟨⟨z,(member b z).mpr ⟨a,h⟩⟩,Subgroup.mem_center_iff.mpr fun u => ?_,rfl⟩
    obtain ⟨v,w⟩ := (member b u.val).mp u.property
    exact Subtype.ext (Subtype.ext (t u.val.val v w).eq.symm)

private def phases : Fin 5 → ℂ := ![1,I,-I,I,-I]

private theorem phases_mem : diagonal phases ∈ Gauge.SU := by
  rw [mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose,
    diagonal_conjTranspose,diagonal_mul_diagonal,det_diagonal]
  constructor
  · rw [← Matrix.diagonal_one,diagonal_injective.eq_iff]
    funext i
    fin_cases i <;> norm_num [phases,Complex.I_mul_I]
  · norm_num [phases,Fin.prod_univ_succ,Complex.I_mul_I,mul_assoc]

private theorem diagonalBlocks (v : Fin 5 → ℂ) : blocks (diagonal v) := by
  intro i j ne
  exact diagonal_apply_ne _ (fun e => ne (congrArg w e))

private def cycle : Five :=
  !![0,1,0,0,0;0,0,1,0,0;1,0,0,0,0;0,0,0,0,-1;0,0,0,1,0]

private theorem cycle_mem : cycle ∈ Gauge.SU := by
  rw [mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [cycle,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  · have e : cycle.submatrix slots slots =
        fromBlocks !![(0:ℂ),1,0;0,0,1;1,0,0] 0 0 !![0,-1;1,0] := by
      ext i j
      cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;> rfl
    rw [← det_submatrix_equiv_self slots,e,det_fromBlocks_zero₂₁]
    norm_num [det_fin_three,det_fin_two]

private theorem cycle_blocks : blocks cycle := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [w,cycle]

def scalarBlocks (a b : ℂ) : Five := diagonal ![a,a,a,b,b]

private theorem shape (M : Five) (z : blocks M)
    (h : ∀ V ∈ Gauge.SU, blocks V → Commute M V) :
    M = scalarBlocks (M 0 0) (M 3 3) := by
  have e : M = diagonal fun i => M i i := by
    have eq := (h _ phases_mem (diagonalBlocks _)).eq
    have sep (i j : Fin 5) : w i = w j → phases i = phases j → i = j := by
      fin_cases i <;> fin_cases j <;> norm_num [w,phases,Complex.ext_iff]
    ext i j
    rw [diagonal_apply]
    split
    · next e => rw [e]
    · next ne =>
      by_cases w : Gauge.w i = Gauge.w j
      · have t := congrFun (congrFun eq i) j
        rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm] at t
        exact by_contra fun m => ne (sep i j w (mul_right_cancel₀ m t.symm))
      · exact z i j w
  have eq := (h _ cycle_mem cycle_blocks).eq
  rw [e] at eq
  have same (i j : Fin 5) (a : cycle i j ≠ 0) : M i i = M j j := by
    have t := congrFun (congrFun eq i) j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm] at t
    exact mul_left_cancel₀ a t
  have a := same 0 1 one_ne_zero
  have b := same 2 0 one_ne_zero
  have c := same 4 3 one_ne_zero
  refine e.trans (congrArg diagonal ?_)
  funext i
  fin_cases i <;> first | rfl | exact a.symm | exact b | exact c

private theorem scalar_mem (a b : ℂ) : scalarBlocks a b ∈ Gauge.SU ↔
    star a * a = 1 ∧ star b * b = 1 ∧ a^3*b^2 = 1 := by
  rw [mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose,
    scalarBlocks,diagonal_conjTranspose,diagonal_mul_diagonal,det_diagonal,
    ← Matrix.diagonal_one,diagonal_injective.eq_iff]
  have d : (∏ i : Fin 5, ![a,a,a,b,b] i) = a^3*b^2 := by
    simp [Fin.prod_univ_succ,pow_succ,mul_assoc]
  rw [d]
  exact ⟨fun ⟨h,e⟩ => ⟨congrFun h 0,congrFun h 3,e⟩,
    fun ⟨u,v,e⟩ => ⟨funext fun i => by fin_cases i <;> simp <;> assumption,e⟩⟩

private theorem scalar_commutes (a b : ℂ) (M : Five) (h : blocks M) :
    Commute (scalarBlocks a b) M := by
  unfold Commute SemiconjBy scalarBlocks
  ext i j
  rw [diagonal_mul,mul_diagonal,mul_comm]
  by_cases e : w i = w j
  · have k : ![a,a,a,b,b] i = ![a,a,a,b,b] j := by
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num [w] at e
    rw [k]
  · rw [h i j e,zero_mul,zero_mul]

def TracelessInvariant (C M : Five) : Prop :=
  M.trace = 0 ∧ ∀ u ∈ special C, Commute M u.val

def IntegralSpectrum (M : Five) : Prop :=
  ∀ (a : ℂ) (v : Fin 5 → ℂ), v ≠ 0 → M *ᵥ v = a • v → ∃ k : ℤ, a = k

private theorem invariantShape (b : Temp) (M : Five)
    (h : TracelessInvariant (correlation resolved b) M) :
    M = scalarBlocks (M 0 0) (M 3 3) := by
  have onBlocks (V : Five) (s : V ∈ Gauge.SU) (p : blocks V) : Commute M V :=
    h.2 ⟨V,s.1⟩ ((member b _).mpr ⟨s,p⟩)
  refine shape M ?_ onBlocks
  have s : scalarBlocks 1 (-1) ∈ Gauge.SU := by rw [scalar_mem]; norm_num
  have e := (onBlocks _ s (diagonalBlocks _)).eq
  intro i j ne
  have k := congrFun (congrFun e i) j
  rw [scalarBlocks,mul_diagonal,diagonal_mul,mul_comm] at k
  have p : (![1,1,1,-1,-1] : Fin 5 → ℂ) i ≠ ![1,1,1,-1,-1] j := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | norm_num
  exact by_contra fun z => p (mul_right_cancel₀ z k.symm)

private theorem matrixScale (b : Temp) (r : ℂ) :
    r • chargeMatrix (correlation resolved b) = scalarBlocks (-2*r) (3*r) := by
  rw [(projection b).2,centered,trace_diagonal]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,scalarBlocks,diagonal_apply]
  split
  · subst j
    fin_cases i <;> norm_num [w,Fin.sum_univ_succ] <;> ring
  · simp

private theorem scaleUnique (b : Temp) (r : ℂ) : let M := r • chargeMatrix (correlation resolved b)
    M 0 0 + M 3 3 = r := by
  rw [matrixScale]
  change -2*r + 3*r = r
  ring

theorem chargeLine (b : Temp) (M : Five) :
    TracelessInvariant (correlation resolved b) M ↔
      ∃! r : ℂ, M = r • chargeMatrix (correlation resolved b) := by
  constructor
  · intro h
    have sh := invariantShape b M h
    have z := h.1
    rw [sh,scalarBlocks,trace_diagonal] at z
    simp [Fin.sum_univ_succ] at z
    refine ⟨M 0 0 + M 3 3,?_,fun r e => ?_⟩
    · dsimp only
      rw [matrixScale]
      refine sh.trans (congrArg₂ scalarBlocks ?_ ?_)
      · linear_combination z
      · linear_combination -z
    · rw [e,scaleUnique]
  · rintro ⟨r,e,_⟩
    rw [e,matrixScale]
    constructor
    · rw [scalarBlocks,trace_diagonal]
      simp [Fin.sum_univ_succ]
      ring
    · exact fun u hu => scalar_commutes _ _ _ ((member b u).mp hu).2

private theorem diagonal_integral (v : Fin 5 → ℂ) :
    IntegralSpectrum (diagonal v) ↔ ∀ i, ∃ k : ℤ, v i = k := by
  constructor
  · intro h i
    apply h _ (Pi.single i 1)
    · intro e
      simpa using congrFun e i
    · ext j
      rw [mulVec_diagonal]
      by_cases e : j = i
      · subst j; simp
      · simp [e]
  · intro h a x nz e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    have k := congrFun e i
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at k
    rw [← mul_right_cancel₀ (show x i ≠ 0 from hi) k]
    exact h i

theorem chargeLattice (b : Temp) (M : Five) :
    TracelessInvariant (correlation resolved b) M ∧ IntegralSpectrum M ↔
      ∃! k : ℤ, M = (k : ℂ) • chargeMatrix (correlation resolved b) := by
  have uniq {s r : ℂ} (p : M = s • chargeMatrix (correlation resolved b))
      (q : M = r • chargeMatrix (correlation resolved b)) : s = r := by
    have e := p.symm.trans q
    exact (scaleUnique b s).symm.trans ((congrArg (fun X : Five => X 0 0 + X 3 3) e).trans (scaleUnique b r))
  rw [chargeLine]
  constructor
  · rintro ⟨⟨r,e,_⟩,h⟩
    rw [e,matrixScale,scalarBlocks,diagonal_integral] at h
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨c,hc⟩ := h 3
    have p : r = ((a+c : ℤ) : ℂ) := by
      change -2*r = (a : ℂ) at ha
      change 3*r = (c : ℂ) at hc
      push_cast
      rw [← ha,← hc]
      ring
    subst r
    exact ⟨_,e,fun k t => Int.cast_injective (α := ℂ) (uniq t e)⟩
  · rintro ⟨k,e,_⟩
    refine ⟨⟨_,e,fun r p => uniq p e⟩,?_⟩
    rw [e,matrixScale,scalarBlocks,diagonal_integral]
    intro i
    use if i.val < 3 then -2*k else 3*k
    fin_cases i <;> norm_num

open EightCurrent

def extend (M : Five) : Eight :=
  let e := (finSumFinEquiv : Fin 5 ⊕ Fin 3 ≃ Fin 8).symm
  (fromBlocks M 0 0 1).submatrix e e

theorem extend_injective : Function.Injective extend := by
  intro M N h
  let e := (finSumFinEquiv : Fin 5 ⊕ Fin 3 ≃ Fin 8).symm
  exact (fromBlocks_inj.mp (submatrix_injective e.surjective e.surjective h)).1

private theorem extend_scalars (a b : ℂ) :
    extend (scalarBlocks a b) = EightCircle.scales a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem center_iff_preserves (b : Temp) (M : Five) :
    Central (correlation resolved b) M ↔ EightCircle.Preserves (extend M) := by
  rw [central_iff]
  constructor
  · rintro ⟨u,p,h⟩
    have e := shape M p h
    rw [e,extend_scalars]
    rw [e,scalar_mem] at u
    exact EightCircle.sufficient _ _ u.1 u.2.1 u.2.2
  · intro h
    obtain ⟨a,c,u,v,d,e⟩ := EightCircle.fixed _ h
    have eq := extend_injective (e.trans (extend_scalars a c).symm)
    rw [eq]
    exact ⟨(scalar_mem ..).mpr ⟨u,v,d⟩,diagonalBlocks _,fun V _ => scalar_commutes a c V⟩

private theorem read_phase (z : ℂ) (h : star z * z = 1) :
    let G := EightCircle.turn hypercharge z
    G 0 0 * G 3 3 = z := by
  dsimp only
  rw [EightCircle.hyper]
  change (z^2)⁻¹ * z^3 = z
  have nz : z ≠ 0 := by intro e; simp [e] at h
  field_simp

theorem center_iff_turn (b : Temp) (M : Five) :
    Central (correlation resolved b) M ↔
      ∃! z : ℂ, star z * z = 1 ∧ extend M = EightCircle.turn hypercharge z := by
  rw [center_iff_preserves,EightCircle.circle]
  refine ⟨fun ⟨z,h,e⟩ => ⟨z,⟨h,e⟩,fun t k => ?_⟩,ExistsUnique.exists⟩
  have r := read_phase t k.1
  dsimp only at r
  rw [← k.2,e] at r
  exact r.symm.trans (read_phase z h)

def PreservesKernel (X : Eight) : Prop :=
  Xᴴ * X = 1 ∧ X.det = 1 ∧ (∀ a : Fin 8, ∀ f : Fin 3, X a (f.natAdd 5) = (1 : Eight) a (f.natAdd 5)) ∧
    ∀ N, silent N → silent (X * N * Xᴴ)

private theorem silentRange (N : Eight) : silent N ↔ ∃ D, N = K D := by
  rw [EightCurrent.silent_iff]
  exact ⟨ExistsUnique.exists,fun ⟨D,e⟩ =>
    ⟨D,e,fun E h => EightCurrent.injectiveK (h.symm.trans e)⟩⟩

theorem preservesKernel_iff (X : Eight) :
    PreservesKernel X ↔ EightCircle.Preserves X := by
  simp only [PreservesKernel,EightCircle.Preserves,silentRange]
  refine and_congr_right' (and_congr_right' (and_congr_right' ?_))
  exact ⟨fun h D => h _ ⟨D,rfl⟩,fun h _ ⟨D,e⟩ => e.symm ▸ h D⟩

theorem fixesKernel {X N : Eight} (p : PreservesKernel X)
    (hn : silent N) : X * N * Xᴴ = N := by
  obtain ⟨D,rfl⟩ := (silentRange N).mp hn
  have unit := p.1
  obtain ⟨a,b,_,_,_,e⟩ := EightCircle.fixed X ((preservesKernel_iff X).mp p)
  have comm : Commute X (K D) :=
    (EightCircle.commutant X).mpr ⟨_,_,e.trans (EightCircle.unpack a b).symm⟩ D
  rw [comm.eq,Matrix.mul_assoc,mul_eq_one_comm.mp unit,Matrix.mul_one]

universe u v

theorem latticeFromSolution {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (h : ℝ) (b : Temp) (M : Five) :
    let C := correlation (y.2.2 h) b
    TracelessInvariant C M ∧ IntegralSpectrum M ↔ ∃! k : ℤ, M = (k : ℂ) • chargeMatrix C := by
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  exact chargeLattice b M

theorem centerFromSolution {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (h : ℝ) (b : Temp) (X : Eight) :
    PreservesKernel X ↔ ∃! M : Five, Central (correlation (y.2.2 h) b) M ∧ X = extend M := by
  rw [preservesKernel_iff]
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  change EightCircle.Preserves X ↔ ∃! M : Five, Central (correlation resolved b) M ∧ X = extend M
  constructor
  · intro hx
    obtain ⟨a,c,_,_,_,e⟩ := EightCircle.fixed _ hx
    have k := e.trans (extend_scalars a c).symm
    refine ⟨_,⟨(center_iff_preserves b _).mpr (k ▸ hx),k⟩,fun M p => ?_⟩
    exact extend_injective (p.2.symm.trans k)
  · rintro ⟨M,⟨m,rfl⟩,_⟩
    exact (center_iff_preserves b M).mp m

end
end Physics.ThermalGauge

namespace Physics.Gauge
noncomputable section
open Matrix ThermalGauge

abbrev splitFive := restrictBlocks

theorem Facts.energyCentralizer (g : Facts) (M : Five) :
    M ∈ SU ∧ M * energy = energy * M ↔
      ∃ A : Matrix (Fin 3) (Fin 3) ℂ, ∃ B : Two, splitFive M = fromBlocks A 0 0 B ∧
        A ∈ unitaryGroup (Fin 3) ℂ ∧ B ∈ unitaryGroup (Fin 2) ℂ ∧ A.det * B.det = 1 := by
  rw [mem_specialUnitaryGroup_iff, g.split.2]
  constructor
  · rintro ⟨⟨hu,hd⟩,hb⟩
    obtain ⟨p,hp⟩ := (blocks_iff ⟨M,hu⟩).mp hb
    have e : (embed p).val = M := congrArg Subtype.val hp
    refine ⟨p.1.val,p.2.val,?_,p.1.property,p.2.property,?_⟩
    · rw [← e]
      exact restrict_combine _ _
    · rw [← determinant,e,hd]
  · rintro ⟨A,B,h,ha,hb,d⟩
    let p : Blocks := (⟨A,ha⟩,⟨B,hb⟩)
    have e : M = (embed p).val := restrict_inj (h.trans (restrict_combine A B).symm)
    rw [e]
    exact ⟨⟨(embed p).property,(determinant p).trans d⟩,(blocks_iff _).mpr ⟨p,rfl⟩⟩

end
end Physics.Gauge

namespace Physics.ThermalGauge
noncomputable section
open Matrix Equilibrium.Heat Gauge
open scoped Matrix
set_option maxHeartbeats 950000
universe u v

/-- The log ratio of the determinants of the empty and occupied correlations. -/
def logOdds (C : Five) : ℝ := Real.log (((1-C).det / C.det).re)

theorem logOdds_conjugate (C : Five) (u : U 5) :
    logOdds (u.val * C * u.valᴴ) = logOdds C := by
  have left : u.valᴴ * u.val = 1 := Matrix.mem_unitaryGroup_iff'.mp u.property
  have right : u.val * u.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.property
  have det_eq (B : Five) : (u.val * B * u.valᴴ).det = B.det := by
    rw [Matrix.mul_assoc,Matrix.det_mul_comm,Matrix.mul_assoc,left,Matrix.mul_one]
  have comp : 1 - u.val * C * u.valᴴ = u.val * (1-C) * u.valᴴ := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,right]
  rw [logOdds,logOdds,comp,det_eq,det_eq]

private theorem occupied (b : Temp) :
    correlation resolved b =
      Matrix.diagonal (fun i => ((Response.occ b.val (if i.val < 3 then 5/2 else 3/2) : ℝ) : ℂ)) := by
  rw [diagonalForm]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply,smul_eq_mul]
  by_cases e : i = j
  · subst j
    fin_cases i <;> simp [w,gap]
  · simp [e]

theorem determinant_ratio (b : Temp) :
    let C := correlation resolved b
    C.det ≠ 0 ∧ (1-C).det / C.det = (Real.exp (21*b.val/2) : ℂ) := by
  let E (i : Fin 5) : ℝ := if i.val < 3 then 5/2 else 3/2
  let p (i : Fin 5) : ℂ := Response.occ b.val (E i)
  have nz : ∏ i, p i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Complex.ofReal_ne_zero.mpr
    unfold Response.occ
    positivity
  have eq : ∏ i, (1-p i) = (Real.exp (21 * b.val / 2) : ℂ) * ∏ i, p i := by
    have sum : 21 * b.val / 2 = ∑ i, b.val * E i := by
      simp [Fin.sum_univ_succ,E]
      ring
    rw [sum,Real.exp_sum,Complex.ofReal_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have prob : 1 - Response.occ b.val (E i) =
        Real.exp (b.val*E i) * Response.occ b.val (E i) := by
      unfold Response.occ
      field_simp
      ring
    simpa only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul] using
      congrArg Complex.ofReal prob
  rw [occupied]
  change (Matrix.diagonal p).det ≠ 0 ∧
    (1 - Matrix.diagonal p).det / (Matrix.diagonal p).det = _
  have sub : 1 - Matrix.diagonal p = Matrix.diagonal (fun i => 1 - p i) := by
    rw [← Matrix.diagonal_sub (fun _ => 1) p,Matrix.diagonal_one]
  rw [sub,Matrix.det_diagonal,Matrix.det_diagonal,eq,mul_div_cancel_right₀ _ nz]
  exact ⟨nz,rfl⟩

theorem logOdds_resolved (b : Temp) :
    logOdds (correlation resolved b) = 21 * b.val / 2 := by
  rw [logOdds,(determinant_ratio b).2,Complex.ofReal_re,Real.log_exp]

theorem logOdds_from_solution {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (h : ℝ) (b : Temp) (u : U 5) :
    logOdds (u.val * correlation (y.2.2 h) b * u.valᴴ) = 21 * b.val / 2 := by
  rw [logOdds_conjugate]
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  exact logOdds_resolved b

def combineReadings (t : ℝ) (Y : Five) : Five :=
  let b := 2*t/21
  let x : ℂ := Response.occ b (5/2)
  let d := (Response.occ b (3/2) : ℂ) - x
  x • (1 : Five) + (d/5) • (Y + (2 : ℂ) • (1 : Five))

theorem reconstruct (b : Temp) (u : U 5) :
    let C := u.val * correlation resolved b * u.valᴴ
    combineReadings (logOdds C) (chargeMatrix C) = C := by
  have right : u.val * u.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.property
  have t : (∑ i, w i) = 2 := by norm_num [w,Fin.sum_univ_succ]
  dsimp only
  rw [logOdds_conjugate,logOdds_resolved,conjugate,(projection b).2,combineReadings]
  simp only [show 2*(21*b.val/2)/21 = b.val by ring, centered, trace_diagonal, t,
    diagonalForm, gap, Complex.ofReal_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,right]
  module

def measured (p : Profile) (C : Five) : Prop :=
  ∃ (b : Temp) (u : U 5), C = u.val * correlation p b * u.valᴴ

def ChargeShape (Y : Five) : Prop :=
  Y.IsHermitian ∧ Y.trace = 0 ∧ Y * Y = Y + (6:ℂ) • (1 : Five)

private theorem rotate {Y : Five} (h : ChargeShape Y) (u : U 5) :
    ChargeShape (u.val * Y * u.valᴴ) := by
  have l : u.valᴴ * u.val = 1 := Matrix.mem_unitaryGroup_iff'.mp u.property
  have r : u.val * u.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u.property
  refine ⟨?_,?_,?_⟩
  · change (u.val * Y * u.valᴴ)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,h.1.eq,Matrix.mul_assoc]
  · rw [trace_mul_cycle,l,Matrix.one_mul,h.2.1]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (u.val * Y),
      l, Matrix.mul_one,Matrix.mul_assoc u.val,h.2.2,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,r]

private theorem diagonal_root {d : Fin 5 → ℂ} (q : ChargeShape (diagonal d)) (i : Fin 5) :
    d i = 3 ∨ d i = -2 := by
  have e := congrArg (fun M : Five => M i i) q.2.2
  simp only [diagonal_mul_diagonal,diagonal_apply_eq,Matrix.add_apply,Matrix.smul_apply,
    one_apply_eq,smul_eq_mul,mul_one] at e
  have z : (d i - 3)*(d i - -2) = 0 := by linear_combination e
  simpa only [mul_eq_zero,sub_eq_zero] using z

private theorem multiplicity {d : Fin 5 → ℂ} (q : ChargeShape (diagonal d)) :
    Fintype.card {i : Fin 5 // d i = 3} = 2 := by
  classical
  have t : ∑ i, d i = 0 := by simpa only [trace_diagonal] using q.2.1
  have e (i : Fin 5) : d i = 5*(if d i = 3 then 1 else 0) - 2 := by
    rcases diagonal_root q i with hi|hi <;> norm_num [hi]
  have s := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 5)) = _) (fun i _ => e i)
  rw [t,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin] at s
  rw [Fintype.card_subtype]
  have h : ((Finset.univ.filter (fun i => d i = 3)).card : ℂ) = 2 := by
    norm_num at s
    linear_combination -s/5
  exact_mod_cast h

private theorem same_spectrum {d c : Fin 5 → ℂ}
    (p : ChargeShape (diagonal d)) (q : ChargeShape (diagonal c)) :
    ∃ e : Equiv.Perm (Fin 5), d ∘ e = c := by
  classical
  let P := fun i => c i = 3
  let Q := fun i => d i = 3
  have h : Fintype.card {i // P i} = Fintype.card {i // Q i} :=
    (multiplicity q).trans (multiplicity p).symm
  let f := Fintype.equivOfCardEq h
  let g : {i // ¬P i} ≃ {i // ¬Q i} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,h])
  let e := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr f g).trans (Equiv.sumCompl Q))
  refine ⟨e,?_⟩
  funext i
  obtain ⟨j,rfl⟩ := (Equiv.sumCompl P).surjective i
  rw [Function.comp_apply]
  change d ((Equiv.sumCompl Q) ((Equiv.sumCongr f g)
    ((Equiv.sumCompl P).symm ((Equiv.sumCompl P) j)))) = _
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl a => exact Eq.trans (show d (f a).val = 3 from (f a).property) (Eq.symm a.property)
  | inr a =>
    exact ((diagonal_root p (g a).val).resolve_left (g a).property).trans
      ((diagonal_root q a.val).resolve_left a.property).symm

private theorem model_shape :
    ∃ c : Fin 5 → ℂ, centered (diagonal w) = diagonal c ∧ ChargeShape (diagonal c) := by
  let c (i : Fin 5) : ℂ := 5*w i - 2
  have t : (∑ i, w i) = 2 := by norm_num [w,Fin.sum_univ_succ]
  refine ⟨c,?_,?_,?_,?_⟩
  · rw [centered,trace_diagonal,t]
    ext i j
    simp only [Matrix.smul_apply,Matrix.one_apply,Matrix.sub_apply,diagonal_apply,smul_eq_mul,c]
    split <;> ring
  · change (diagonal c)ᴴ = diagonal c
    ext i j
    by_cases h : i = j
    · subst j
      fin_cases i <;> norm_num [c,w]
    · simp [conjTranspose_apply,h,Ne.symm h]
  · rw [trace_diagonal]
    norm_num [c,w,Fin.sum_univ_succ]
  · rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      fin_cases i <;> norm_num [c,w]
    · simp [h]

/-- The normalized charge orbit has an intrinsic description in the
five-dimensional Hermitian space. -/
theorem orbit_iff (Y : Five) :
    (∃ u : U 5, Y = u.val * centered (diagonal w) * u.valᴴ) ↔ ChargeShape Y := by
  obtain ⟨c,hc,q⟩ := model_shape
  rw [hc]
  constructor
  · rintro ⟨u,rfl⟩
    exact rotate q u
  · intro h
    let a : U 5 := h.1.eigenvectorUnitary
    let d (i : Fin 5) : ℂ := h.1.eigenvalues i
    have spec : Y = a.val * diagonal d * a.valᴴ := h.1.spectral_theorem
    have diag : a.valᴴ * Y * a.val = diagonal d := by
      have f := h.1.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at f
      exact f
    have p : ChargeShape (diagonal d) := by
      rw [← diag]
      simpa only [Unitary.coe_star,star_eq_conjTranspose,conjTranspose_conjTranspose] using
        rotate h (star a)
    obtain ⟨e,he⟩ := same_spectrum p q
    let V := a.val.submatrix id e
    have unit : V ∈ Matrix.unitaryGroup (Fin 5) ℂ := by
      apply Matrix.mem_unitaryGroup_iff.mpr
      change V * Vᴴ = 1
      have r : a.val * a.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp a.property
      rw [show V = a.val.submatrix id e from rfl,conjTranspose_submatrix,
        submatrix_mul_equiv,r]
      rfl
    refine ⟨⟨V,unit⟩,?_⟩
    change Y = a.val.submatrix id e * diagonal c * (a.val.submatrix id e)ᴴ
    rw [← he,← submatrix_diagonal_equiv,conjTranspose_submatrix,submatrix_mul_equiv,
      submatrix_mul_equiv,← spec]
    rfl

/-- Every positive log ratio and every normalized charge with the intrinsic
matrix identities reconstruct exactly one correlation. -/
theorem readings_iff {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (h t : ℝ) (Y C : Five) :
    (measured (y.2.2 h) C ∧ logOdds C = t ∧ chargeMatrix C = Y) ↔
      0 < t ∧ ChargeShape Y ∧ C = combineReadings t Y := by
  obtain ⟨_,rfl⟩ := (Comparison.complete S y).mp r
  change (measured resolved C ∧ logOdds C = t ∧ chargeMatrix C = Y) ↔ _
  constructor
  · rintro ⟨⟨b,u,rfl⟩,rfl,rfl⟩
    refine ⟨?_,?_,(reconstruct b u).symm⟩
    · have hb : 0 < b.val := b.property
      rw [logOdds_conjugate,logOdds_resolved]
      positivity
    · rw [conjugate,(projection b).2]
      exact (orbit_iff _).mp ⟨u,rfl⟩
  · rintro ⟨ht,s,rfl⟩
    obtain ⟨u,rfl⟩ := (orbit_iff _).mpr s
    let b : Temp := ⟨2*t/21, by change 0 < 2*t/21; positivity⟩
    have eq : logOdds (u.val * correlation resolved b * u.valᴴ) = t := by
      rw [logOdds_conjugate,logOdds_resolved]
      change 21*(2*t/21)/2 = t
      ring
    have val := conjugate (correlation resolved b) u
    rw [(projection b).2] at val
    have x := reconstruct b u
    dsimp only at x
    rw [eq,val] at x
    rw [x]
    exact ⟨⟨b,u,rfl⟩,eq,val⟩

theorem coordinates {L : Type u} {G : Type v} {S : Foundation.Root.Consequence L G}
    {y : (ℝ → Trial) × AllScales} (r : Comparison.run S y) (h t : ℝ) (Y : Five) :
    (∃! C, measured (y.2.2 h) C ∧ logOdds C = t ∧ chargeMatrix C = Y) ↔
      0 < t ∧ ChargeShape Y := by
  rw [existsUnique_congr fun C => readings_iff r h t Y C]
  exact ⟨fun ⟨_,⟨p,q,_⟩,_⟩ => ⟨p,q⟩,fun ⟨p,q⟩ => ⟨_,⟨p,q,rfl⟩,fun _ h => h.2.2⟩⟩

end
end Physics.ThermalGauge
