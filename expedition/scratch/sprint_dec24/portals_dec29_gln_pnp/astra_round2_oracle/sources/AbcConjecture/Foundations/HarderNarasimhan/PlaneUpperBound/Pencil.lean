module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneUpperBound.Cells
public import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.TernaryForms

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
namespace PlaneUpperBound
open HarderNarasimhan HarderNarasimhan.PlaneUpperBound PP.Sub FiniteLengthSystem TernaryForms
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem card_allRationalNodes : (allRationalNodes p K).card = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [allRationalNodes, Finset.card_map, Finset.card_univ, this, Fintype.card_option, ZMod.card]

theorem totalRange_ofNodes_allN (z : OnePoint K → M.F) (R : ℕ) : (ofNodes (allRationalNodes p K) z R).RR = (p + 1) * R := by
  simp [Data.RR, ofNodes, card_allRationalNodes]

theorem exists_node {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerLabel (y t) R) (v : Fin (allRationalNodes p K).card) :
    ∃ t, (ofNodes (allRationalNodes p K) (onRat p y) R).g v = nodeMat (rat p t) ∧
      (ofNodes (allRationalNodes p K) (onRat p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((allRationalNodes p K).equivFin.symm v).2
  refine ⟨t, congrArg nodeMat ht.symm, ?_⟩
  change intPart R (y (Function.invFun (rat p) ((allRationalNodes p K).equivFin.symm v).1)) = _
  rw [← ht, Function.leftInverse_invFun (rat p).injective, (hy t).intPart]

variable (K) in
def lineBlock (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def shear (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem det_lineBlock (j : OnePoint (ZMod p)) : (lineBlock K j).det ≠ 0 := by
  cases j <;> simp [lineBlock]

theorem det_lineMat (j : OnePoint (ZMod p)) (a : ZMod p) : (lineMat (K := K) p j a).det ≠ 0 := by
  cases j <;> simp [lineMat, Matrix.det_fin_three]

theorem lineMat_one (j : OnePoint (ZMod p)) (a : ZMod p) : lineMat (K := K) p j a 1 = Pi.single 0 1 := by
  funext i
  cases j <;> fin_cases i <;> simp [lineMat]

theorem lineMat_eq (j : OnePoint (ZMod p)) (a : ZMod p) :
    lineMat (K := K) p j a = shear (algebraMap _ K a) * lineMat p j 0 := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [lineMat, shear, Matrix.mul_apply, Fin.sum_univ_three]

theorem isBlock_lineMat (j : OnePoint (ZMod p)) :
    IsBlock (lineMat (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (lineBlock K j) := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [lineMat, lineBlock, Equiv.swap_apply_def]

theorem isBlock_shear (a : K) : IsBlock (shear a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  ext r i
  fin_cases r <;> fin_cases i <;> simp [shear, Equiv.swap_apply_def]

theorem act_ternarySymPowerMatrix_inv {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : Mon n → M.W) :
    act M.W (ternarySymPowerMatrix g⁻¹ n) (act M.W (ternarySymPowerMatrix g n) y) = y := by
  rw [act_act, ← ternarySymPowerMatrix_mul, Matrix.mul_nonsing_inv g hg.isUnit, ternarySymPowerMatrix_one, act_one]

variable (P : Plane p M) {n : ℕ}

theorem mem_E {x : Mon n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : Mon n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (lineCond (lineMat p j a) (P.z j a) P.c.R n).1 := by
  rw [Plane.E, mem_inf, lineCond, ternarySymPowerMatrix_one, PP.Sub.map_one, mem_directSumSub]
  simp only [BundleJets.mem_iInf]

def chain (n i : ℕ) : M.Sub (Mon n) :=
  P.E n ⊓ directSumSub fun m : Mon n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)

theorem coeff_mem_step {i : ℕ} {j : OnePoint (ZMod p)} {y : Mon n → M.W}
    (hy : act M.W (ternarySymPowerMatrix (lineMat (K := K) p j 0) n) y ∈ (chain P n i).1) (m : Mon n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hm : m.1 1 ≤ n := by have := sum_perm 1 m; simp at this; omega
  have hd : n - m.1 1 ≤ n := Nat.sub_le ..
  obtain ⟨r, hr⟩ := exists_slice (Equiv.swap 1 2) hd (m := m) (by simp; omega)
  have : y ∘ slice (Equiv.swap 1 2) hd ∈
      (directSumSub fun _ => P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
    refine mem_directSum_of_act (formMat_det (det_lineBlock j) _) ?_
    rw [← (isBlock_lineMat j).act_slice hd]
    refine (mem_directSumSub _ _).2 fun r => ?_
    have e : (slice (finRotate 3) hd r).1 0 = m.1 1 := (slice_two (finRotate 3) hd r).trans (by omega)
    simpa only [e, Function.comp_apply] using (mem_directSumSub _ _).1 hy.2 (slice (finRotate 3) hd r)
  simpa only [Function.comp_apply, hr] using (mem_directSumSub _ _).1 this r

abbrev star (j : OnePoint (ZMod p)) : Data M (allRationalNodes p K).card := ofNodes (allRationalNodes p K) (pencilLabelsAtDirection P.c.z P.z j) P.c.R

theorem slice_mem_Gam {j : OnePoint (ZMod p)} {y : Mon n → M.W}
    (hy : act M.W (ternarySymPowerMatrix (lineMat (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    act M.W (formMat (nodeMat (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).Gam (d + 1)).1 := by
  refine BundleJets.mem_iInf.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ := exists_node (y := fun t => t.elim P.c.z (P.z j)) (R := P.c.R)
    (fun t => by cases t; exacts [P.c.int, P.int j _]) v
  change _ ∈ (FrobeniusContact.flag ((star P j).g v) (fun r => ((star P j).z v).step (P.c.R - r)) (d + 1)).1
  rw [show (star P j).g v = _ from hg, show (star P j).z v = _ from hz]
  cases t with
  | infty =>
    refine ⟨_, (mem_directSumSub _ _).2 fun r => ?_, rfl⟩
    have hy' : act M.W (ternarySymPowerMatrix (lineMat (K := K) p j 0) n) y ∈ (chain P n 0).1 :=
      ⟨hy, (mem_directSumSub _ _).2 fun m => by simpa using ((mem_E P).1 hy).1 m⟩
    have e : (slice (Equiv.swap 0 1) hd r).1 1 = r := slice_zero (Equiv.swap 0 1) hd r
    simpa [e] using coeff_mem_step P hy' (slice (Equiv.swap 0 1) hd r)
  | coe a =>
    obtain ⟨y', hy', e⟩ := ((mem_E P).1 hy).2 j a
    rw [lineMat_eq, ternarySymPowerMatrix_mul, act_mul] at e
    obtain rfl : act M.W (ternarySymPowerMatrix (shear (algebraMap _ K a)) n) y' = y := by
      rw [← act_ternarySymPowerMatrix_inv (det_lineMat j 0) y, ← e, act_ternarySymPowerMatrix_inv (det_lineMat j 0)]
    rw [(isBlock_shear _).act_slice hd, act_act, ← formMat_mul]
    refine flag_le_flag (c := -1) (by rw [det_nodeMat]; exact one_ne_zero) ?_
      (fun r r' h => Fil.anti _ (sub_le_sub_left (by exact_mod_cast h) _)) _ ⟨_, (mem_directSumSub _ _).2 fun r => ?_, rfl⟩
    · funext i
      fin_cases i <;> simp [nodeMat, rat, Matrix.mul_apply, Fin.sum_univ_two]
    · have e : (slice 1 hd r).1 0 = r := slice_zero 1 hd r
      simpa [e] using (mem_directSumSub _ _).1 hy' (slice 1 hd r)

variable [Infinite K]

theorem H_step (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).labelWordSubbundle ((star P j).idx a)).subbundleGradedFiber (nodeMat OnePoint.infty) P.c := rfl

theorem intLab_H (j : OnePoint (ZMod p)) : IsIntegerLabel (P.H j) ((p + 1) * P.c.R) := by
  have hg : (nodeMat (K := K) OnePoint.infty).det ≠ 0 := by rw [det_nodeMat]; exact one_ne_zero
  rw [← totalRange_ofNodes_allN (K := K) (pencilLabelsAtDirection P.c.z P.z j)]
  refine ⟨fun a => by simp only [H_step, Data.idx, Int.ceil_intCast], ?_, ?_⟩
  · have : (star P j).labelWordSubbundle ((star P j).idx (-(star P j).RR)) = Subbundle₂.const ⊤ := Subbundle₂.ext (funext fun e =>
      (Data.hFam_top _ (by rw [Data.idx, Int.ceil_neg, Int.floor_natCast]; omega) e).trans (Subbundle₂.const_top e).symm)
    rw [H_step, this, Subbundle₂.subbundleGradedFiber_const hg, Cells.grSub_top]
  · have h₀ : (star P j).idx ((star P j).RR + 1) = 0 := by
      rw [Data.idx, Int.ceil_add_one, Int.ceil_natCast]; omega
    have : (star P j).labelWordSubbundle 0 = Subbundle₂.const ⊥ :=
      Subbundle₂.ext (funext fun e => (Data.hFam_zero _ e).trans (Subbundle₂.const_bot e).symm)
    rw [H_step, h₀, this, Subbundle₂.subbundleGradedFiber_const hg, Cells.grSub_bot]

theorem proj_mem_H {j : OnePoint (ZMod p)} {y : Mon n → M.W} {m : Mon n}
    (hy : act M.W (ternarySymPowerMatrix (lineMat (K := K) p j 0) n) y ∈ (chain P n (m.1 1)).1) {π}
    (hπ : IsProj P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hm := sum_perm 1 m
  simp only [Equiv.Perm.one_apply] at hm
  have hd : m.1 1 + m.1 0 ≤ n := by omega
  obtain ⟨i, hi⟩ := exists_slice (Equiv.swap 0 1) hd (m := m) (by simp [Equiv.swap_apply_def]; omega)
  have e : ∀ r, (slice (Equiv.swap 0 1) hd r).1 1 = r := slice_zero (Equiv.swap 0 1) hd
  have hi' : m.1 1 = i := by rw [← e, hi]
  have idx : (star P j).idx (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 1 + m.1 0 + 1 := by
    rw [Data.idx, Int.ceil_sub_natCast, Int.ceil_natCast, totalRange_ofNodes_allN]
    omega
  rw [H_step, idx]
  have := IsProj.lead_mem P.c (𝔟 := (star P j).labelWordSubbundle _) (by rw [det_nodeMat]; exact one_ne_zero)
    ((star P j).Gam_le_hFam le_rfl (slice_mem_Gam P hy.1 hd)) (i := i)
    (fun r => by simpa only [e, ← hi', Function.comp_apply] using coeff_mem_step P hy (slice (Equiv.swap 0 1) hd r))
    (hi' ▸ hπ)
  simpa only [Function.comp_apply, hi] using this

end PlaneUpperBound
end AbcFoundations.JetTheory
