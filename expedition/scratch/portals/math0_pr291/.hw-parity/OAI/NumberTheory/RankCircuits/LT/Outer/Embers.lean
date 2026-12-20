/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Classic.Score
public import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence
public import Mathlib.Analysis.Fourier.ZMod
public import OAI.NumberTheory.RankCircuits.XL.Seed.Might

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

open UpperHalfPlane CongruenceSubgroup ModularForm MeasureTheory
open Classic Classic.Cadence
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open scoped Real Asymptotics

def embers : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | ∃ f, Global 1 f ∧ Classic.Score f a}
  zero_mem' := ⟨_,.zero,.zero⟩
  add_mem' := by rintro _ _ ⟨_,h,s⟩ ⟨_,j,u⟩; exact ⟨_,h.add j,s.add u⟩
  smul_mem' := by rintro _ _ ⟨_,h,s⟩; exact ⟨_,h.smul _,s.smul _⟩

namespace Embers

variable {M : ℕ} [NeZero M] {a : ℕ → ℂ}

lemma ripple (ha : a ∈ embers) (j : ZMod M) :
    (fun n : ℕ => a n * ZMod.stdAddChar (j * (n : ZMod M))) ∈ embers := by
  obtain ⟨f,h,s⟩ := ha
  refine ⟨_,h.slash (Umat (j.val/M)),?_⟩
  convert s.shift (j.val/M) using 1
  · funext z
    rw [slash_U,slash_U]
  funext n
  have hj := ZMod.stdAddChar_coe (N := M) ((j.val : ℤ) * n)
  push_cast at hj ⊢
  rw [ZMod.natCast_zmod_val] at hj
  rw [hj, ← Complex.exp_nat_mul]
  ring_nf

lemma color (ha : a ∈ embers) (c : ZMod M → ℂ) :
    (fun n : ℕ => c n * a n) ∈ embers := by
  obtain ⟨d,rfl⟩ := ZMod.dft.surjective c
  convert embers.sum_mem (t := Finset.univ)
    (fun j _ => embers.smul_mem (d j) (ripple ha (-j))) using 1
  funext n
  rw [ZMod.dft_apply, Finset.sum_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul, Pi.smul_apply, neg_mul]
  ring

lemma initial (f : CuspForm (Gamma1 M) 1) :
    (fun n : ℕ => (qExpansion 1 f).coeff n) ∈ embers :=
  ⟨_,of_gamma1 f,hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f (one_period M))
    f.holo' (ModularFormClass.bdd_at_infty f)⟩

lemma continueL (E : Seed.Echo) (h : E.coeff ∈ embers) :
    ∃ A, Differentiable ℂ A ∧ ∀ s : ℂ, 1 < s.re → A s = diskGamma s * E.L s := by
  obtain ⟨f,hf,ha⟩ := h
  obtain ⟨N,_,hi⟩ := hf.inv
  refine ⟨_, CuspForm.differentiable_Λ (by decide : (0:ℤ) < 1) (hf.bundle hi), ?_⟩
  intro s hs
  rw [CuspForm.Λ_eq_mellin, diskGamma,wave,mul_assoc,mul_comm s,
    Complex.ofReal_neg,neg_mul,← mul_neg,Complex.ofReal_log (by positivity : 0 ≤ (2*π : ℝ)),
    ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : (2*π : ℝ) ≠ 0))]
  simpa only [ray, div_one, Global.coe_bundle] using
    mellin_score ha E.coeff_zero (one_pos.trans hs) (E.lSeries hs) one_pos

end Embers

end OAI.NumberTheory.RankCircuits.LT.Outer
