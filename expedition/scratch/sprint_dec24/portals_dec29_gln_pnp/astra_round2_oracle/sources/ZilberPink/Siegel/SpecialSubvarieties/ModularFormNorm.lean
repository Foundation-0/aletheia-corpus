import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section

namespace SiegelZilberPink.WeaklySpecialDomains

open Matrix Complex

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}

private theorem differentiableOn_finset_prod {ι : Type*} (u : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ u, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem differentiableOn_det {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) :
    DifferentiableOn ℂ (fun x => (M x).det) s := by
  simp_rw [det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (differentiableOn_finset_prod _ fun i _ => hM _ _)

omit [DecidableEq n] in
private theorem differentiableOn_mul_apply {M N : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s)
    (hN : ∀ i j, DifferentiableOn ℂ (fun x => N x i j) s) (i j : n) :
    DifferentiableOn ℂ (fun x => (M x * N x) i j) s := by
  simp_rw [mul_apply]
  exact DifferentiableOn.fun_sum fun l _ => (hM i l).mul (hN l j)

private theorem differentiableOn_inv_apply {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) (hd : ∀ x ∈ s, (M x).det ≠ 0)
    (i j : n) : DifferentiableOn ℂ (fun x => (M x)⁻¹ i j) s := by
  have hinv : ∀ x, (M x)⁻¹ i j = ((M x).det)⁻¹ * ((M x).updateRow j (Pi.single i 1)).det := by
    intro x
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp_rw [hinv]
  refine ((differentiableOn_det hM).inv hd).mul (differentiableOn_det fun a b => ?_)
  by_cases hab : a = j
  · simp [updateRow_apply, hab]
  · simpa [updateRow_apply, hab] using hM a b

end Calculus

variable {g : ℕ}

private theorem differentiableOn_affine_apply (P Q : Pt g) (S : Set (Fin g → Fin g → ℂ))
    (i j : Fin g) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (P * of τ + Q) i j) S := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  exact Differentiable.differentiableOn (by fun_prop)

section Action

variable (hL : L2)
include hL

private theorem act_mem (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) : act γ.1 τ ∈ siegel g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem act_mul (δ γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (δ * γ).1 τ = act δ.1 (act γ.1 τ) := by
  have hm : toQ (δ * γ).1 = toQ δ.1 * toQ γ.1 := by
    simpa [toQ] using Matrix.map_mul (f := Int.castRingHom ℚ) (L := δ.1) (M := γ.1)
  simp only [(hL g).1]
  rw [hm]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).2.2 _ ((hL g).2.1 δ).1

private theorem den_det_ne (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) : (den γ.1 τ).det ≠ 0 :=
  (((hL g).2.1 γ).2 τ hτ).1

private theorem den_mul (δ γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    den (δ * γ).1 τ = den δ.1 (act γ.1 τ) * den γ.1 τ :=
  (((hL g).2.1 γ).2 τ hτ).2 δ

end Action

private def slash (k : ℕ) (h : Pt g → ℂ) (γ : Sp g) (τ : Pt g) : ℂ :=
  h (act γ.1 τ) / (den γ.1 τ).det ^ k

section Slash

variable (hL : L2) {k : ℕ} {h : Pt g → ℂ}
include hL

private theorem slash_act (γ δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    slash k h γ (act δ.1 τ) = (den δ.1 τ).det ^ k * slash k h (γ * δ) τ := by
  have h₁ := den_det_ne hL δ hτ
  have h₂ := den_det_ne hL γ (act_mem hL δ hτ)
  rw [slash, slash, act_mul hL γ δ hτ, den_mul hL γ δ hτ, det_mul, mul_pow]
  field_simp

private theorem slash_left {Γ' : Subgroup (Sp g)} (hh : IsForm Γ' k h) {η : Sp g} (hη : η ∈ Γ')
    (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) : slash k h (η * γ) τ = slash k h γ τ := by
  have h₁ := den_det_ne hL γ hτ
  have h₂ := den_det_ne hL η (act_mem hL γ hτ)
  rw [slash, slash, act_mul hL η γ hτ, hh.inv η hη _ (act_mem hL γ hτ), den_mul hL η γ hτ,
    det_mul, mul_pow]
  field_simp

private theorem slash_eq_zero {γ : Sp g} {τ : Pt g} (hτ : τ ∈ siegel g) :
    slash k h γ τ = 0 ↔ h (act γ.1 τ) = 0 := by
  simp [slash, den_det_ne hL γ hτ]

private theorem slash_holo {Γ' : Subgroup (Sp g)} (hh : IsForm Γ' k h) (γ : Sp g) :
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => slash k h γ (of τ))
      {τ | of τ ∈ siegel g} := by
  have hd : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | of τ ∈ siegel g}, (den γ.1 (of τ)).det ≠ 0 :=
    fun τ hτ => den_det_ne hL γ hτ
  have hden : ∀ i j, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => den γ.1 (of τ) i j)
      {τ | of τ ∈ siegel g} := fun i j => differentiableOn_affine_apply _ _ _ i j
  have hact : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => fun i j => act γ.1 (of τ) i j)
      {τ | of τ ∈ siegel g} := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact differentiableOn_mul_apply (fun a b => differentiableOn_affine_apply _ _ _ a b)
      (differentiableOn_inv_apply hden hd) i j
  have hcomp : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => h (act γ.1 (of τ)))
      {τ | of τ ∈ siegel g} :=
    hh.holo.comp hact fun τ hτ => act_mem hL γ hτ
  have hpow : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (den γ.1 (of τ)).det ^ k)
      {τ | of τ ∈ siegel g} := (differentiableOn_det hden).pow k
  simp_rw [slash, div_eq_mul_inv]
  exact hcomp.mul (hpow.inv fun τ hτ => pow_ne_zero _ (hd τ hτ))

private theorem slash_bound {Γ' : Subgroup (Sp g)} (hh : IsForm Γ' k h) (γ γ₀ : Sp g) {c : ℝ}
    (hc : 0 < c) : ∃ C : ℝ, ∀ τ ∈ siegel g,
      (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
        ‖slash k h γ (act γ₀.1 τ)‖ ≤ C * ‖(den γ₀.1 τ).det‖ ^ k := by
  obtain ⟨C, hC⟩ := hh.bdd (γ * γ₀) c hc
  refine ⟨C, fun τ hτ hy => ?_⟩
  have h₁ := hC τ hτ hy
  rw [den_mul hL γ γ₀ hτ, det_mul, norm_mul, mul_pow, act_mul hL γ γ₀ hτ] at h₁
  have hpos : 0 < ‖(den γ.1 (act γ₀.1 τ)).det‖ ^ k :=
    pow_pos (norm_pos_iff.2 (den_det_ne hL γ (act_mem hL γ₀ hτ))) k
  rw [slash, norm_div, norm_pow, div_le_iff₀ hpos]
  linarith

end Slash

end SiegelZilberPink.WeaklySpecialDomains

open SiegelZilberPink SiegelZilberPink.WeaklySpecialDomains Complex in
theorem SiegelZilberPink.WeaklySpecialDomains.modularFormNorm_of : SiegelZilberPink.L2 → SiegelZilberPink.ModularFormNorm := by
  intro hL g Γ Γ' k h hfin hh
  classical
  have := hfin
  let _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Fintype.ofFinite _
  let rep : Γ ⧸ Γ'.subgroupOf Γ → Sp g := fun q => ((Quotient.out q : Γ) : Sp g)⁻¹
  have key : ∀ (x : Γ) (τ : Pt g), τ ∈ siegel g →
      slash k h (rep (x : Γ ⧸ Γ'.subgroupOf Γ)) τ = slash k h (x : Sp g)⁻¹ τ := by
    intro x τ hτ
    obtain ⟨η, hη⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) x
    have hη' : ((η : Γ) : Sp g)⁻¹ ∈ Γ' := Γ'.inv_mem (Subgroup.mem_subgroupOf.1 η.2)
    simp only [rep]
    rw [hη, Subgroup.coe_mul, mul_inv_rev]
    exact slash_left hL hh hη' _ hτ
  refine ⟨fun τ => ∏ q, slash k h (rep q) τ, ⟨k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ), ?_, ?_, ?_⟩, ?_⟩
  · exact differentiableOn_finset_prod _ fun q _ => slash_holo hL hh (rep q)
  · intro δ hδ τ hτ
    let d : Γ := ⟨δ, hδ⟩
    calc ∏ q, slash k h (rep q) (act δ.1 τ)
        = ∏ q, (den δ.1 τ).det ^ k * slash k h (rep (d⁻¹ • q)) τ := by
          refine Finset.prod_congr rfl fun q _ => ?_
          rw [slash_act hL (rep q) δ hτ]
          have hq : d⁻¹ • q = ((d⁻¹ * Quotient.out q : Γ) : Γ ⧸ Γ'.subgroupOf Γ) := by
            conv_lhs => rw [← QuotientGroup.out_eq' q]
            exact MulAction.Quotient.smul_mk _ _ _
          rw [hq, key _ τ hτ]
          congr 2
          simp [rep, d]
      _ = (den δ.1 τ).det ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) *
            ∏ q, slash k h (rep q) τ := by
          have hperm : ∏ q, slash k h (rep (d⁻¹ • q)) τ = ∏ q, slash k h (rep q) τ :=
            Fintype.prod_equiv (MulAction.toPerm d⁻¹) _ _ fun q => rfl
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, hperm]
  · intro γ₀ c hc
    choose C hC using fun q => slash_bound hL hh (rep q) γ₀ hc
    refine ⟨∏ q, C q, fun τ hτ hy => ?_⟩
    rw [norm_prod]
    calc ∏ q, ‖slash k h (rep q) (act γ₀.1 τ)‖
        ≤ ∏ q, (C q * ‖(den γ₀.1 τ).det‖ ^ k) :=
          Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => hC q τ hτ hy
      _ = (∏ q, C q) * ‖(den γ₀.1 τ).det‖ ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  · intro τ hτ
    simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨rep q, Γ.inv_mem (Quotient.out q).2, (slash_eq_zero hL hτ).1 hq⟩
    · rintro ⟨γ, hγ, h₀⟩
      refine ⟨(((⟨γ, hγ⟩ : Γ)⁻¹ : Γ) : Γ ⧸ Γ'.subgroupOf Γ), ?_⟩
      rw [key _ τ hτ, slash_eq_zero hL hτ]
      simpa using h₀
