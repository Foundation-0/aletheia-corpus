module

public import AbcConjecture.Foundations.JetTheory.Bands.Squeeze.GradingPreservingDegenerations
public import AbcConjecture.Foundations.JetTheory.Bands.Profile

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Squeeze
open HCone Hadamard Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {X : Member a} (B : BandSystem X)

def gradings : Set (M.F × M.F) :=
  {g | ∃ δ : BoundedBorelProfile (p := p), (∃ s t, s ≠ t ∧ g = ((B.prof δ).leg s, (B.prof δ).leg t)) ∨
    (∃ s, g = ((B.prof δ).F (partner s), (B.prof δ).H (formAt s))) ∨ g = ((B.prof δ).V, (B.prof δ).V')}
theorem leg_mem (δ) {s t} (h : s ≠ t) : ((B.prof δ).leg s, (B.prof δ).leg t) ∈ gradings B := ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem partner_mem (δ s) : ((B.prof δ).F (partner s), (B.prof δ).H (formAt s)) ∈ gradings B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem V_mem (δ) : ((B.prof δ).V, (B.prof δ).V') ∈ gradings B := ⟨δ, .inr (.inr rfl)⟩
theorem gradings_opp : ∀ g ∈ gradings B, Fil.Opp g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  exacts [leg_opp _ h, opp' _ (finForm_formAt s) (formAt_partner_ne s), opp_V _]
theorem partner_keeps (δ ψ s) :
    Fil.Keeps ((B.prof δ).F (partner s)) ((B.prof δ).H (formAt s)) ((B.prof ψ).F (vecAt s)) :=
  (B.compat ψ δ).keepsF (finForm_formAt s) (formAt_partner_ne s) (vecAt_ne_zero s) (.inl (formAt_self s))
theorem gradings_keep_V (ψ) : ∀ g ∈ gradings B, Fil.Keeps g.1 g.2 (B.prof ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (keeps_symm (leg_opp _ h) (opp_V _) ((B.compat δ ψ).V_keeps_leg s).1 ((B.compat δ ψ).V_keeps_leg t).1).1
  · rw [V_eq _ s]
    exact keeps_box (opp' _ (finForm_formAt s) (formAt_partner_ne s)) (partner_keeps B δ ψ s)
      ((B.compat ψ δ).keepsF (finForm_formAt s) (formAt_partner_ne s) (partner_ne_zero s) (.inr ⟨1, by simp⟩))
  · have h₀ := ((B.compat ψ δ).V_keeps_leg ((0 : ZMod p) : OnePoint (ZMod p))).2.1
    rw [vecAt_zero] at h₀
    exact keeps_box (opp_V _) h₀ ((B.compat ψ δ).V_keeps_leg OnePoint.infty).2.1

def Labels (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, ip (z s) ((B.prof δ).F (partner s)) = 0 ∧ ip (z s) ((B.prof δ).H (formAt s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem Labels.keeps (hz : Labels B z) (δ s) :
    Fil.Keeps ((B.prof δ).F (partner s)) ((B.prof δ).H (formAt s)) (z s) :=
  ((gradings_opp B _ (partner_mem B δ s)).keeps_iff _).2 (by rw [(hz δ s).1, (hz δ s).2, add_zero])
theorem Labels.inner_label_V_eq_inner_line (hz : Labels B z) (σ : State (gradings B)) (ψ s) :
    ip (σ.d.fil (z s)) (σ.d.fil (B.prof ψ).V) = ip (σ.d.fil (z s)) (σ.d.fil ((B.prof ψ).F (vecAt s))) := by
  have opp := σ.opp _ (partner_mem B ψ s)
  have h₁ := degen_keeps σ.d opp (hz.keeps ψ s)
  have h₂ := degen_keeps σ.d opp (partner_keeps B ψ ψ s)
  rw [V_eq _ s, (σ.fil_box (partner_mem B ψ s) (partner_keeps B ψ ψ s)).1,
    Par.inner_box_of_parallel opp ((opp.keeps_iff _).1 h₂.1) ((opp.keeps_iff _).1 h₁.1), h₁.2.1, (hz ψ s).1, add_zero]
theorem Labels.half_inner_V_le_inner_leg (hz : Labels B z) (σ : State (gradings B)) (ψ s) :
    ip (σ.d.fil (z s)) (σ.d.fil (B.prof ψ).V) / 2 ≤ ip (σ.d.fil (z s)) (σ.d.fil ((B.prof ψ).leg s)) := by
  have h₁ := coneInner_box_superadditive (σ.d.fil (z s)) (σ.d.fil ((B.prof ψ).F (vecAt s))) (σ.d.fil ((B.prof ψ).H (formAt s)))
  have h₂ := inner_le_inner_degen σ.d (z s) ((B.prof ψ).H (formAt s))
  rw [hz.inner_label_V_eq_inner_line, leg, degen_smul, (σ.fil_box (partner_mem B ψ s) (partner_keeps B ψ ψ s)).2, coneInner_smul_right]
  rw [(hz ψ s).2] at h₂
  push_cast
  linarith

def NodeProfileFunctional (z : OnePoint (ZMod p) → M.F) (σ : State (gradings B)) (ψ : BoundedBorelProfile (p := p)) : ℝ :=
  ∑ s, ip (σ.d.fil (z s)) (σ.d.fil (B.prof ψ).V)
theorem card_nodes : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  have h : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_option, ZMod.card, Nat.cast_succ]

theorem sR_foot_state [IsAlgClosed K] (hM : M.mass = 1) (σ : State (gradings B)) {u} (hu : (B.prof u).Unstable) :
    sR (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.fil ((B.prof u).leg s)) = 0 := by
  have hn : ∀ s, nrm ((B.prof u).leg s) = nrm ((B.prof u).leg OnePoint.infty) := fun s => by
    rw [← sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _), nrm_leg_sq, nrm_leg_sq]
  have h₁ : (p - 1) * nrm ((B.prof u).leg OnePoint.infty) = sR (B.prof u).leg := by
    rw [← show nrm _ = _ from hu, Member.star, sR]
    simp only [_root_.one_smul]
  exact sR_foot ((degen_mass σ.d).trans hM) (fun s => σ.d.fil ((B.prof u).leg s))
    (fun s t h => σ.opp ((B.prof u).leg s, (B.prof u).leg t) (leg_mem B u h))
    (fun s => (degen_nrm σ.d _).trans (hn s)) (h₁.trans_le (sR_le_degen hM σ.d (B.prof u).leg))

theorem Labels.sR_sq_le [IsAlgClosed K] (hM : M.mass = 1) (hz : Labels B z) (σ : State (gradings B)) {u}
    (hu : (B.prof u).Unstable) :
    sR z ^ 2 ≤ (p + 1) * ∑ s, nrm (z s) ^ 2 - 2 * NodeProfileFunctional z σ u + 2 * nrm ((B.prof u).f 0) ^ 2 := by
  have hk : (0 : ℝ) < p + 1 := by positivity
  set L : OnePoint (ZMod p) → σ.N.F := fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.fil ((B.prof u).leg s) with hL
  have h₁ : sR z ≤ ∑ s, dist (σ.d.fil (z s)) (L s) := by
    have h := sR_le_add ((degen_mass σ.d).trans hM) (fun s => σ.d.fil (z s)) L
    rw [hL, sR_foot_state hM σ hu, zero_add] at h
    exact (sR_le_degen hM σ.d z).trans h
  have h₂ : ∀ s, (p + 1) * dist (σ.d.fil (z s)) (L s) ^ 2 ≤ (p + 1) * nrm (z s) ^ 2 -
      2 * ip (σ.d.fil (z s)) (σ.d.fil (B.prof u).V) + 2 * nrm ((B.prof u).f 0) ^ 2 / (p + 1) := fun s => by
    have h := hz.half_inner_V_le_inner_leg σ u s
    rw [dist_sq_eq, hL, nrm_smul, coneInner_smul_right, degen_nrm, degen_nrm, mul_pow, nrm_leg_sq]
    push_cast
    have e : ∀ n f i : ℝ, (p + 1 : ℝ) * (n + (2 / (p + 1)) ^ 2 * (f / 2) - 2 * (2 / (p + 1) * i)) =
        (p + 1) * n - 4 * i + 2 * f / (p + 1) := fun n f i => by field_simp; ring
    rw [e]
    linarith
  have h₃ := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => dist (σ.d.fil (z s)) (L s))
  rw [Finset.card_univ, card_nodes, Finset.mul_sum] at h₃
  have h₄ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₂ s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (2 : ℝ), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_nodes, mul_div_cancel₀ _ hk.ne', ← Finset.mul_sum _ (fun s => nrm (z s) ^ 2)] at h₄
  exact ((pow_le_pow_left₀ (nrm_nonneg _) h₁ 2).trans h₃).trans h₄

def CenteredProfileFunctional (z : OnePoint (ZMod p) → M.F) (c : BoundedBorelProfile (p := p)) (σ : State (gradings B)) (ψ : BoundedBorelProfile (p := p)) : ℝ :=
  NodeProfileFunctional z σ ψ - (p + 1) * ipL (B.prof ψ) (B.prof c)
variable {c : BoundedBorelProfile (p := p)}
theorem profileFunctional_smul (σ : State (gradings B)) (t : ℝ≥0) (ψ) : CenteredProfileFunctional z c σ (ψ.smul t) = t * CenteredProfileFunctional z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  simp only [CenteredProfileFunctional, NodeProfileFunctional, ipL, V_congr h, V_smul, degen_smul, coneInner_smul_right, h.1]
  rw [← Finset.mul_sum, f, smul_F, coneInner_smul_left]
  ring
def lip (B : BandSystem X) (z : OnePoint (ZMod p) → M.F) (c : BoundedBorelProfile (p := p)) : ℝ :=
  2 * ∑ s, nrm (z s) + (p + 1) * nrm ((B.prof c).f 0)
theorem lip_nonneg : 0 ≤ lip B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => nrm_nonneg _))
    (mul_nonneg (by positivity) (nrm_nonneg _))
theorem profileFunctional_le_add_lip_mul_dist (σ : State (gradings B)) (ψ ψ') :
    CenteredProfileFunctional z c σ ψ ≤ CenteredProfileFunctional z c σ ψ' + lip B z c * dist ((B.prof ψ).f 0) ((B.prof ψ').f 0) := by
  set ρ := dist ((B.prof ψ).f 0) ((B.prof ψ').f 0) with hρ
  have h₁ : ∀ s, ip (σ.d.fil (z s)) (σ.d.fil (B.prof ψ).V) ≤
      ip (σ.d.fil (z s)) (σ.d.fil (B.prof ψ').V) + nrm (z s) * (2 * ρ) := fun s => by
    have h := product_sub_product_le (σ.d.fil (z s)) (σ.d.fil (B.prof ψ).V) (σ.d.fil (B.prof ψ').V)
    have h' := (degen_lip σ.d).dist_le_mul (B.prof ψ).V (B.prof ψ').V
    rw [NNReal.coe_one, one_mul] at h'
    rw [degen_nrm] at h
    linarith [mul_le_mul_of_nonneg_left (h'.trans (dist_V_le (B.compat ψ ψ'))) (nrm_nonneg (z s))]
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₁ s
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h₂
  have h₃ := product_sub_product_le ((B.prof c).f 0) ((B.prof ψ').f 0) ((B.prof ψ).f 0)
  rw [dist_comm, ← hρ, coneInner_comm, coneInner_comm ((B.prof c).f 0)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℝ) ≤ p + 1 by positivity)
  simp only [CenteredProfileFunctional, NodeProfileFunctional, lip, ipL]
  linarith

def Bound (B : BandSystem X) (z : OnePoint (ZMod p) → M.F) (c ψ : BoundedBorelProfile (p := p)) (C : ℝ) : Prop :=
  ∀ σ : State (gradings B), CenteredProfileFunctional z c σ ψ ≤ C
theorem Bound.le_add {ψ₀ ψ₁ ψ C} (h : Bound B z c ψ₀ C) (hs : IsSum (B.prof ψ₀) (B.prof ψ₁) (B.prof ψ))
    (σ : State (gradings B)) : CenteredProfileFunctional z c σ ψ ≤ C + CenteredProfileFunctional z c σ ψ₁ := by
  obtain ⟨τ, hle, heq, hadd⟩ := σ.exists_gr (gradings_keep_V B ψ₁)
  have h₁ : NodeProfileFunctional z σ ψ ≤ NodeProfileFunctional z τ ψ := Finset.sum_le_sum fun s _ => hle (z s) (B.prof ψ).V
  have h₂ : NodeProfileFunctional z τ ψ₁ = NodeProfileFunctional z σ ψ₁ := Finset.sum_congr rfl fun s _ => heq (z s)
  have h₃ : NodeProfileFunctional z τ ψ = NodeProfileFunctional z τ ψ₀ + NodeProfileFunctional z τ ψ₁ := by
    have hk := gradings_keep_V B ψ₀ _ (V_mem B ψ₁)
    dsimp only at hk
    rw [NodeProfileFunctional, NodeProfileFunctional, NodeProfileFunctional, ← Finset.sum_add_distrib, V_sum hs, (τ.fil_box (V_mem B ψ₁) hk).1]
    exact Finset.sum_congr rfl fun s _ => hadd (z s) (B.prof ψ₀).V
  have h₄ := h τ
  rw [CenteredProfileFunctional] at h₄
  rw [CenteredProfileFunctional, CenteredProfileFunctional, hs.ipL (B.compat ψ₀ c) (B.compat ψ₁ c)]
  linarith
theorem Bound.add {ψ₀ ψ₁ ψ C₀ C₁} (h₀ : Bound B z c ψ₀ C₀) (h₁ : Bound B z c ψ₁ C₁)
    (hs : IsSum (B.prof ψ₀) (B.prof ψ₁) (B.prof ψ)) : Bound B z c ψ (C₀ + C₁) :=
  fun σ => (h₀.le_add hs σ).trans (by linarith [h₁ σ])
theorem Bound.of_dist {ψ ψ' C ρ} (h : Bound B z c ψ' C) (hρ : dist ((B.prof ψ).f 0) ((B.prof ψ').f 0) ≤ ρ) :
    Bound B z c ψ (C + lip B z c * ρ) :=
  fun σ => (profileFunctional_le_add_lip_mul_dist σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ lip_nonneg))

end AbcFoundations.JetTheory.Squeeze
