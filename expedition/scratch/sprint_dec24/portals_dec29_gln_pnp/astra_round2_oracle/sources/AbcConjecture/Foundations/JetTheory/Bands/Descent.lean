module

public import AbcConjecture.Foundations.JetTheory.Bands.Profile
public import AbcConjecture.Foundations.JetTheory.Bands.Kinks
import AbcConjecture.Foundations.JetTheory.Bands.LegFrames.SignedProfiles
import AbcConjecture.Foundations.JetTheory.Bands.LegFrames.Frame

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard MemberOrder LegFrames

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
namespace BandSystem
open Member
variable [IsAlgClosed K] (hM : M.mass = 1) {X : Member a} (B : BandSystem X)
include hM
private theorem star_eq_leg (l : ℝ≥0) (s) : X.star l (rat p s) =
    (2 : ℝ≥0) • (B.prof ((BoundedBorelProfile.const l).omP.add (BoundedBorelProfile.const l).omM)).leg s := by
  rw [star_smul hM, ← (B.profile_const_eqv_smul l).star hM, B.star_profile_eq_leg hM, B.leg_smul]
theorem cone₂ {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {a : Act (FinitaryGL p) M}
    {b : Act (FinitaryGL p) N} (hN : N.mass = 1) {X : Member a} {X' : Member b} (B : BandSystem X) (B' : BandSystem X')
    (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.leg s, X'.leg s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (rat p s), X'.star l (rat p s)) ∈ 𝒦) (γ s) :
    ((B.prof γ).leg s, (B'.prof γ).leg s) ∈ 𝒦 := by
  have := B.fin
  have := B'.fin
  replace hs : ∀ (c : ℝ≥0) {x : M.F} {y : N.F}, (x, y) ∈ 𝒦 → (c • x, c • y) ∈ 𝒦 := fun c _ _ h => hs c _ h
  replace hb : ∀ {x x' : M.F} {y y' : N.F}, (x, y) ∈ 𝒦 → (x', y') ∈ 𝒦 → (x ⊞₂ x', y ⊞₂ y') ∈ 𝒦 :=
    fun h h' => by simpa only using hb _ h _ h'
  have half : ∀ {x : M.F} {y : N.F}, ((2 : ℝ≥0) • x, (2 : ℝ≥0) • y) ∈ 𝒦 → (x, y) ∈ 𝒦 := fun h => by
    simpa [← mul_smul] using hs 2⁻¹ h
  have mem : ∀ {x x' : M.F} {y y' : N.F}, x = x' → y = y' → (x', y') ∈ 𝒦 → (x, y) ∈ 𝒦 := fun e e' h => e ▸ e' ▸ h
  have supp : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
    (Measure.add_apply ..).trans (add_eq_zero.2 ⟨B.supp, B'.supp⟩)
  have all := profile_induction₂ (B.m + B'.m) supp
    (fun γ γ' => ∀ s t, s ≠ t → (B.signedLeg γ γ' s t, B'.signedLeg γ γ' s t) ∈ 𝒦)
    (fun γ γ' δ δ' e h s t hst => mem (B.signedLeg_congr hst e).symm (B'.signedLeg_congr hst e).symm (h s t hst))
    (fun γ γ' δ δ' h h' s t hst =>
      mem (B.signedLeg_add hst ..) (B'.signedLeg_add hst ..) (hb (h s t hst) (h' s t hst)))
    (fun c γ γ' h s t hst => mem (B.signedLeg_smul ..) (B'.signedLeg_smul ..) (hs c (h s t hst)))
    (fun γ γ' h s t hst => mem (B.signedLeg_comm ..) (B'.signedLeg_comm ..) (h t s hst.symm))
    (fun γ γ' h s _ _ => mem (B.signedLeg_zero ..) (B'.signedLeg_zero ..) (half ?_)) (fun γ γ' h s t hst => ?_)
    (fun s t _ => mem ((B.signedLeg_zero ..).trans (B.one.leg s)) ((B'.signedLeg_zero ..).trans (B'.one.leg s)) (hl s))
    (fun l _ s t _ => mem (B.signedLeg_zero ..) (B'.signedLeg_zero ..)
      (half (mem (B.star_eq_leg hM l s).symm (B'.star_eq_leg hN l s).symm (hf l s)))) γ (.const 0)
  · obtain ⟨t, -, hst, -⟩ := exists_two_other s
    exact mem (B.signedLeg_zero ..).symm (B'.signedLeg_zero ..).symm (all s t hst)
  · obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other s
    exact mem (B.signedLeg_box_signedLeg h₁ h₂ h₃ ..).symm (B'.signedLeg_box_signedLeg h₁ h₂ h₃ ..).symm
      (hb (h s t h₁) (h s u h₂))
  · refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨δ, δ', hδ, near⟩ := h (ε ^ 2) (by positivity)
    exact ⟨_, hδ s t hst, max_lt_iff.2 ⟨B.dist_signedLeg_lt hst supp (Measure.le_add_right le_rfl) hε near,
      B'.dist_signedLeg_lt hst supp (Measure.le_add_left le_rfl) hε near⟩⟩
theorem cone (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.leg s ∈ 𝒦) (hf : ∀ l s, X.star l (rat p s) ∈ 𝒦) (γ s) :
    (B.prof γ).leg s ∈ 𝒦 :=
  B.cone₂ hM hM B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x => hs c x.1)
    (fun x hx y hy => hb x.1 hx y.1 hy) hl hf γ s
private theorem inner_profile_leg_nonneg {u : M.F} (h : ∀ s, 0 ≤ ip (X.leg s) u) (γ s) : 0 ≤ ip ((B.prof γ).leg s) u := by
  refine B.cone hM {z | 0 ≤ ip z u} (closedConvex_setOf_inner_nonneg u).1 (smul_mem_inner_nonneg u) (box_mem_inner_nonneg u) h (fun l s => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (hInf_pos p _ _ _ u)
  exact smul_mem_inner_nonneg u l _ (h _)
theorem keeps_far (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, FinForm p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 → Fil.KeepsSub (X.F d) (X.H φ) S) (γ d φ)
    (hφ : FinForm p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    ip (Fil.ind S) ((B.prof γ).F d) = 0 ∧ ip (Fil.ind S) ((B.prof γ).H φ) = 0 := by
  obtain ⟨g, hg, hg'⟩ := exists_move_pair hφ hd
  obtain ⟨N, hN⟩ := exists_far g (hg' ▸ hn)
  have move : ∀ g z, ip z (a.fil g⁻¹ (Fil.ind S)) = ip (Fil.ind S) (a.fil g z) := fun g z => by
    rw [← inner_fil_fil_finitaryGL (a := a) g, ← Act.fil_mul, mul_inv_cancel, Act.fil_one, coneInner_comm]
  have legs : ∀ l > N, ∀ s, 0 ≤ ip (a.fil (finitarySwap p 1 l) ((B.prof γ).leg s)) (a.fil g⁻¹ (Fil.ind S)) := by
    intro l hl s
    rw [move, ← Act.fil_mul, ← move]
    refine B.inner_profile_leg_nonneg hM (fun s => ?_) γ s
    rw [move, inner_act_leg_eq_zero X _ fun s t hst => h _ _ ((finForm_formAt t).coact _) (hN l hl t) ?_]
    rw [coact, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact formAt_vecAt.not.2 hst.symm
  obtain ⟨h₁, h₂⟩ := mem_of_legs (B.prof γ) (closedConvex_setOf_inner_nonneg _).1 (smul_mem_inner_nonneg _) (box_mem_inner_nonneg _) N legs
  rw [Set.mem_ofPred_eq, move, (B.prof γ).F_g _ _ (e_ne_zero 0), hg, (B.prof γ).F_smul _ _ (inv_ne_zero hd)] at h₁
  rw [Set.mem_ofPred_eq, move, (B.prof γ).H_g _ _ (finForm_eStar 0), show _ ∘ₗ _ = φ from hg'] at h₂
  have := ((B.prof γ).opp' hφ hd).ip_add_ip_nonpos (Fil.ind S)
  constructor <;> linarith
theorem keeps (S : M.Sub Unit) (h : ∀ d φ, FinForm p φ → φ d ≠ 0 → Fil.KeepsSub (X.F d) (X.H φ) S) (γ d φ)
    (hφ : FinForm p φ) (hd : φ d ≠ 0) :
    ip (Fil.ind S) ((B.prof γ).F d) = 0 ∧ ip (Fil.ind S) ((B.prof γ).H φ) = 0 :=
  B.keeps_far hM 0 S (fun d φ h₁ _ h₂ => h d φ h₁ h₂) γ d φ hφ (by simp) hd
end BandSystem
theorem BandSystem.descend [IsAlgClosed K] (hM : M.mass = 1) (i : EquivariantHom a b) (X : Member a)
    (B : BandSystem (X.mapH i)) : Nonempty (BandSystem X) := by
  have legs := B.cone ((degen_mass i.degen.toDegen).trans hM) _ (isClosed_range i) (smul_mem_range i)
    (box_mem_range i) (fun s => ⟨_, (Member.leg_mapEquivariant i X s).symm⟩) fun l s => ⟨_, (Member.star_mapEquivariant hM i X l _).symm⟩
  choose Z hZ using fun γ => exists_mapEquivariant_eqv i (legs γ)
  have hf : ∀ γ, i.fil ((Z γ).f 0) = (B.prof γ).f 0 := fun γ => (hZ γ).1
  have hh : ∀ γ, i.fil ((Z γ).h 0) = (B.prof γ).h 0 := fun γ => (hZ γ).2
  have back : ∀ γ, (B.prof γ).Eqv ((Z γ).mapH i) := fun γ => ⟨(hf γ).symm, (hh γ).symm⟩
  have box : ∀ x y, i.fil (x ⊞₂ y) = i.fil x ⊞₂ i.fil y := mapFiltration_box₂ _ _
  have smul : ∀ (c : ℝ≥0) x, i.fil (c • x) = c • i.fil x := mapFiltration_smul₃ _ _
  have inj := fil_injective i
  refine ⟨⟨B.m, B.fin, B.supp, Z, fun γ γ' γ'' e => ?_, fun c γ γ' e => ?_, fun γ γ' => ?_,
    ⟨inj ((hf _).trans B.one.1), inj ((hh _).trans B.one.2)⟩, fun I γ e => ?_⟩⟩
  · obtain ⟨h₀, h₁, h₂⟩ := B.add γ γ' γ'' e
    exact ⟨(Member.compat_mapEquivariant_iff i).1 (h₀.congr (back γ) (back γ')), inj (by rw [box, hf, hf, hf, h₁]),
      inj (by rw [box, hh, hh, hh, h₂])⟩
  · obtain ⟨h₁, h₂⟩ := B.smul c γ γ' e
    exact ⟨inj ((hf _).trans (h₁.trans (by rw [Member.f, Member.smul_F, Member.f, Member.smul_F, smul, hf]))),
      inj ((hh _).trans (h₂.trans (by rw [Member.h, Member.smul_H, Member.h, Member.smul_H, smul, hh])))⟩
  · rw [← B.ip_eq, Member.ipL, Member.ipL, ← hf, ← hf]
    exact (inner_mapFiltration₂ _ _ _ _).symm
  · exact (Member.unstable_mapEquivariant_iff hM i).1
      ((B.unstable I γ e).congr ((degen_mass i.degen.toDegen).trans hM) (back γ))

end AbcFoundations.JetTheory
