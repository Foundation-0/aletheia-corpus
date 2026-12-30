module

public import AbcConjecture.Foundations.JetTheory.Bands.Squeeze.ProfileBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Squeeze
open HCone Hadamard Member

section Ceil
variable {p : ℕ} [Fact p.Prime]
theorem ceilAt_mem {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) : t ≤ BoundedBorelProfile.ceilAt p t μ ∧ BoundedBorelProfile.ceilAt p t μ < p * t := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hx : 0 < t / μ := div_pos ht hμ
  have e : (p : ℝ) ^ Real.logb p (t / μ) = t / μ := Real.rpow_logb (by linarith) hp.ne' hx
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hp (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_add_one (by linarith), e, Real.rpow_intCast, div_mul_eq_mul_div, lt_div_iff₀ hμ] at h₂
  rw [e, Real.rpow_intCast, div_le_iff₀ hμ] at h₁
  rw [BoundedBorelProfile.ceilAt, ite_eq_right ht.ne']
  constructor <;> linarith
theorem ceil_apply (γ : BoundedBorelProfile (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.ceil.1 μ : ℝ) = BoundedBorelProfile.ceilAt p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  have : 0 ≤ μ := zero_le_one.trans hμ.1
  rw [BoundedBorelProfile.ceilAt]
  split_ifs <;> positivity
theorem rung_profile_ceil (γ : BoundedBorelProfile (p := p)) : HasPowerMultipleValues γ.ceil := fun μ hμ => by
  have h := ceil_apply γ hμ
  rw [BoundedBorelProfile.ceilAt] at h
  split_ifs at h
  exacts [.inl (NNReal.coe_eq_zero.1 h), .inr ⟨_, h⟩]
theorem ceil_box (γ : BoundedBorelProfile (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.ceil.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.ceil.1 μ := by
  rw [smul_apply]
  rcases eq_or_ne (γ.1 μ) 0 with h | h
  · have h₀ : γ.ceil.1 μ = 0 := NNReal.coe_eq_zero.1 (by rw [ceil_apply γ hμ, h, BoundedBorelProfile.ceilAt]; simp)
    simp [h, h₀]
  · have h₁ := ceilAt_mem (p := p) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)) (one_pos.trans_le hμ.1)
    rw [← ceil_apply γ hμ] at h₁
    exact ⟨by exact_mod_cast h₁.2.le, mul_le_mul_right (NNReal.coe_le_coe.1 h₁.1) _⟩
end Ceil

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {X : Member a} {B : BandSystem X}
theorem ceil_box_strict {l : ℝ≥0} (hl : NoAtom p B.m l) : ∀ᵐ μ ∂B.m,
    (BoundedBorelProfile.const (p := p) l).ceil.1 μ < ((BoundedBorelProfile.const (p := p) l).smul p).1 μ ∧
      ((BoundedBorelProfile.const (p := p) l).smul p).1 μ < p * (BoundedBorelProfile.const (p := p) l).ceil.1 μ := by
  have hp : (0 : ℝ≥0) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  filter_upwards [ae_Ico B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ hne
  have h₁ := ceilAt_mem (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have h₂ := ceil_apply (BoundedBorelProfile.const (p := p) l) hμ
  change _ = BoundedBorelProfile.ceilAt p l μ at h₂
  have h₃ : (l : ℝ) < (BoundedBorelProfile.const (p := p) l).ceil.1 μ := h₂ ▸ lt_of_le_of_ne h₁.1 (Ne.symm hne)
  rw [← h₂] at h₁
  change _ < p * l ∧ p * l < _
  exact ⟨by exact_mod_cast h₁.2, mul_lt_mul_of_pos_left (NNReal.coe_lt_coe.1 h₃) hp⟩

def orbit (a : Act (FinitaryGL p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.fil (toNode s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem inner_orbit_F_and_H (W : Member a) (s) : ip (orbit a z₀ s) (W.F (vecAt s)) = ip z₀ (W.f 0) ∧
    ip (orbit a z₀ s) (W.F (partner s)) = ip z₀ (W.f 1) ∧ ip (orbit a z₀ s) (W.H (formAt s)) = ip z₀ (W.h 1) := by
  rw [← toNode_e₀, ← toNode_e₁, ← toNode_eStar₁, ← W.F_g _ _ (e_ne_zero 0), ← W.F_g _ _ (e_ne_zero 1),
    ← W.H_g _ _ (finForm_eStar 1)]
  exact ⟨inner_mapFiltration₂ _ _ _ _, inner_mapFiltration₂ _ _ _ _, inner_mapFiltration₂ _ _ _ _⟩
def Seed (B : BandSystem X) (z₀ : M.F) : Prop := ∀ δ, ip z₀ ((B.prof δ).f 1) = 0 ∧ ip z₀ ((B.prof δ).h 1) = 0
theorem Seed.labels (h : Seed B z₀) : Labels B (orbit a z₀) := fun δ s =>
  ⟨(inner_orbit_F_and_H _ s).2.1.trans (h δ).1, (inner_orbit_F_and_H _ s).2.2.trans (h δ).2⟩
theorem Seed.profileFunctional_orbit_init (h : Seed B z₀) (c ψ) : CenteredProfileFunctional (orbit a z₀) c (State.init (gradings_opp B)) ψ =
    (p + 1) * (ip z₀ ((B.prof ψ).f 0) - ipL (B.prof ψ) (B.prof c)) := by
  have h₁ := fun s => h.labels.inner_label_V_eq_inner_line (State.init (gradings_opp B)) ψ s
  have h₂ : ∀ s, ip ((State.init (gradings_opp B)).d.fil (orbit a z₀ s))
      ((State.init (gradings_opp B)).d.fil ((B.prof ψ).F (vecAt s))) = ip z₀ ((B.prof ψ).f 0) := fun s => by
    rw [State.init_fil, State.init_fil]
    exact (inner_orbit_F_and_H (B.prof ψ) s).1
  rw [CenteredProfileFunctional, NodeProfileFunctional, Finset.sum_congr rfl fun s _ => (h₁ s).trans (h₂ s), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_nodes, mul_sub]
theorem cap_orbit (c) : cap B (orbit a z₀) c =
    ((p + 1) ^ 2 * nrm z₀ ^ 2 - sR (orbit a z₀) ^ 2) / 2 - p * nrm ((B.prof c).f 0) ^ 2 := by
  have h : ∀ s, nrm (orbit a z₀ s) = nrm z₀ := fun s => norm_mapFiltration₂ _ (a.lg _ Unit) _
  simp only [cap, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_nodes]
  ring

variable [IsAlgClosed K] (hM : M.mass = 1) (h : Seed B z₀)
include hM h
theorem Seed.le_cap (γ : BoundedBorelProfile (p := p)) :
    p * ((p + 1) * (ip z₀ ((B.prof γ).f 0) - ipL (B.prof γ) (B.prof γ.ceil))) ≤ cap B (orbit a z₀) γ.ceil := by
  have h₁ := bound_box hM h.labels (rung_profile_ceil γ) (ceil_box γ) (State.init (gradings_opp B))
  rwa [profileFunctional_smul, h.profileFunctional_orbit_init, NNReal.coe_natCast] at h₁

variable {l : ℝ≥0} (hl : NoAtom p B.m l) {E : ℝ}
  (hE : E ≤ ip z₀ ((B.prof (.const l)).f 0) - ipL (B.prof (.const l)) (B.prof (BoundedBorelProfile.const l).ceil))
  (hcap : cap B (orbit a z₀) (BoundedBorelProfile.const l).ceil ≤ p * ((p + 1) * E))
include hl hE hcap
theorem Seed.nonpos : E ≤ 0 := by
  have hl₀ : (0 : ℝ) < l := hl.1
  have hk : (0 : ℝ) < p + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀⟩ := ((bound_near hM h.labels (rung_profile_ceil _) (ceil_box (.const l)) (ceil_box_strict hl)
    (div_pos hη hl₀)).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / l := ⟨⟨_, (div_pos hε₀ hl₀).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hl₀
  have htl : ε = t * l := by rw [ht]; field_simp
  have h₁ := hε ((BoundedBorelProfile.const l).smul (p + t)) (fun μ _ => by
    change |(((p + t) * l : ℝ≥0) : ℝ) - ((p * l : ℝ≥0) : ℝ)| ≤ ε
    push_cast
    rw [show ((p : ℝ) + t) * l - p * l = ε by rw [htl]; ring, abs_of_pos hε₀]) (State.init (gradings_opp B))
  rw [profileFunctional_smul, h.profileFunctional_orbit_init, show η / l * ε = t * η by rw [htl]; field_simp] at h₁
  push_cast at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hk.le) (show (0 : ℝ) ≤ p + t by positivity)
  have h₃ : (p + 1) * E ≤ η := le_of_mul_le_mul_left (by linarith) ht₀
  by_contra hc
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem Seed.profileFunctional_ceil_nonneg :
    0 ≤ CenteredProfileFunctional (orbit a z₀) (BoundedBorelProfile.const l).ceil (State.init (gradings_opp B)) (BoundedBorelProfile.const l).ceil := by
  have hR : (0 : ℝ) < p * l := mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) hl.1
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hε₀, hε₁⟩ := ((bound_near hM h.labels (rung_profile_ceil _) (ceil_box (.const l)) (ceil_box_strict hl)
    (div_pos hη hR)).and (Ioc_mem_nhdsGT hR)).exists
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = ε / (p * l) := ⟨⟨_, (div_pos hε₀ hR).le⟩, rfl⟩
  have ht₀ : (0 : ℝ) < t := ht ▸ div_pos hε₀ hR
  have ht₁ : t ≤ 1 := NNReal.coe_le_coe.1 (ht ▸ (div_le_one hR).2 hε₁)
  have htl : ε = t * (p * l) := by rw [ht, div_mul_cancel₀ _ hR.ne']
  set c := (BoundedBorelProfile.const (p := p) l).ceil with hc
  set ψ₀ := (BoundedBorelProfile.const (p := p) l).smul p with hψ₀
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul t).1 μ ≤ ψ₀.1 μ := fun μ hμ =>
    (mul_le_of_le_one_left zero_le ht₁).trans (ceil_box _ μ hμ).1
  have h₁ := (hε (ψ₀.tsub (c.smul t)) fun μ hμ => by
    have h₂ : (c.1 μ : ℝ) ≤ p * l := by exact_mod_cast (ceil_box _ μ hμ).1
    rw [tsub_apply, NNReal.coe_sub (hle μ hμ), sub_sub_cancel_left, abs_neg, smul_apply, NNReal.coe_mul,
      abs_of_nonneg (by positivity), htl]
    exact mul_le_mul_of_nonneg_left h₂ ht₀.le).le_add
    (isSum_of_Ico B (ψ := ψ₀) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm) (State.init (gradings_opp B))
  rw [hψ₀, profileFunctional_smul, profileFunctional_smul, h.profileFunctional_orbit_init _ (.const l), NNReal.coe_natCast,
    show η / (p * l) * ε = t * η by rw [htl, mul_left_comm, div_mul_cancel₀ _ hR.ne']] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ p + 1 by positivity))
    (Nat.cast_nonneg (α := ℝ) p)
  exact nonneg_of_mul_nonneg_right (by linarith) ht₀

theorem Seed.eq_case :
    nrm ((B.prof (BoundedBorelProfile.const l).ceil).f 0) ^ 2 ≤ ip z₀ ((B.prof (BoundedBorelProfile.const l).ceil).f 0) ∧ E = 0 := by
  have hp : (1 : ℝ≥0) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have hk : (0 : ℝ) < p + 1 := by positivity
  have h₁ := h.profileFunctional_ceil_nonneg hM hl hE hcap
  have h₂ := bound_box hM h.labels (rung_profile_ceil (.const l)) (ψ := (BoundedBorelProfile.const l).ceil)
    (fun μ _ => ⟨le_rfl, le_mul_of_one_le_left zero_le hp⟩) (State.init (gradings_opp B))
  have h₃ : 0 ≤ E := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right (h₁.trans (h₂.trans hcap))
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) hk
  rw [h.profileFunctional_orbit_init, ipL, coneInner_self] at h₁
  exact ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ hk), le_antisymm (h.nonpos hM hl hE hcap) h₃⟩

end AbcFoundations.JetTheory.Squeeze
