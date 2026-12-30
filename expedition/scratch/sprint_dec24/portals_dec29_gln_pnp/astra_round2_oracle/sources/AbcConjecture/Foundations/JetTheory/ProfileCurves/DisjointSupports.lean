module

public import AbcConjecture.Foundations.JetTheory.ProfileCurves.Plane

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.ProfileCurves
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} (B : Bands p M)

section Profiles
variable {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') {d : Vec p} (hd : d ≠ 0)
omit [Fact p.Prime] in
theorem ae_mem {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) := h
include hγ
omit [Fact p.Prime] in
theorem integrable_profile₄ {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ((ae_mem h).mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
include hγ' in
theorem integrable_mul {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := integrable_profile₄ (hγ.mul hγ') h
include hd
include hγ' in
theorem F_congr (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  B.F_congr hγ hγ' ((ae_mem B.m_supp).mono h) hd
theorem F_eq_zero (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [F_congr B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], B.F_smul hγ 0 hd, HCone.zero_smul]
include hγ' in
theorem dist_F_le {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have i₁ := integrable_mul hγ hγ B.m_supp
  have i₂ := integrable_mul hγ' hγ' B.m_supp
  have i₃ := (integrable_mul hγ hγ' B.m_supp).const_mul 2
  have i₄ : Integrable (fun μ => (γ μ * γ μ + γ' μ * γ' μ : ℝ)) B.m := i₁.add i₂
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, B.inner_lineBand_lineBand hγ hγ hd, B.inner_lineBand_lineBand hγ' hγ' hd, B.inner_lineBand_lineBand hγ hγ' hd,
    ← integral_const_mul, ← integral_add i₁ i₂, ← integral_sub i₄ i₃, mul_pow,
    Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (i₄.sub i₃) (integrable_const _) ((ae_mem B.m_supp).mono fun μ hμ => ?_)
  have := sq_le_sq' (abs_le.1 (h μ hμ)).1 (abs_le.1 (h μ hμ)).2
  beta_reduce
  linarith
end Profiles

section Frame
variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ')
theorem flat_two (h : s ≠ t) : ∃ 𝒦 : Set M.F, FlatCone 𝒦 ∧ ∀ γ, IsBoundedBorelProfile p γ → lin B γ s ∈ 𝒦 ∧ lin B γ t ∈ 𝒦 := by
  obtain ⟨φ, fin, dual⟩ := exists_dual_forms _ (indep_vecAt h)
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_frame _ φ fin dual
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩
def other (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty
theorem other_ne (t : OnePoint (ZMod p)) : other t ≠ t := by induction t <;> simp [other]
include hγ
theorem V_smul (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [V, V, B.F_smul hγ c (e_ne_zero 0), B.F_smul hγ c (e_ne_zero 1), smul_box]
include hγ'
theorem V_box_lin {β β'} (hβ : IsBoundedBorelProfile p β) (hβ' : IsBoundedBorelProfile p β') (h : s ≠ t) :
    lin B γ s ⊞₂ lin B γ' t ⊞₂ (lin B β s ⊞₂ lin B β' t) = lin B (γ + β) s ⊞₂ lin B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := flat_two B h
  rw [flat.box_box_comm (mem _ hγ).1 (mem _ hγ').2 (mem _ hβ).1 (mem _ hβ').2,
    ← B.F_add hγ hβ (vecAt_ne_zero s), ← B.F_add hγ' hβ' (vecAt_ne_zero t)]
theorem V_add : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  have h := other_ne (p := p) OnePoint.infty
  rw [(V_pair B (hγ.add hγ') h).1, (V_pair B hγ h).1, (V_pair B hγ' h).1, V_box_lin B hγ hγ hγ' hγ' h]
theorem inner_lin_V_eq_integral (t) : ip (lin B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  obtain ⟨𝒦, flat, mem⟩ := flat_two B (other_ne t)
  rw [(V_pair B hγ' (other_ne t)).1, flat.add _ (mem _ hγ').1 _ (mem _ hγ').2 _ (mem _ hγ).2,
    inner_lin_lin_eq_ite_integral B hγ hγ', inner_lin_lin_eq_ite_integral B hγ hγ']
  simp [(other_ne t).symm]
theorem dist_V_le {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  have h₀ := dist_F_le B hγ hγ' (e_ne_zero 0) hε h
  have h₁ := dist_F_le B hγ hγ' (e_ne_zero 1) hε h
  exact (dist_box _ _ _ _).trans (by linarith)
end Frame

def planeProfileGradings (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, IsBoundedBorelProfile p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, IsBoundedBorelProfile p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (lin B b t, hyp B b (other t))}
theorem commuting (σ : ℝ → OnePoint (ZMod p)) : Commuting (planeProfileGradings B σ) where
  opp := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    exacts [opp_V B ha, B.opp hb (finForm_formAt _) (formAt_ne (other_ne t))]
  keeps := by
    have ne := other_ne (p := p) OnePoint.infty
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hσ, rfl⟩)
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', -, rfl⟩)
      · rw [(V_pair B ha ne).1, (V_pair B ha ne).2]
        exact ⟨Par.box (opp_V B ha') (par_V B ha' ha _).2.1 (par_V B ha' ha _).2.1,
          Par.box (opp_V B ha') (par_V B ha' ha _).2.2 (par_V B ha' ha _).2.2⟩
      · have o := B.opp hb' (finForm_formAt _) (formAt_ne (other_ne t'))
        have k := keeps_symm o (opp_V B ha) (((opp_V B ha).keeps_iff _).2 (par_V B ha hb' t').2.1)
          (((opp_V B ha).keeps_iff _).2 (par_V B ha hb' (other t')).2.2)
        exact ⟨(o.keeps_iff _).1 k.1, (o.keeps_iff _).1 k.2⟩
    · refine forall₂_and.1 ?_
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', hσ', rfl⟩)
      · exact ⟨(par_V B ha' hb t).2.1, (par_V B ha' hb _).2.2⟩
      rcases eq_or_ne t t' with rfl | h
      · simp [Par, inner_lin_lin_eq_ite_integral B hb hb', inner_lin_hyp_eq_ite_neg_integral B hb hb', inner_hyp_hyp_eq_ite_integral B hb hb', coneInner_comm (hyp B b _) (lin B b' t),
          inner_lin_hyp_eq_ite_neg_integral B hb' hb, (other_ne t).symm, mul_comm]
      · have h0 : ∀ μ, b μ * b' μ = 0 := fun μ => by_contra fun e =>
          h ((hσ μ (left_ne_zero_of_mul e)).symm.trans (hσ' μ (right_ne_zero_of_mul e)))
        have h0' : ∀ μ, b' μ * b μ = 0 := fun μ => mul_comm (b μ) _ ▸ h0 μ
        simp [Par, inner_lin_hyp_eq_zero_of_mul_eq_zero B hb hb' h0, coneInner_comm (hyp B b _) (lin B b' t'), inner_lin_hyp_eq_zero_of_mul_eq_zero B hb' hb h0']
theorem keptBy_of_keptAll {B : Bands p M} {y : M.F} (h : B.KeptAll y) (σ) : KeptBy (planeProfileGradings B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  exacts [(pos_of_keptAll ha h).par_V ha, (pos_of_keptAll hb h).par_lin hb (other_ne t)]

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ finsetBoxSum Finset.univ fun t => lin B (b t) t
def density (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ := 2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)
structure Fits (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : Prop where
  base : IsBoundedBorelProfile p a
  gap : ∀ t, IsBoundedBorelProfile p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

namespace Fits
variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0} (h : Fits σ a b)
  {s t : OnePoint (ZMod p)}
include h
theorem V_mem : V B a ∈ Centre (planeProfileGradings B σ) := (commuting B σ).mem (.inl ⟨a, h.base, rfl⟩)
theorem lin_mem (t) : lin B (b t) t ∈ Centre (planeProfileGradings B σ) :=
  (commuting B σ).mem (.inr ⟨b t, t, h.gap t, h.supp t, rfl⟩)
theorem mem : field B a b ∈ Centre (planeProfileGradings B σ) :=
  (commuting B σ).flatCone.box _ (h.V_mem B) _ ((commuting B σ).flatCone.finsetBoxSum_mem fun t _ => h.lin_mem B t)
theorem field_add (h' : Fits σ a' b') : field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (commuting B σ).flatCone
  rw [field, field, field, flat.box_box_comm (h.V_mem B) (flat.finsetBoxSum_mem fun t _ => h.lin_mem B t) (h'.V_mem B)
    (flat.finsetBoxSum_mem fun t _ => h'.lin_mem B t), V_add B h.base h'.base,
    ← flat.finsetBoxSum_box₂ (fun t _ => h.lin_mem B t) fun t _ => h'.lin_mem B t]
  exact congrArg _ (finsetBoxSum_congr₃ fun t _ => B.F_add (h.gap t) (h'.gap t) (vecAt_ne_zero t))
theorem inner_field_eq_zero_of_keptAll {y : M.F} (hy : B.KeptAll y) : ip y (field B a b) = 0 := by
  have cone := (commuting B σ).isCone_orth (keptBy_of_keptAll hy σ)
  have lin0 : ∀ γ, IsBoundedBorelProfile p γ → ∀ t, ip y (lin B γ t) = 0 := fun γ hγ t => (hy.orthogonal_and_keeps_profiles hγ).1 _ (vecAt_ne_zero t)
  refine (cone.box _ ⟨h.V_mem B, ?_⟩ _ (cone.finsetBoxSum₂ fun t _ => ⟨h.lin_mem B t, lin0 _ (h.gap t) t⟩)).2
  have pos := pos_of_keptAll h.base hy
  have pair := V_pair B h.base (other_ne OnePoint.infty)
  have h₁ : 0 ≤ ip y (V B a) := pair.1 ▸ inner_box_nonneg (pos _).1 (pos _).1
  have h₂ : 0 ≤ ip y (V' B a) := pair.2 ▸ inner_box_nonneg (pos _).2 (pos _).2
  linarith [(opp_V B h.base).ip_add_ip_nonpos y]
open Classical in
theorem field_split (hst : s ≠ t) : field B a b = lin B (a + b s) s ⊞₂ lin B (a + b t) t ⊞₂
    finsetBoxSum ((Finset.univ.erase s).erase t) fun u => lin B (b u) u := by
  have flat := (commuting B σ).flatCone
  rw [field, flat.finsetBoxSum_two₂ hst (h.lin_mem B), ← flat.assoc (h.V_mem B)
    (flat.box _ (h.lin_mem B s) _ (h.lin_mem B t)) (flat.finsetBoxSum_mem fun u _ => h.lin_mem B u),
    (V_pair B h.base hst).1, V_box_lin B h.base h.base (h.gap s) (h.gap t) hst]
theorem field_two (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = lin B (a + b s) s ⊞₂ lin B (a + b t) t := by
  rw [h.field_split B hst, finsetBoxSum_eq_zero, box_zero]
  intro u hu
  simp only [Finset.mem_erase] at hu
  exact F_eq_zero B (h.gap u) (vecAt_ne_zero u) (h0 u hu.2.1 hu.1)
theorem field_one (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ lin B (b s) s := by
  rw [field, (commuting B σ).flatCone.finsetBoxSum_single₂ (u := fun t => lin B (b t) t) (Finset.mem_univ s) (h.lin_mem B s)
    fun u _ hu => F_eq_zero B (h.gap u) (vecAt_ne_zero u) (h0 u hu)]
theorem dist_field {σ'} (h' : Fits σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) : dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  rw [add_mul]
  refine (dist_box _ _ _ _).trans (add_le_add (dist_V_le B h.base h'.base hε ha) ((lipschitz_dist_finsetBoxSum_le _ _ _).trans ?_))
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun t _ => dist_F_le B (h.gap t) (h'.gap t) (vecAt_ne_zero t) hε (hb t)
theorem integrable_density {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => density (a μ) fun t => b t μ) m :=
  ((integrable_mul h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((integrable_mul (h.gap t) h.base hm).const_mul 2).add (integrable_mul (h.gap t) (h.gap t) hm))
theorem nrm_field_sq : nrm (field B a b) ^ 2 = ∫ μ, density (a μ) (fun t => b t μ) ∂B.m := by
  classical
  have flat := (commuting B σ).flatCone
  have mem := fun t (_ : t ∈ Finset.univ) => h.lin_mem B t
  have VV : ip (V B a) (V B a) = 2 * ∫ μ, (a μ * a μ : ℝ) ∂B.m := by
    have pair := (V_pair B h.base (other_ne OnePoint.infty)).1
    have add := Par.inner_box_left_of_parallel (opp_V B h.base) (par_V B h.base h.base (other OnePoint.infty)).2.1
      (par_V B h.base h.base OnePoint.infty).2.1
    rw [← pair, coneInner_comm _ (lin B a _), coneInner_comm _ (lin B a _), inner_lin_V_eq_integral B h.base h.base,
      inner_lin_V_eq_integral B h.base h.base] at add
    rw [add, two_mul]
  have LL : ∀ t, ip (finsetBoxSum Finset.univ fun u => lin B (b u) u) (lin B (b t) t) = ∫ μ, (b t μ * b t μ : ℝ) ∂B.m :=
    fun t => by simp [coneInner_comm _ (lin B (b t) t), flat.inner_finsetBoxSum (h.lin_mem B t) mem, inner_lin_lin_eq_ite_integral B (h.gap t) (h.gap _)]
  have VL : ∀ t, ip (V B a) (lin B (b t) t) = ∫ μ, (b t μ * a μ : ℝ) ∂B.m :=
    fun t => by rw [coneInner_comm, inner_lin_V_eq_integral B (h.gap t) h.base]
  have i₁ := (integrable_mul h.base h.base B.m_supp).const_mul 2
  have i₂ := fun t => (integrable_mul (h.gap t) h.base B.m_supp).const_mul 2
  have i₃ := fun t => integrable_mul (h.gap t) (h.gap t) B.m_supp
  have i₄ : ∀ t, Integrable (fun μ => (2 * (b t μ * a μ) + b t μ * b t μ : ℝ)) B.m := fun t => (i₂ t).add (i₃ t)
  rw [field, nrm_box_sq, ← coneInner_self, ← coneInner_self, VV, flat.inner_finsetBoxSum (flat.finsetBoxSum_mem mem) mem,
    flat.inner_finsetBoxSum (h.V_mem B) mem]
  simp only [LL, VL, density]
  rw [integral_add i₁ (integrable_finsetSum _ fun t _ => i₄ t), integral_finsetSum _ fun t _ => i₄ t]
  simp only [integral_add (i₂ _) (i₃ _), integral_const_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
end Fits

end AbcFoundations.JetTheory.ProfileCurves
