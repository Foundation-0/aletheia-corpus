module

public import AbcConjecture.Foundations.JetTheory.Bands.Star
import AbcConjecture.Foundations.JetTheory.Bands.OrthogonalMeasure.ProductCalculus
import AbcConjecture.Foundations.Preliminaries.Real.GeometricOrbitInterval

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

def BoundedBorelProfile {p : ℕ} : Type := {γ : ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace BoundedBorelProfile
variable {p : ℕ}
theorem measurable_bddAbove_const (c : ℝ≥0) : Measurable (fun _ : ℝ => c) ∧ BddAbove ((fun _ : ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
def const (c : ℝ≥0) : BoundedBorelProfile (p := p) := ⟨fun _ => c, measurable_bddAbove_const c⟩
theorem measurable_bddAbove_profile_add (γ γ' : BoundedBorelProfile (p := p)) : Measurable (fun μ => γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  obtain ⟨C', hC'⟩ := γ'.2.2
  refine ⟨γ.2.1.add γ'.2.1, C + C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
def add (γ γ' : BoundedBorelProfile (p := p)) : BoundedBorelProfile (p := p) := ⟨_, measurable_bddAbove_profile_add γ γ'⟩
theorem smul_measurable_bddAbove (c : ℝ≥0) (γ : BoundedBorelProfile (p := p)) : Measurable (fun μ => c * γ.1 μ) ∧
    BddAbove ((fun μ => c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.const_mul c, c * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) c
def smul (c : ℝ≥0) (γ : BoundedBorelProfile (p := p)) : BoundedBorelProfile (p := p) := ⟨_, smul_measurable_bddAbove c γ⟩
theorem measurable_bddAbove_profile_tsub (γ γ' : BoundedBorelProfile (p := p)) : Measurable (fun μ => γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.sub γ'.2.1, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact tsub_le_self.trans (hC ⟨μ, hμ, rfl⟩)
def tsub (γ γ' : BoundedBorelProfile (p := p)) : BoundedBorelProfile (p := p) := ⟨_, measurable_bddAbove_profile_tsub γ γ'⟩
def ceilAt (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem measurable_bddAbove_profile_ceil [Fact p.Prime] (γ : BoundedBorelProfile (p := p)) : Measurable (fun μ => (ceilAt p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (ceilAt p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine ⟨Measurable.real_toNNReal ?_, p * C, ?_⟩
  · refine Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
    exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp
      (((hγ.div measurable_id).log.div_const _).ceil)
  · rintro _ ⟨μ, hμ, rfl⟩
    have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
    rw [Real.toNNReal_le_iff_le_coe, ceilAt]
    split_ifs with h
    · exact NNReal.coe_nonneg _
    · have h₁ := ZpowWindow.mem hp (lt_of_le_of_ne (γ.1 μ).2 (Ne.symm h)) (one_pos.trans_le hμ.1)
      exact h₁.2.le.trans (mul_le_mul_of_nonneg_left hle (by linarith))
def ceil [Fact p.Prime] (γ : BoundedBorelProfile (p := p)) : BoundedBorelProfile (p := p) := ⟨_, measurable_bddAbove_profile_ceil γ⟩
def omP [Fact p.Prime] (γ : BoundedBorelProfile (p := p)) : BoundedBorelProfile (p := p) := γ.ceil.tsub (γ.smul ((p + 1) / 2))
def omM [Fact p.Prime] (γ : BoundedBorelProfile (p := p)) : BoundedBorelProfile (p := p) := (γ.smul ((p + 1) / 2)).tsub γ.ceil
def profileDefectIntegral (γ : BoundedBorelProfile (p := p)) (m : Measure ℝ) : ℝ := ∫ μ, 2 * ((p + 1) * γ.1 μ / 2 - ceilAt p (γ.1 μ) μ) ^ 2 ∂m
end BoundedBorelProfile
def NoAtom (p : ℕ) (m : Measure ℝ) (l : ℝ≥0) : Prop := 0 < l ∧ m {μ | BoundedBorelProfile.ceilAt p l μ = l} = 0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
structure BandSystem (X : Member a) where
  m : Measure ℝ
  fin : IsFiniteMeasure m
  supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0
  prof : BoundedBorelProfile (p := p) → Member a
  add : ∀ γ γ' γ'' : BoundedBorelProfile, (∀ μ, γ''.1 μ = γ.1 μ + γ'.1 μ) → (prof γ).IsSum (prof γ') (prof γ'')
  smul : ∀ (c : ℝ≥0) (γ γ' : BoundedBorelProfile), (∀ μ, γ'.1 μ = c * γ.1 μ) → (prof γ').Eqv (c • prof γ)
  ip_eq : ∀ γ γ', (prof γ).ipL (prof γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m
  one : (prof (.const 1)).Eqv X
  unstable : ∀ (I : Set ℝ) (γ : BoundedBorelProfile), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (prof γ).Unstable
namespace BandSystem
open Member OrthogonalMeasure
variable {X : Member a} (B : BandSystem X)
theorem compat (γ γ') : Compat (B.prof γ) (B.prof γ') := (B.add γ γ' (γ.add γ') fun _ => rfl).1
theorem profile_const_eqv_smul (l : ℝ≥0) : (B.prof (.const l)).Eqv (l • X) :=
  eqv_trans (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (eqv_smul B.one l)
theorem ae_mem : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := B.supp
theorem integral_congr_on {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.ae_mem.mono h)
theorem memLp (γ : BoundedBorelProfile (p := p)) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.ae_mem.mono fun μ hμ => ?_)
  rw [NNReal.norm_eq]
  exact hC ⟨μ, hμ, rfl⟩
theorem integrable_mul (γ γ' : BoundedBorelProfile (p := p)) : Integrable (fun μ => (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.memLp γ).integrable_mul (B.memLp γ')
theorem integral_comb_sq (s t : ℝ) (γ γ' : BoundedBorelProfile (p := p)) : ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * ipL (B.prof γ) (B.prof γ) + t ^ 2 * ipL (B.prof γ') (B.prof γ') -
      2 * s * t * ipL (B.prof γ) (B.prof γ') := by
  have h₁ := (B.integrable_mul γ γ).const_mul (s ^ 2)
  have h₂ := (B.integrable_mul γ' γ').const_mul (t ^ 2)
  have h₃ := (B.integrable_mul γ γ').const_mul (2 * s * t)
  simp only [B.ip_eq, ← integral_const_mul]
  rw [← integral_add h₁ h₂]
  exact (B.integral_congr_on fun μ _ => by ring).trans (integral_sub (h₁.add h₂) h₃)
theorem integral_sub_sq (γ γ' : BoundedBorelProfile (p := p)) : ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m =
    ipL (B.prof γ) (B.prof γ) + ipL (B.prof γ') (B.prof γ') - 2 * ipL (B.prof γ) (B.prof γ') := by
  simpa using B.integral_comb_sq 1 1 γ γ'
theorem dist_sq (γ γ') : dist ((B.prof γ).f 0) ((B.prof γ').f 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m ∧
    dist ((B.prof γ).h 0) ((B.prof γ').h 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [dist_h (B.compat γ γ'), dist_f_sq, integral_sub_sq, and_self]
theorem eqv_of_ae {γ γ' : BoundedBorelProfile} (h : γ.1 =ᵐ[B.m] γ'.1) : Eqv (B.prof γ) (B.prof γ') := by
  refine eqv_of_memberInner_dist_nonpos (B.compat γ γ') (le_of_eq ?_)
  rw [← integral_sub_sq]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
theorem add_on {γ γ' γ'' : BoundedBorelProfile} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ''.1 μ = γ.1 μ + γ'.1 μ) :
    IsSum (B.prof γ) (B.prof γ') (B.prof γ'') :=
  isSum_congr (B.add γ γ' (γ.add γ') fun _ => rfl) (eqv_refl _) (eqv_refl _)
    (B.eqv_of_ae (B.ae_mem.mono fun μ hμ => (h μ hμ).symm))
theorem smul_on {c : ℝ≥0} {γ γ' : BoundedBorelProfile} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.prof γ') (c • B.prof γ) :=
  eqv_trans (B.eqv_of_ae (γ' := γ.smul c) (B.ae_mem.mono h)) (B.smul c γ _ fun _ => rfl)
theorem le_of_le {γ γ' : BoundedBorelProfile} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) : MemberLe (B.prof γ) (B.prof γ') :=
  ⟨B.prof (γ'.tsub γ), B.add_on fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def lev (γ γ' : BoundedBorelProfile (p := p)) (i : ℕ) : M.F := (B.prof γ).f i ⊞₂ (B.prof γ').h i
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem inner_f_h_eq_neg_memberInner {A C : Member a} (h : Compat A C) (i : ℕ) : ip (A.f i) (C.h i) = -ipL A C := by
  rw [h.inner_line_hyperplane (finForm_eStar i) (e_ne_zero i), ite_eq_right (by simp)]
theorem lev_opp (γ γ' i) : Fil.Opp (B.lev γ γ' i) (B.lev γ' γ i) := by
  have hc := B.compat γ γ'
  have opp : ∀ A : Member a, Fil.Opp (A.f i) (A.h i) := fun A => A.opp' (finForm_eStar i) (by simp)
  rw [Fil.Opp, lev, lev, box_comm ((B.prof γ').f i)]
  refine (opp_box (opp _).symm (opp _) ?_ ?_).1
  · rw [Par, inner_f_h_eq_neg_memberInner hc, hc.inner_line_line (e_ne_zero i), neg_add_cancel]
  · rw [Par, hc.inner_hyperplane_hyperplane (finForm_eStar i), coneInner_comm, inner_f_h_eq_neg_memberInner hc.symm, memberInner_comm, add_neg_cancel]
theorem nrm_lev_sq (γ γ' i) : nrm (B.lev γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [lev, nrm_box_sq, nrm_F _ (e_ne_zero i), nrm_H _ (finForm_eStar i), inner_f_h_eq_neg_memberInner (B.compat γ γ'), integral_sub_sq,
    memberInner_self, memberInner_self]
  ring
variable [IsAlgClosed K] (hM : M.mass = 1)
private def along {b : Act (FinitaryGL p) N} (Φ : Member a → Member b) (eqv : ∀ {A C}, Eqv A C → Eqv (Φ A) (Φ C))
    (sum : ∀ {A C D}, IsSum A C D → IsSum (Φ A) (Φ C) (Φ D)) (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (memberInner_eq_of_rep : ∀ {A C}, Compat A C → ipL (Φ A) (Φ C) = ipL A C) (unstable₂ : ∀ {A}, A.Unstable → (Φ A).Unstable) :
    BandSystem (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  prof γ := Φ (B.prof γ)
  add γ γ' γ'' h := sum (B.add γ γ' γ'' h)
  smul c γ γ' h := smul c _ ▸ eqv (B.smul c γ γ' h)
  ip_eq γ γ' := (memberInner_eq_of_rep (B.compat γ γ')).trans (B.ip_eq γ γ')
  one := eqv B.one
  unstable I γ h := unstable₂ (B.unstable I γ h)
include hM in
theorem exists_map (i : EquivariantHom a b) :
    ∃ B' : BandSystem (X.mapH i), B'.m = B.m ∧ ∀ γ, B'.prof γ = (B.prof γ).mapH i :=
  ⟨B.along (·.mapH i) (fun h => ⟨congrArg i.fil h.1, congrArg i.fil h.2⟩)
    (fun h => ⟨(compat_mapEquivariant_iff i).2 h.1, (congrArg i.fil h.2.1).trans (mapFiltration_box₂ _ _ _ _),
      (congrArg i.fil h.2.2).trans (mapFiltration_box₂ _ _ _ _)⟩)
    (mapEquivariant_smul i) (fun _ => inner_mapFiltration₂ _ (i.lg Unit) _ _) (unstable_mapEquivariant_iff hM i).2, rfl, fun _ => rfl⟩
include hM in
theorem exists_dual : ∃ B' : BandSystem X.dual, B'.m = B.m ∧ ∀ γ, B'.prof γ = (B.prof γ).dual :=
  ⟨B.along Member.dual (fun h => ⟨by simpa using h.2, by simpa using h.1⟩)
    (fun h => ⟨h.1.dual, by simpa using h.2.2, by simpa using h.2.1⟩) smul_dual
    (fun h => by rw [ipL, dual_f, dual_f, h.inner_hyperplane_hyperplane (finForm_eStar 0)]) (Unstable.dual hM), rfl, fun _ => rfl⟩
include hM in
theorem exists_res (ι) : ∃ B' : BandSystem (X.res ι), B'.m = B.m ∧ ∀ γ, B'.prof γ = (B.prof γ).res ι :=
  ⟨B.along (·.res ι) (fun h => ⟨by simpa using h.F (e_ne_zero _), by simpa using h.H (finForm_eStar _)⟩)
    (fun h => ⟨h.1.res ι, by simpa using h.F (e_ne_zero _), by simpa using h.H (finForm_eStar _)⟩)
    (fun c A => smul_res c A ι) (fun h => by rw [ipL, res_f, res_f, h.inner_line_line (e_ne_zero _)])
    (fun h => h.res hM ι), rfl, fun _ => rfl⟩
def map (i : EquivariantHom a b) : BandSystem (X.mapH i) := (B.exists_map hM i).choose
def dual : BandSystem X.dual := (B.exists_dual hM).choose
def res (ι : ℕ ↪ ℕ) : BandSystem (X.res ι) := (B.exists_res hM ι).choose
@[simp] theorem map_m (i : EquivariantHom a b) : (B.map hM i).m = B.m := (B.exists_map hM i).choose_spec.1
@[simp] theorem map_profile_eq_mapH (i : EquivariantHom a b) (γ) : (B.map hM i).prof γ = (B.prof γ).mapH i :=
  (B.exists_map hM i).choose_spec.2 γ
@[simp] theorem dual_m : (B.dual hM).m = B.m := (B.exists_dual hM).choose_spec.1
@[simp] theorem dual_profile_eq_dual (γ) : (B.dual hM).prof γ = (B.prof γ).dual := (B.exists_dual hM).choose_spec.2 γ
@[simp] theorem res_m (ι) : (B.res hM ι).m = B.m := (B.exists_res hM ι).choose_spec.1
@[simp] theorem res_profile_eq_res (ι γ) : (B.res hM ι).prof γ = (B.prof γ).res ι := (B.exists_res hM ι).choose_spec.2 γ
end BandSystem

end AbcFoundations.JetTheory
