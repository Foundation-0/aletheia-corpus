module

public import AbcConjecture.Foundations.JetTheory.ProfileCurves.DisjointSupports
public import AbcConjecture.Foundations.JetTheory.ProfileCurves.WeightProfiles

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.ProfileCurves
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} (B : Bands p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

def chi (γ : ℝ → ℝ≥0) : M.F := field B (hom (base N) γ) fun t => hom (gap N s t) γ
def dir (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := phi N (γ μ / μ.toNNReal) s

theorem fits_part (hγ : IsBoundedBorelProfile p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    Fits (dir N s γ') (hom (base N) γ) fun t => hom (gap N s t) γ where
  base := (lipschitzVanishingAtZero_base N).isBoundedBorelProfile_hom hγ
  gap t := (lipschitzVanishingAtZero_gap N s t).isBoundedBorelProfile_hom hγ
  supp t μ h0 := by rw [dir, ← h μ (phi_of_hom_gap N s t h0).1, (phi_of_hom_gap N s t h0).2]
theorem fits (hγ : IsBoundedBorelProfile p γ) : Fits (dir N s γ) (hom (base N) γ) fun t => hom (gap N s t) γ :=
  fits_part N s hγ fun _ _ => rfl
theorem fits_parts (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    Fits (dir N s (γ + γ')) (hom (base N) γ) (fun t => hom (gap N s t) γ) ∧
      Fits (dir N s (γ + γ')) (hom (base N) γ') fun t => hom (gap N s t) γ' :=
  ⟨fits_part N s hγ fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_left h],
    fits_part N s hγ' fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_right h]⟩
theorem chi_add (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    chi B N s (γ + γ') = chi B N s γ ⊞₂ chi B N s γ' := by
  have parts := fits_parts N s hγ hγ' h0
  simp only [chi, (lipschitzVanishingAtZero_base N).hom_add h0, (lipschitzVanishingAtZero_gap N s _).hom_add h0]
  exact parts.1.field_add B parts.2
theorem chi_smul_band {I : Set ℝ} (hγ : IsBoundedBorelProfile p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    chi B N s (ω • γ) = base N ω • V B γ ⊞₂ deltaStar N ω • lin B γ (phi N ω s) := by
  have gap_eq : ∀ t, hom (gap N s t) (ω • γ) = gap N s t ω • γ := fun t => hI ▸ hom_smul_indicator _ (lipschitzVanishingAtZero_gap N s t).zero ω I
  have base_eq : hom (base N) (ω • γ) = base N ω • γ := hI ▸ hom_smul_indicator _ (lipschitzVanishingAtZero_base N).zero ω I
  rw [chi, (fits N s (hγ.smul ω)).field_one B (s := phi N ω s) fun u hu μ _ => by simp [gap_eq, gap, hu.symm],
    base_eq, gap_eq, V_smul B hγ, lin, B.F_smul hγ _ (vecAt_ne_zero _)]
  simp [gap]
theorem dist_chi (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (chi B N s γ) (chi B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have lip : ∀ f, LipschitzVanishingAtZero N.card f → ∀ μ ∈ Set.Ico 1 (p : ℝ), |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε :=
    fun f hf μ hμ => (hf.hom_lip (zero_lt_one.trans_le hμ.1)).trans
      (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact (fits N s hγ).dist_field B (fits N s hγ') (by positivity) (lip _ (lipschitzVanishingAtZero_base N))
    fun t => lip _ (lipschitzVanishingAtZero_gap N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.KeptAll (y v))
def Formula (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  hR p N (fun v => lin B γ v ⊞₂ y v) s = chi B N s γ ⊞₂ hR p N y s

theorem formula_zero : Formula B N s y 0 := by
  have h0 : IsBoundedBorelProfile p 0 := .const 0
  have band := chi_smul_band B N s (I := ∅) h0 (Set.indicator_empty _).symm 0
  rw [_root_.zero_smul, (lipschitzVanishingAtZero_base N).zero, deltaStar_zero, HCone.zero_smul, HCone.zero_smul, box_zero] at band
  rw [Formula, band, zero_box]
  exact planeFiber_congr N s fun v _ => by rw [lin, F_eq_zero B h0 (vecAt_ne_zero v) fun _ _ => rfl, zero_box]
include hy
theorem Formula.formula_add_band {I : Set ℝ} (hγ : IsBoundedBorelProfile p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : IsBoundedBorelProfile p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : Formula B N s y γ') : Formula B N s y (ω • γ + γ') := by
  have h0' : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (γ μ), h0, mul_zero]
  have labels : ∀ v ∈ N, lin B (ω • γ + γ') v ⊞₂ y v = ω • lin B γ v ⊞₂ (lin B γ' v ⊞₂ y v) := fun v hv => by
    have mem : ∀ β, IsBoundedBorelProfile p β → lin B β v ∈ Centre (planeProfileGradings B fun _ => v) := fun β hβ =>
      (commuting B _).mem (.inr ⟨β, v, hβ, fun _ _ => rfl, rfl⟩)
    rw [lin, B.F_add (hγ.smul ω) hγ' (vecAt_ne_zero v), ← B.F_smul hγ ω (vecAt_ne_zero v)]
    exact Centre.assoc (mem _ (hγ.smul ω)) (Centre.kept (mem _ hγ')) (keptBy_of_keptAll (hy v hv) _)
  have parts := fits_parts N s (hγ.smul ω) hγ' h0'
  rw [Formula, planeFiber_congr N s labels,
    curve_of_constant_weight_band hγ hI ω N fun v hv => (pos_lin hγ' hγ h0 v).box (pos_of_keptAll hγ (hy v hv)), h,
    chi_add B N s (hγ.smul ω) hγ' h0', ← base, ← chi_smul_band B N s hγ hI]
  exact (Centre.assoc (parts.1.mem B) (Centre.kept (parts.2.mem B))
    (keptBy_of_keptAll (B.fibCone_keptAll.fib N y s hy) _)).symm
theorem formula_simple {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    IsBoundedBorelProfile p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      Formula B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero => simpa using ⟨.const 0, formula_zero B N s⟩
  | succ n ih =>
    have band : IsBoundedBorelProfile p ((κ ⁻¹' {n}).indicator Real.toNNReal) := IsBoundedBorelProfile.id.indicator (hκ (measurableSet_singleton n))
    have split : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal + fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    rw [split]
    refine ⟨(band.smul _).add ih.1, Formula.formula_add_band B N s hy band rfl _ ih.1 (fun μ => ?_) ih.2⟩
    by_cases h : κ μ < n <;> simp [h, Nat.ne_of_lt]

omit hy [Fact p.Prime] in
theorem exists_simple_near (hγ : IsBoundedBorelProfile p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have hδ' : (0 : ℝ) < δ := hδ
  refine ⟨fun μ => ⌊γ μ / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    (hγ.1.coe_nnreal_real.div (measurable_id.const_mul _)).nat_floor, fun μ hμ => ⟨?_, ?_⟩⟩
  · refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    have : (γ μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    gcongr
    exact le_mul_of_one_le_right hδ'.le hμ.1
  · have pos : 0 < δ * μ := mul_pos hδ' (zero_lt_one.trans_le hμ.1)
    have h₁ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (γ μ).coe_nonneg pos.le))
    have h₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ)))
    have h₃ := mul_le_mul_of_nonneg_left hμ.2.le hδ'.le
    beta_reduce
    rw [abs_le]
    constructor <;> linarith

theorem formula (hγ : IsBoundedBorelProfile p γ) : Formula B N s y γ := by
  set R := √(B.m.real Set.univ)
  set C : ℝ := (3 + Fintype.card (OnePoint (ZMod p))) * (N.card * p * R)
  have near : ∀ δ : ℝ≥0, 0 < δ →
      dist (hR p N (fun v => lin B γ v ⊞₂ y v) s) (chi B N s γ ⊞₂ hR p N y s) ≤ δ * C := fun δ hδ => by
    obtain ⟨κ, n, hκ, h⟩ := exists_simple_near hγ hδ
    obtain ⟨hγ', e⟩ := formula_simple B N s hy hκ (fun j => j * δ) n
    set γ' := fun μ : ℝ => if κ μ < n then (κ μ : ℝ≥0) * δ * μ.toNNReal else 0
    have close : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      simpa [γ', (h μ hμ).1, zero_le_one.trans hμ.1] using (h μ hμ).2
    have h₁ : dist (hR p N (fun v => lin B γ v ⊞₂ y v) s) (hR p N (fun v => lin B γ' v ⊞₂ y v) s) ≤
        N.card * (δ * p * R) := by
      rw [← nsmul_eq_mul]
      refine (lipschitz_dist_planeFiber_le_sum N s).trans (Finset.sum_le_card_nsmul _ _ _ fun v _ => (dist_box _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      exact dist_F_le B hγ hγ' (vecAt_ne_zero v) (by positivity) close
    have h₂ := (dist_box (chi B N s γ) (hR p N y s) (chi B N s γ') (hR p N y s)).trans_eq
      (by rw [dist_self, add_zero])
    have h₃ := dist_chi B N s hγ hγ' (by positivity) close
    rw [e] at h₁
    refine (dist_triangle_right _ _ _).trans ((add_le_add h₁ (h₂.trans h₃)).trans_eq ?_)
    simp only [C, R]
    ring
  have lim : Tendsto (fun δ : ℝ≥0 => (δ : ℝ) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.mul_const C).tendsto 0).mono_left nhdsWithin_le_nhds
  exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall near))

omit hy in
theorem rationalNodeFiber_lin_eq_chi (hγ : IsBoundedBorelProfile p γ) : hR p N (lin B γ) s = chi B N s γ := by
  have := formula B N s (y := fun _ => 0) (fun _ _ => B.fibCone_keptAll.cone.zero) hγ
  simpa only [Formula, box_zero, strongFiber_zero_labels] using this

omit hy in
theorem exists_plane {d d' : Vec p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : Bands p M, B'.m = B.m ∧
    (∀ y, B.KeptAll y → B'.KeptAll y) ∧ ∀ γ, IsBoundedBorelProfile p γ → ∀ v, B.F γ (planeLine₂ p d d' v) = lin B' γ v := by
  obtain ⟨φ, fin, dual⟩ := exists_dual_forms _ hd
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame _ φ fin dual
  let B' : Bands p M :=
    { B with φ := B.φ.comp (B.a.hom g), lg := fun ι _ S => (B.lg ι _).trans (B.a.lg g ι S) }
  have hF : ∀ γ, IsBoundedBorelProfile p γ → ∀ v ≠ 0, B'.F γ v = B.F γ (g.1 v) := fun γ hγ v hv => by
    rw [F_eq B' hγ, F_eq B hγ, ← Member.F_g _ g v hv]; rfl
  have hH : ∀ γ, IsBoundedBorelProfile p γ → ∀ ψ, FinForm p ψ → B'.H γ ψ = B.H γ (coact g ψ) := fun γ hγ ψ hψ => by
    rw [H_eq B' hγ, H_eq B hγ, ← Member.H_g _ g ψ hψ]; rfl
  refine ⟨B', rfl, fun y hy v ψ hψ hv => ?_, fun γ hγ v => ?_⟩
  · rw [hF 1 (.const 1) v fun e => hv (by simp [e]), hH 1 (.const 1) ψ hψ]
    exact hy _ _ (hψ.coact g) (by simpa using hv)
  · have h₀ : g.1 (e p 0) = d := (hg 0).1
    have h₁ : g.1 (e p 1) = d' := (hg 1).1
    rw [lin, hF γ hγ _ (vecAt_ne_zero v)]
    induction v <;> simp [planeLine₂, vecAt, h₀, h₁]

end AbcFoundations.JetTheory.ProfileCurves
