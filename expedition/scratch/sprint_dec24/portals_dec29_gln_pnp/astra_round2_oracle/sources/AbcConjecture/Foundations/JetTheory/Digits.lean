module

public import AbcConjecture.Foundations.JetTheory.FormMember.Charts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard FormMemberDigits
variable {p : ℕ} [Fact p.Prime]

structure Digits (W : ResData p) where
  band : (ℝ → ℝ≥0) → (NameSampleSpace → ZMod p) → W.M.F
  eqv : ∀ γ, IsBoundedBorelProfile p γ → Eqv (band γ)
  m : Measure ℝ
  B : (ℕ ↪ ℕ) → Bands p W.M
  m_eq : ∀ ι, (B ι).m = m
  link : ∀ ι γ d, IsBoundedBorelProfile p γ → d ≠ 0 → (B ι).F γ d = band γ (form p ι d)
  one : ∀ e, Unif e → band 1 e = FZ W e
  oneH : ∀ ι φ i, (∀ l, i ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
    (B ι).H 1 φ = FZ W (hypVar ι i φ) ⊞₂ negCoordinateFiltration W (nms p ι i)

private theorem exists_renameVar_eq_of_unif {Γ : Type} [Fintype Γ] {E E' : NameSampleSpace → Γ} (h : Unif E) (h' : Unif E') :
    ∃ g : Ren, variableMap₂ g E = E' := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
private theorem e_ne (l : ℕ) : e p l ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero

variable {W : ResData p}
theorem exists_digits [W.IsDense] : Nonempty (Digits W) := ⟨{
  band γ := readOn (form p (.refl ℕ) (e p 0)) ((bands W (.refl ℕ)).F γ (e p 0))
  eqv _ hγ := (readOn_eqv (unif_form (e_ne 0)) (fix_bands hγ (e_ne 0))).1
  m := (bands W (.refl ℕ)).m
  B := bands W
  m_eq ι := bands_m W ι _
  link ι _ _ hγ hd := bands_link hγ _ ι hd
  one E hE := by
    obtain ⟨g, rfl⟩ := exists_renameVar_eq_of_unif (unif_form (ι := .refl ℕ) (e_ne 0)) hE
    rw [readOn_spec (fix_bands isBoundedBorelProfile_one (e_ne 0)), bands_F_one (e_ne 0), smul_varFiltration g (loc_form _)]
  oneH _ _ _ h h₀ := bands_H_one h₀ (within_range.2 h) }⟩

namespace Digits
variable [W.IsDense] (D : Digits W) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ')
  {e e' : NameSampleSpace → ZMod p}

section Charts
variable {ι : ℕ ↪ ℕ}
omit [W.IsDense] in
private theorem move_link (ι : ℕ ↪ ℕ) (g : Ren) (hγ : IsBoundedBorelProfile p γ) {d : Vec p} (hd : d ≠ 0) :
    ((D.B ι).move g).F γ d = D.band γ (variableMap₂ g (form p ι d)) := by
  rw [Bands.move_F, D.link ι γ d hγ hd, D.eqv γ hγ g _ (unif_form hd)]
omit [W.IsDense] in
private theorem exists_line (he : Unif e) : ∃ B : Bands p W.M, B.m = D.m ∧ ∀ {γ}, IsBoundedBorelProfile p γ →
    D.band γ e = B.F γ (AbcFoundations.JetTheory.e p 0) := by
  obtain ⟨g, rfl⟩ := exists_renameVar_eq_of_unif (unif_form (ι := .refl ℕ) (e_ne 0)) he
  exact ⟨(D.B _).move g, D.m_eq _, fun hγ => (D.move_link _ g hγ (e_ne 0)).symm⟩
omit [W.IsDense] in
private theorem H_one {φ : Form p} (h₀ : φ ≠ 0) {n : ℕ} (hn : Within (Finset.range n) φ) :
    (D.B ι).H 1 φ = hypPt W ι (Finset.range n) φ := D.oneH ι φ n (within_range.1 hn) h₀

private theorem keptAll {I : Finset Name} (hI : ∀ l, nm p (ι l) ∉ I) {y : W.M.F} (hy : LivesOn I y) :
    (D.B ι).KeptAll y := by
  refine (D.B ι).keptAll_of_inner_nonneg (fun d hd => ?_) fun φ hφ => ?_
  · rw [D.link ι 1 d isBoundedBorelProfile_one hd, D.one _ (unif_form hd), coneInner_comm, inner_eq_zero_of_inN_of_livesOn (disjoint_names_of_forall_notMem fun l _ => hI l)
      (inInvariantPolarCone_variableFiltration (loc_form d)) (livesOn_form subset_rfl) hy]
  · obtain ⟨n, hn⟩ := (eventually_within hφ).exists
    rw [D.H_one hφ.1 hn, coneInner_comm,
      inner_eq_zero_of_inN_of_livesOn (disjoint_names_of_forall_notMem fun l _ => hI l) (inInvariantPolarCone_hyperplanePoint _ φ) (livesOn_hypPt _ φ) hy]
private theorem keptAll_inv (ι : ℕ ↪ ℕ) {y : W.M.F} (hy : IsRenamingInvariant y) : (D.B ι).KeptAll y :=
  D.keptAll (I := ∅) (by simp) fun g _ _ _ => hy g

private def vec {σ : Type} [Fintype σ] (i : σ ↪ ℕ) : (σ → ZMod p) →ₗ[ZMod p] Vec p :=
  Fintype.linearCombination (ZMod p) fun α => Finsupp.single (i α) 1
end Charts

private theorem ae_mem : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by
  rw [← D.m_eq (.refl ℕ)]
  exact (D.B _).m_supp

include hγ
theorem isNormalPoint₂ : IsNormalPoint (D.band γ) := ⟨D.eqv γ hγ, fun E hE => by
  obtain ⟨g, rfl⟩ := exists_renameVar_eq_of_unif (unif_form (ι := .refl ℕ) (e_ne 0)) hE
  rw [← D.move_link _ g hγ (e_ne 0), Bands.move_F]
  refine InInvariantPolarCone.g (fun y hy => ?_) g
  rw [coneInner_comm, ((D.keptAll_inv _ hy).orthogonal_and_keeps_profiles hγ).1 _ (e_ne 0)]⟩
theorem unit (he : Unif e) {c : ZMod p} (hc : c ≠ 0) : D.band γ (fun ω => c * e ω) = D.band γ e := by
  obtain ⟨g, rfl⟩ := exists_renameVar_eq_of_unif (unif_form (ι := .refl ℕ) (e_ne 0)) he
  rw [← D.move_link _ g hγ (e_ne 0), ← Bands.F_unit _ hγ hc, D.move_link _ g hγ (smul_ne_zero hc (e_ne 0)), form_smul]
  rfl
theorem smul (he : Unif e) (c : ℝ≥0) : D.band (c • γ) e = c • D.band γ e := by
  obtain ⟨B, -, hB⟩ := D.exists_line he
  rw [hB hγ, hB (hγ.smul c), B.F_smul hγ c (e_ne 0)]
section Two
include hγ'
theorem add (he : Unif e) : D.band (γ + γ') e = D.band γ e ⊞₂ D.band γ' e := by
  obtain ⟨B, -, hB⟩ := D.exists_line he
  rw [hB hγ, hB hγ', hB (hγ.add hγ'), B.F_add hγ hγ' (e_ne 0)]
theorem inner_band_eq_integral (he : Unif e) : ip (D.band γ e) (D.band γ' e) = ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  obtain ⟨B, hm, hB⟩ := D.exists_line he
  rw [hB hγ, hB hγ', B.inner_lineBand_lineBand hγ hγ' (e_ne 0), hm]
theorem congr (he : Unif e) (h : γ =ᵐ[D.m] γ') : D.band γ e = D.band γ' e := by
  obtain ⟨B, hm, hB⟩ := D.exists_line he
  rw [hB hγ, hB hγ', B.F_congr hγ hγ' (hm ▸ h) (e_ne 0)]
omit hγ' in
private theorem le_self : ShiftLe (D.band γ) (D.band γ) := fun E E' hE => by
  obtain ⟨g, hg⟩ := exists_renameVar_eq_of_unif (unif_pair (ι := .refl ℕ) indep_e) hE
  obtain ⟨rfl, rfl⟩ : variableMap₂ g (form p (.refl ℕ) (AbcFoundations.JetTheory.e p 0)) = E ∧ variableMap₂ g (form p (.refl ℕ) (AbcFoundations.JetTheory.e p 1)) = E' :=
    ⟨congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have ne : AbcFoundations.JetTheory.e p 0 + AbcFoundations.JetTheory.e p 1 ≠ 0 := fun h => by simpa [AbcFoundations.JetTheory.e] using DFunLike.congr_fun h 0
  have := ((D.B (.refl ℕ)).move g).flatF hγ indep_e
  rwa [D.move_link _ g hγ (e_ne 0), D.move_link _ g hγ (e_ne 1), D.move_link _ g hγ ne, form_add] at this
private theorem add_sub (he : Unif e) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    D.band γ e ⊞₂ D.band (γ' - γ) e = D.band γ' e := by
  rw [← D.add hγ (hγ'.sub hγ.1) he]
  exact D.congr (hγ.add (hγ'.sub hγ.1)) hγ' he (D.ae_mem.mono fun μ hμ => add_tsub_cancel_of_le (h μ hμ))
theorem le (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : ShiftLe (D.band γ) (D.band γ') := by
  refine le_iff.2 (leUpToDist_iff_leShift.2 fun E' hE' => ?_)
  rw [← D.add_sub hγ hγ' hE' h]
  exact LeShift.box (D.isNormalPoint₂ hγ) ((D.eqv γ hγ).fix hE') ((D.eqv _ (hγ'.sub hγ.1)).fix hE')
    (leUpToDist_iff_leShift.1 (le_iff.1 (D.le_self hγ)) E' hE')
end Two
theorem mass (he : Unif e) : ip (FZ W e) (D.band γ e) = ∫ μ, (γ μ : ℝ) ∂D.m := by
  simpa [D.one e he] using D.inner_band_eq_integral isBoundedBorelProfile_one hγ he
omit hγ in
private theorem band_const (he : Unif e) (ϱ : ℝ≥0) : D.band (fun _ => ϱ) e = ϱ • FZ W e := by
  rw [← D.one e he, ← D.smul isBoundedBorelProfile_one he]
  exact congrArg (D.band · e) (funext fun _ => (mul_one ϱ).symm)
theorem le_F {ϱ : ℝ≥0} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) : ShiftLe (D.band γ) fun e => ϱ • FZ W e := fun E E' hE => by
  beta_reduce
  rw [← D.band_const (unif_pair_iff.1 hE).2.1]
  exact D.le hγ (.const ϱ) h E E' hE
omit hγ
theorem zero (he : Unif e) : D.band 0 e = 0 := (D.band_const he 0).trans (HCone.zero_smul _)
theorem m_mass : IsFiniteMeasure D.m ∧ D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 ∧ D.m.real Set.univ = Real.log p := by
  have he := unif_form (ι := .refl ℕ) (e_ne (p := p) 0)
  have mass := D.mass isBoundedBorelProfile_one he
  rw [D.one _ he, coneInner_self, norm_sq_varFiltration he.1, he.H, ZMod.card] at mass
  exact ⟨D.m_eq (.refl ℕ) ▸ inferInstance, D.ae_mem, by simpa using mass.symm⟩

private theorem smul_finsetBox {σ : Type} (s : Finset σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • finsetBoxSum s u = finsetBoxSum s fun α => c • u α := by
  unfold finsetBoxSum
  induction s.toList with
  | nil => exact HCone.smul_zero c
  | cons a l ih => exact (smul_box c (u a) _).trans (congrArg _ ih)
private theorem finsetBox_eq_zero {σ : Type} {s : Finset σ} {u : σ → W.M.F} (h : ∀ α ∈ s, u α = 0) : finsetBoxSum s u = 0 := by
  rw [← HCone.zero_smul (finsetBoxSum s u), smul_finsetBox, finsetBoxSum, finsetBoxSum]
  exact congrArg _ (List.map_congr_left fun α hα => by rw [h α (Finset.mem_toList.1 hα), HCone.smul_zero])
private theorem finsetBox_univ_single {σ : Type} [Fintype σ] [DecidableEq σ] {u : σ → W.M.F} {α : σ} (h : ∀ β ≠ α, u β = 0) :
    finsetBoxSum Finset.univ u = u α := by
  rw [← Finset.insert_erase (Finset.mem_univ α), finsetBoxSum_insert (flat_pair (u α) 0) (Finset.notMem_erase α _),
    finsetBox_eq_zero fun β hβ => h β (Finset.ne_of_mem_erase hβ), box_zero]
  intro β _
  by_cases hβ : β = α
  · exact ⟨1, 0, by simp [hβ]⟩
  · exact ⟨0, 0, by simp [h β hβ]⟩

private theorem isCone_line (he : Unif e) : IsCone {x | ∃ γ, IsBoundedBorelProfile p γ ∧ x = D.band γ e} where
  zero := ⟨0, .const 0, (D.zero he).symm⟩
  smul := by
    rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.smul c, (D.smul hγ he c).symm⟩
  box := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, hγ.add hγ', (D.add hγ hγ' he).symm⟩
private theorem inner_band_add (he : Unif e) {γ₀ γ γ'} (hγ₀ : IsBoundedBorelProfile p γ₀) (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ') :
    ip (D.band γ₀ e) (D.band (γ + γ') e) = ip (D.band γ₀ e) (D.band γ e) + ip (D.band γ₀ e) (D.band γ' e) := by
  obtain ⟨B, -, hB⟩ := D.exists_line he
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_frame (fun _ : Unit => AbcFoundations.JetTheory.e p 0) (fun _ => eStar p 0)
    (fun _ => (within_eStar 0).finForm fun h => by simpa [eStar] using LinearMap.congr_fun h (Finsupp.single 0 1))
    fun _ _ => by simp [AbcFoundations.JetTheory.e, eStar]
  rw [D.add hγ hγ' he, hB hγ₀, hB hγ, hB hγ']
  exact flat.add _ (mem _ () hγ).1 _ (mem _ () hγ').1 _ (mem _ () hγ₀).1

theorem flat {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod p} (hE : Unif fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, FlatCone 𝒦 ∧ (∀ γ α, IsBoundedBorelProfile p γ → D.band γ (E α) ∈ 𝒦) ∧
      (∀ x ∈ 𝒦, InInvariantPolarCone x ∧ Fix (fun ω α => E α ω) x) ∧
      ∀ x ∈ 𝒦, ∃ γ : σ → ℝ → ℝ≥0, (∀ α, IsBoundedBorelProfile p (γ α)) ∧ x = finsetBoxSum Finset.univ fun α => D.band (γ α) (E α) := by
  obtain ⟨unif, indep⟩ := unif_pi_iff.1 hE
  obtain ⟨Z, -, hZ⟩ := exists_indep Unit hE.1
  have prod := fun (γ γ' : σ → ℝ → ℝ≥0) (hγ : ∀ α, IsBoundedBorelProfile p (γ α)) (hγ' : ∀ α, IsBoundedBorelProfile p (γ' α)) =>
    N_prodF indep hZ.symm (fun α => D.isCone_line (unif α))
      (by rintro α _ ⟨γ, hγ, rfl⟩; exact ⟨(D.isNormalPoint₂ hγ).inN _ (unif α), (D.eqv γ hγ).fix (unif α)⟩)
      (fun α => ⟨γ α, hγ α, rfl⟩) (fun α => ⟨γ' α, hγ' α, rfl⟩) (cone_fix Z).1.zero (cone_fix Z).1.zero
  simp only [box_zero, coneInner_zero_left, add_zero] at prod
  have box : ∀ γ γ' : σ → ℝ → ℝ≥0, (∀ α, IsBoundedBorelProfile p (γ α)) → (∀ α, IsBoundedBorelProfile p (γ' α)) →
      (finsetBoxSum Finset.univ fun α => D.band (γ α) (E α)) ⊞₂ (finsetBoxSum Finset.univ fun α => D.band (γ' α) (E α)) =
        finsetBoxSum Finset.univ fun α => D.band (γ α + γ' α) (E α) := fun γ γ' hγ hγ' => by
    simp only [(prod γ γ' hγ hγ').2.2.2, D.add (hγ _) (hγ' _) (unif _)]
  refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, fun γ α hγ => ?_, ?_, fun _ hx => hx⟩
  · exact ⟨0, fun _ => .const 0, (finsetBox_eq_zero fun α _ => D.zero (unif α)).symm⟩
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨_, fun α => (hγ α).smul c, by simp only [smul_finsetBox, D.smul (hγ _) (unif _)]⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨_, fun α => (hγ α).add (hγ' α), box γ γ' hγ hγ'⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩ _ ⟨γ₀, hγ₀, rfl⟩
    rw [box γ γ' hγ hγ', (prod γ₀ _ hγ₀ fun α => (hγ α).add (hγ' α)).2.2.1, (prod γ₀ γ hγ₀ hγ).2.2.1,
      (prod γ₀ γ' hγ₀ hγ').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => D.inner_band_add (unif α) (hγ₀ α) (hγ α) (hγ' α)
  · refine ⟨Pi.single α γ, fun β => ?_, ?_⟩
    · by_cases hβ : β = α
      · rwa [hβ, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hβ]
        exact .const 0
    · rw [finsetBox_univ_single (α := α) fun β hβ => by rw [Pi.single_eq_of_ne hβ, D.zero (unif β)], Pi.single_eq_same]
  · rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨(prod γ γ hγ hγ).1, (cone_fix _).1.finsetBoxSum₂ fun α _ =>
      ((D.eqv _ (hγ α)).fix (unif α)).mono fun _ _ h => congrFun h α⟩

private theorem H_eq {M : FiniteLengthSystem.{0} (Kb p)} (B : Bands p M) {γ} (hγ : IsBoundedBorelProfile p γ) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ ϱ) {d : Vec p} {φ : Form p} (hφ : FinForm p φ) (hd : φ d = 1) :
    B.H γ φ = ϱ • B.H 1 φ ⊞₂ B.F ((fun _ => ϱ) - γ) d := by
  have rest := (IsBoundedBorelProfile.const (p := p) ϱ).sub hγ.1
  have sum := hγ.add rest
  have all := (isBoundedBorelProfile_one (p := p)).smul ϱ
  have ae : γ + ((fun _ => ϱ) - γ) =ᵐ[B.m] ϱ • 1 :=
    (show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p from B.m_supp).mono fun μ hμ =>
      (add_tsub_cancel_of_le (h μ hμ)).trans (mul_one ϱ).symm
  have congr : B.H (ϱ • 1) φ = B.H (γ + ((fun _ => ϱ) - γ)) φ := by
    refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
    rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, B.inner_hyperplaneBand_hyperplaneBand all all hφ, B.inner_hyperplaneBand_hyperplaneBand sum sum hφ, B.inner_hyperplaneBand_hyperplaneBand all sum hφ,
      integral_congr_ae (ae.mono fun μ hμ => congrArg₂ (fun a b : ℝ≥0 => (a * b : ℝ)) hμ hμ),
      integral_congr_ae (ae.mono fun μ hμ => congrArg (fun b : ℝ≥0 => ((ϱ • (1 : ℝ → ℝ≥0)) μ * b : ℝ)) hμ)]
    ring
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_frame (fun _ : Unit => d) (fun _ => φ) (fun _ => hφ) fun _ _ => by simp [hd]
  have opp : B.F _ d ⊞₂ B.H _ φ = 0 := B.opp rest hφ (hd ▸ one_ne_zero)
  rw [← B.H_smul isBoundedBorelProfile_one ϱ hφ, congr, B.H_add hγ rest hφ,
    flat.assoc (mem _ () hγ).2 (mem _ () rest).2 (mem _ () rest).1, box_comm (B.H _ φ) (B.F _ d), opp,
    box_zero]

omit [W.IsDense] in
private theorem exists_dual {n : ℕ} {φ : Form p} (hn : Within (Finset.range n) φ) (h₀ : φ ≠ 0) :
    ∃ d, InInitialSpan p n d ∧ φ d = 1 := by
  obtain ⟨l, hl⟩ : ∃ l, φ (Finsupp.single l 1) ≠ 0 :=
    not_forall.1 fun h => h₀ (LinearMap.ext fun _ => apply_eq_zero fun l _ => h l)
  refine ⟨(φ (Finsupp.single l 1))⁻¹ • Finsupp.single l 1, Finsupp.support_smul.trans
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (not_not.1 fun h => hl (hn l h)))), ?_⟩
  rw [φ.map_smul, smul_eq_mul, inv_mul_cancel₀ hl]

omit [W.IsDense] in
private theorem variableFiltration_hyperplane_eq {n : ℕ} {E : Fin n → NameSampleSpace → ZMod p} (φ : Form p)
    {Z : NameSampleSpace → hyp (Finset.range n) φ → ZMod p} (hZ : ∀ ω d, Z ω d = ∑ α : Fin n, d.1 α * E α ω) : FZ W Z =
      FZ W fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω := by
  have apply : ∀ d, InInitialSpan p n d → φ d = ∑ α : Fin n, d α * φ (Finsupp.single α 1) := fun d hd => by
    conv_lhs => rw [← d.sum_single, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range, map_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [← Finsupp.smul_single_one, φ.map_smul, smul_eq_mul]
  refine varFiltration_congr (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun a => ?_
  · rw [hZ, hZ]
    exact congrFun h ⟨fun α => d.1 α, (apply d d.2.1).symm.trans d.2.2⟩
  · have val : ∀ α : Fin n, vec Fin.valEmbedding a.1 α = a.1 α := fun α => by
      simp [vec, Fintype.linearCombination_apply, Finsupp.single_apply, Fin.val_inj]
    have inA : InInitialSpan p n (vec Fin.valEmbedding a.1) := fun l hl => Finset.mem_range.2 (not_le.1 fun h =>
      Finsupp.mem_support_iff.1 hl (by
        simp [vec, Fintype.linearCombination_apply, fun α : Fin n => (α.2.trans_le h).ne]))
    simpa only [hZ, val] using congrFun h ⟨_, inA, by simpa only [apply _ inA, val] using a.2⟩

theorem exists_bands_at {n : ℕ} {B : Blk} {E : Fin n → NameSampleSpace → ZMod p} (hE : Unif fun ω α => E α ω)
    (hB : B.GeneratesBlock fun ω α => E α ω) : ∃ B' : Bands p W.M, B'.m = D.m ∧
      (∀ γ (d : Vec p), IsBoundedBorelProfile p γ → d ≠ 0 → InInitialSpan p n d → B'.F γ d = D.band γ fun ω => ∑ α : Fin n, d α * E α ω) ∧
      (∀ φ : Form p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → B'.H 1 φ =
        FZ W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
          B.neg W) ∧
      ∀ γ (φ : Form p), IsBoundedBorelProfile p γ → (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 →
        InInvariantPolarCone (B'.H γ φ) ∧ B.LivesOnBlock (B'.H γ φ) := by
  obtain ⟨g, hg, neg⟩ := exists_carry (W := W) (.refl ℕ) hE hB
  have hF : ∀ γ (d : Vec p), IsBoundedBorelProfile p γ → d ≠ 0 → InInitialSpan p n d →
      ((D.B (.refl ℕ)).move g).F γ d = D.band γ fun ω => ∑ α : Fin n, d α * E α ω := fun γ d hγ hd hn => by
    rw [D.move_link _ g hγ hd, hg d hn]
  have hH : ∀ φ : Form p, (∀ l, n ≤ l → φ (Finsupp.single l 1) = 0) → φ ≠ 0 → ((D.B (.refl ℕ)).move g).H 1 φ =
      FZ W (fun ω (d : {d : Fin n → ZMod p // ∑ α, d α * φ (Finsupp.single α 1) = 0}) => ∑ α, d.1 α * E α ω) ⊞₂
        B.neg W := fun φ hn h₀ => by
    rw [Bands.move_H, D.H_one h₀ (within_range.2 hn), smul_hypPt, neg]
    exact congrArg (· ⊞₂ _) (variableFiltration_hyperplane_eq φ fun ω d => congrFun (hg d.1 d.2.1) ω)
  refine ⟨(D.B (.refl ℕ)).move g, D.m_eq _, hF, hH, fun γ φ hγ hn h₀ => ⟨?_, ?_⟩⟩
  · rw [Bands.move_H]
    refine InInvariantPolarCone.g (fun y hy => ?_) g
    rw [coneInner_comm, ((D.keptAll_inv _ hy).orthogonal_and_keeps_profiles hγ).2.1 φ ((within_range.2 hn).finForm h₀)]
  · obtain ⟨ϱ, hϱ⟩ := hγ.2
    obtain ⟨d, inA, hd⟩ := exists_dual (within_range.2 hn) h₀
    have d₀ : d ≠ 0 := fun h => by simp [h] at hd
    have rest := (IsBoundedBorelProfile.const (p := p) ϱ).sub hγ.1
    have on : ∀ {Γ : Type} {Z : NameSampleSpace → Γ}, FunOf Z (fun ω α => E α ω) → B.VarOn Z := fun h =>
      hB.ge.trans (ker_le_of_funOf h)
    have sum : ∀ {ω ω' : NameSampleSpace} (a : Fin n → ZMod p), (fun α => E α ω) = (fun α => E α ω') →
        ∑ α, a α * E α ω = ∑ α, a α * E α ω' := fun a h => by simp only [congrFun h _]
    rw [H_eq _ hγ (fun μ hμ => hϱ ⟨μ, hμ, rfl⟩) ((within_range.2 hn).finForm h₀) hd, hH φ hn h₀, hF _ d rest d₀ inA]
    refine (cone_on B).1.box _ ((cone_on B).1.smul ϱ _ ((cone_on B).1.box _ ?_ _ B.on_top.2)) _ ?_
    · exact (fix_varFiltration (hE.1.funOf fun _ _ h => funext fun a => sum a.1 h)).on
        (on fun _ _ h => funext fun a => sum a.1 h)
    · exact ((D.eqv _ rest).fix (hg d inA ▸ (unif_form d₀).variableMap₃ g)).on (on fun _ _ h => sum _ h)

omit [W.IsDense] in
private theorem form_lineD (ι : ℕ ↪ ℕ) (d d' : Vec p) (v : OnePoint (ZMod p)) :
    form p ι (planeLine₂ p d d' v) = planeLine (form p ι d) (form p ι d') v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => simp only [planeLine₂, planeLine, form_add, form_smul, ZMod.natCast_zmod_val]
omit [W.IsDense] in
private theorem lineD_basis_ne_zero (v : OnePoint (ZMod p)) : planeLine₂ p (AbcFoundations.JetTheory.e p 0) (AbcFoundations.JetTheory.e p 1) v ≠ 0 := by
  induction v using OnePoint.rec with
  | infty => exact e_ne 1
  | coe s => exact fun h => by simpa [planeLine₂, AbcFoundations.JetTheory.e] using DFunLike.congr_fun h 0
omit [W.IsDense] in
private theorem sameLaw_pair {Γ Δ : Type} [Fintype Γ] {E E' : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E) (hE' : Unif E')
    (h : Indep E Z) (h' : Indep E' Z) : SameLaw (pair E Z) (pair E' Z) := fun c => by
  simp only [Prod.ext_iff]
  rw [h.2.2, h'.2.2, hE.2, hE'.2]

theorem curve_formula {Δ : Type} {Z : NameSampleSpace → Δ} (he : Unif (pair e e')) (hZ : Indep (pair e e') Z) {γ} (hγ : IsBoundedBorelProfile p γ)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, Fix Z (y v)) (s) :
    hR p N (fun v => D.band γ (planeLine e e' v) ⊞₂ y v) s =
      hR p N (fun v => D.band γ (planeLine e e' v)) s ⊞₂ hR p N y s := by
  obtain ⟨I, hI⟩ := hZ.2.1
  obtain ⟨k, hk⟩ := eventually_atTop.1 (eventually_notMem (p := p) (.refl ℕ) I)
  let ι : ℕ ↪ ℕ := addRightEmbedding k
  have far : ∀ l, nm p (ι l) ∉ I := fun l => hk _ (Nat.le_add_left k l)
  have unif := unif_pair (ι := ι) (indep_e (p := p))
  have dep : DependsOn (pair (form p ι (AbcFoundations.JetTheory.e p 0)) (form p ι (AbcFoundations.JetTheory.e p 1))) (names p ι {0, 1} : Set Name) :=
    fun _ _ h => Prod.ext (dependsOn_form (Finsupp.support_single_subset.trans (by simp)) h)
      (dependsOn_form (Finsupp.support_single_subset.trans (by simp)) h)
  obtain ⟨g, hg⟩ := conj' (unif.1.pair ⟨I, hI⟩) (he.1.pair ⟨I, hI⟩)
    (sameLaw_pair unif he (indep_of_disjoint dep hI (disjoint_names_of_forall_notMem fun l _ => far l)) hZ)
  obtain ⟨rfl, rfl, fix⟩ : variableMap₂ g (form p ι (AbcFoundations.JetTheory.e p 0)) = e ∧ variableMap₂ g (form p ι (AbcFoundations.JetTheory.e p 1)) = e' ∧ variableMap₂ g Z = Z :=
    ⟨congrArg (Prod.fst ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩
  have line : ∀ v, g • (D.B ι).F γ (planeLine₂ p (AbcFoundations.JetTheory.e p 0) (AbcFoundations.JetTheory.e p 1) v) =
      D.band γ (planeLine (variableMap₂ g (form p ι (AbcFoundations.JetTheory.e p 0))) (variableMap₂ g (form p ι (AbcFoundations.JetTheory.e p 1))) v) := fun v => by
    rw [← Bands.move_F, D.move_link ι g hγ (lineD_basis_ne_zero v), form_lineD]
    induction v using OnePoint.rec <;> rfl
  have := congrArg (g • ·) ((D.B ι).curve_formula indep_e hγ N y (fun v hv => D.keptAll far ((hy v hv).livesOn hI)) s).1
  simp only [g_box, smul_rationalNodeFiber, line] at this
  rwa [rationalNodeFiber_congr N (fun v hv => hy v hv g fix), rationalNodeFiber_congr N fun v hv => congrArg (_ ⊞₂ ·) (hy v hv g fix)] at this
end Digits

end AbcFoundations.JetTheory
