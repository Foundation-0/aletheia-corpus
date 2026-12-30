module

public import AbcConjecture.Foundations.JetTheory.FormMember.Member

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
namespace FormMemberDigits
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {ι ι' : ℕ ↪ ℕ}

theorem form_eq_sum {n : ℕ} {d : Vec p} (hd : InInitialSpan p n d) :
    form p ι d = fun ω => ∑ α : Fin n, d α * coord p (ι α) ω := funext fun ω => by
  rw [form, Finsupp.sum_of_support_subset _ hd _ (by simp), Finset.sum_range]
theorem eventually_inInitialSpan (d : Vec p) : ∀ᶠ n in atTop, InInitialSpan p n d :=
  (eventually_gt_atTop (d.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)
omit [Fact p.Prime] in
theorem disjoint_names_of_forall_notMem {s : Finset ℕ} {I : Finset Name} (h : ∀ l ∈ s, nm p (ι l) ∉ I) :
    Disjoint (names p ι s) I := Finset.disjoint_left.2 (Finset.forall_mem_image.2 h)
omit [Fact p.Prime] in
theorem eventually_notMem (ι : ℕ ↪ ℕ) (I : Finset Name) : ∀ᶠ l in atTop, nm p (ι l) ∉ I := by
  have inj : Function.Injective fun l => nm p (ι l) := fun _ _ h => ι.injective (congrArg Prod.snd h)
  exact Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite.eventually I.eventually_cofinite_notMem

theorem exists_carry (ι : ℕ ↪ ℕ) {n : ℕ} {B : Blk} {E : Fin n → NameSampleSpace → ZMod p} (hE : Unif fun ω α => E α ω)
    (hB : B.GeneratesBlock fun ω α => E α ω) : ∃ g : Ren,
      (∀ d, InInitialSpan p n d → variableMap₂ g (form p ι d) = fun ω => ∑ α : Fin n, d α * E α ω) ∧
        g • negCoordinateFiltration W (names p ι (Finset.range n)) = B.neg W := by
  obtain ⟨g, hg, cov⟩ := Blk.exists_coords two_le hB hE (Fin.valEmbedding.trans ι)
  refine ⟨g, fun d hd => ?_, ?_⟩
  · simp only [form_eq_sum hd, ← hg]
    rfl
  · rw [← Blk.neg_congr cov, Blk.neg]
    congr 2
    ext m
    simp [names, Fin.exists_iff]

theorem exists_finitaryGL_apply_basis_eq {d : Vec p} (hd : d ≠ 0) : ∃ g : FinitaryGL p, g.1 (e p 0) = d := by
  obtain ⟨φ, fin, h₁, h₂⟩ : ∃ φ : Form p, (∀ᶠ n in atTop, φ (e p n) = 0) ∧ φ (e p 0) = 1 ∧ φ d ≠ 0 := by
    by_cases h : d 0 = 0
    · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
      have : l ≠ 0 := fun e => hl (e ▸ h)
      refine ⟨eStar p 0 + eStar p l, (eventually_gt_atTop l).mono fun n hn => ?_, by simp [e, eStar, this],
        by simpa [eStar, h] using hl⟩
      simp [e, eStar, hn.ne, hn.ne_zero.symm]
    · exact ⟨eStar p 0, (eventually_gt_atTop 0).mono fun n hn => by simp [e, eStar, hn.ne], by simp [e, eStar], h⟩
  let f : Vec p →ₗ[ZMod p] Vec p := LinearMap.id + φ.smulRight (d - e p 0)
  let f' : Vec p →ₗ[ZMod p] Vec p := LinearMap.id - φ.smulRight ((φ d)⁻¹ • (d - e p 0))
  have inv : f ∘ₗ f' = LinearMap.id ∧ f' ∘ₗ f = LinearMap.id := by
    constructor <;>
    · refine LinearMap.ext fun x => ?_
      simp only [f, f', LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_sub, LinearMap.map_smul, h₁]
      match_scalars <;> field_simp <;> ring
  refine ⟨⟨LinearEquiv.ofLinearMap f f' inv.1 inv.2, fin.mono fun n hn => ?_⟩, ?_⟩
  · exact show f (e p n) = e p n by simp [f, hn]
  · exact show f (e p 0) = d by simp [f, h₁]

theorem isBoundedBorelProfile_one : IsBoundedBorelProfile p 1 := IsBoundedBorelProfile.const 1

variable [W.IsDense]
def bands (W : ResData p) [W.IsDense] (ι : ℕ ↪ ℕ) : Bands p W.M where
  M₀ := W.M
  mass := W.mass
  a := act W ι
  X := member W ι
  B := (exists_bands W.mass (member W ι)).some
  φ := PP.Hom.id _
  lg _ _ _ := rfl
theorem bands_F_one {d : Vec p} (hd : d ≠ 0) : (bands W ι).F 1 d = FZ W (form p ι d) := (bands W ι).F_one hd
theorem bands_H_one {φ : Form p} (h₀ : φ ≠ 0) {s : Finset ℕ} (hs : Within s φ) :
    (bands W ι).H 1 φ = hypPt W ι s φ := ((bands W ι).H_one (hs.finForm h₀)).trans (hyperplaneFiltration_eq hs)

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ)
include hγ
theorem ren_smul_bands_F (g : FinitaryGL p) {d : Vec p} (hd : d ≠ 0) : chartRenaming ι g • (bands W ι).F γ d = (bands W ι).F γ (g.1 d) := by
  rw [Bands.F, Bands.F, dite_eq_left hγ, dite_eq_left hγ]
  exact ((bands W ι).B.prof ⟨γ, hγ⟩).F_g g d hd

theorem fix_bands {d₀ : Vec p} (h₀ : d₀ ≠ 0) : Fix (form p ι d₀) ((bands W ι).F γ d₀) := fun g hg => by
  obtain ⟨I, hI⟩ := g.2
  obtain ⟨i, hi, far⟩ :=
    ((eventually_inInitialSpan d₀).and (eventually_forall_ge_atTop.2 (eventually_notMem (p := p) ι I))).exists
  refine (bands W ι).cone_line (fibCone_fixed {g}) i d₀ h₀ hi (fun c d hd hl => ?_) (fun φ hφ hφi => ?_) hγ g rfl
  · rintro g rfl
    have ne : c • d₀ + d ≠ 0 := fun h => by
      obtain ⟨l, mem⟩ := Finsupp.support_nonempty_iff.2 hd
      have zero : d₀ l = 0 := Finsupp.notMem_support_iff.1 fun h => (Finset.mem_range.1 (hi h)).not_ge (hl l mem)
      exact Finsupp.mem_support_iff.1 mem (by simpa [zero] using DFunLike.congr_fun h l)
    have fix : variableMap₂ g (form p ι d) = form p ι d :=
      Renaming.varMove_eq_of_disjoint hI (disjoint_names_of_forall_notMem fun l mem => far l (hl l mem)).symm (dependsOn_form subset_rfl)
    rw [bands_F_one ne]
    refine fix_varFiltration (loc_form _) g (funext fun ω => ?_)
    simp only [form_add, form_smul]
    exact congrArg₂ (c * · + ·) (congrFun hg ω) (congrFun fix ω)
  · rintro g rfl
    obtain ⟨n, hn⟩ := (eventually_within hφ).exists
    have within : Within (Finset.Ico i n) φ := fun l hl =>
      (lt_or_ge l i).elim (hφi l) fun h => hn l (by simpa [h] using hl)
    rw [bands_H_one hφ.1 within]
    exact livesOn_hypPt _ φ g I hI (disjoint_names_of_forall_notMem fun l hl => far l (Finset.mem_Ico.1 hl).1)

omit hγ in
theorem exists_tendsto (W : ResData p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : ∃ g : ℕ → Ren,
    (∀ d, ∀ᶠ n in atTop, variableMap₂ (g n) (form p ι d) = form p ι' d) ∧ ∀ γ, IsBoundedBorelProfile p γ → ∀ d, d ≠ 0 →
      Tendsto (fun n => g n • (bands W ι).F γ d) atTop (𝓝 ((bands W ι').F γ d)) := by
  choose g hg neg using fun n =>
    exists_carry (W := W) ι (unif_coord two_le (Fin.valEmbedding.trans ι')) (block_names_is_coord ι' (two_le (p := p)) n)
  have carry : ∀ n d, InInitialSpan p n d → variableMap₂ (g n) (form p ι d) = form p ι' d := fun n d hd =>
    (hg n d hd).trans (form_eq_sum hd).symm
  refine ⟨g, fun d => (eventually_inInitialSpan d).mono fun n => carry n d, fun γ hγ => ?_⟩
  refine ((bands W ι).cone₂ (bands W ι') (fibCone_tendsto g) 1 0 (fun d hd => ?_) (fun φ hφ _ => ?_) hγ).1
  · have h₀ : d ≠ 0 := fun h => hd (by simp [h, InInitialSpan])
    refine tendsto_const_nhds.congr' ((eventually_inInitialSpan d).mono fun n hn => ?_)
    exact (bands_F_one h₀).trans (by simp only [bands_F_one h₀, smul_varFiltration _ (loc_form d), carry n d hn])
  · refine tendsto_const_nhds.congr' ((eventually_within hφ).mono fun n hn => ?_)
    refine (bands_H_one hφ.1 hn).trans ?_
    have : variableMap₂ (g n) (forms ι (hyp (Finset.range n) φ)) = forms ι' (hyp (Finset.range n) φ) :=
      funext fun ω => funext fun d => congrFun (carry n d.1 d.2.1) ω
    simp only [bands_H_one hφ.1 hn, smul_hypPt, this, neg]
    exact congrArg (_ ⊞₂ ·) (one_smul _ _).symm

omit hγ in
theorem bands_m (W : ResData p) [W.IsDense] (ι ι' : ℕ ↪ ℕ) : (bands W ι).m = (bands W ι').m := by
  obtain ⟨g, -, lim⟩ := exists_tendsto W ι ι'
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine Measure.ext fun I hI => ?_
  have prof := (isBoundedBorelProfile_one (p := p)).indicator hI
  have same := (continuous_coneInner.tendsto _).comp ((lim _ prof _ h₀).prodMk_nhds (lim 1 isBoundedBorelProfile_one _ h₀))
  have mass : ∀ ι, ip ((bands W ι).F (I.indicator 1) (e p 0)) ((bands W ι).F 1 (e p 0)) = (bands W ι).m.real I :=
    fun ι => by
      rw [Bands.inner_lineBand_lineBand _ prof isBoundedBorelProfile_one h₀, ← integral_indicator_one hI]
      refine integral_congr_ae (.of_forall fun μ => ?_)
      by_cases h : μ ∈ I <;> simp [h]
  simp only [Function.comp_def, inner_smul_invariant, mass] at same
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1
    (tendsto_nhds_unique tendsto_const_nhds same)

theorem bands_link (ι ι' : ℕ ↪ ℕ) {d : Vec p} (hd : d ≠ 0) :
    (bands W ι').F γ d = readOn (form p ι (e p 0)) ((bands W ι).F γ (e p 0)) (form p ι' d) := by
  have h₀ : e p 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have fix := fix_bands (W := W) (ι := ι) hγ h₀
  obtain ⟨h, rfl⟩ := exists_finitaryGL_apply_basis_eq hd
  obtain ⟨g, carry, lim⟩ := exists_tendsto W ι ι'
  rw [← ren_smul_bands_F hγ h h₀, ← variableMap_rename_form, ← (readOn_eqv (unif_form h₀) fix).1 _ _ (unif_form h₀)]
  refine congrArg _ (tendsto_nhds_unique (lim γ hγ _ h₀) (tendsto_const_nhds.congr' ?_))
  filter_upwards [carry (e p 0)] with n hn
  rw [← hn, readOn_spec fix]
end FormMemberDigits

end AbcFoundations.JetTheory
