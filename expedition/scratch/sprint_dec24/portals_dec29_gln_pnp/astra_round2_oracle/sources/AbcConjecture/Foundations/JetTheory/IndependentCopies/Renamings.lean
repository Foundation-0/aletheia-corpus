module

public import AbcConjecture.Foundations.JetTheory.Variables

@[expose] public section

noncomputable section
namespace AbcFoundations.JetTheory.FreshCopies

variable {Γ Δ : Type}

theorem fine_iff {I : Finset Name} {ω ω' : NameSampleSpace} : fine I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem off_iff {I : Finset Name} {ω ω' : NameSampleSpace} : off I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem renaming_iff {g : Equiv.Perm NameSampleSpace} {I : Finset Name} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, fine_iff, off_iff]

theorem varMove_mul_eq_comp (g h : Ren) (Z : NameSampleSpace → Γ) : variableMap₂ (g * h) Z = variableMap₂ g (variableMap₂ h Z) := rfl

theorem variableMap_one (Z : NameSampleSpace → Γ) : variableMap₂ 1 Z = Z := rfl

theorem varMove_inv_varMove (g : Ren) (Z : NameSampleSpace → Γ) : variableMap₂ g⁻¹ (variableMap₂ g Z) = Z := by
  rw [← varMove_mul_eq_comp, inv_mul_cancel, variableMap_one]

theorem renameVar_pair (g : Ren) (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : variableMap₂ g (pair Z Z') = pair (variableMap₂ g Z) (variableMap₂ g Z') := rfl

theorem varMove_eq_of_funOf {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (hZ : FunOf Z Z') {g : Ren} (hg : variableMap₂ g Z' = Z') :
    variableMap₂ g Z = Z := funext fun ω => hZ _ _ (congrFun hg ω)

theorem funOf_coordinateRestriction₂ {Z : NameSampleSpace → Γ} {I : Finset Name} (hZ : DependsOn Z (I : Set Name)) : FunOf Z (CoordinateRestriction₂ I) :=
  fun _ _ h => hZ fun n hn => congrFun h ⟨n, hn⟩

theorem coordinateRestriction_dependsOn (I : Finset Name) : DependsOn (CoordinateRestriction₂ I) (I : Set Name) :=
  fun _ _ h => funext fun n => h n.1 n.2

theorem dependsOn_of_funOf {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (hZ : FunOf Z Z') {I : Set Name} (h : DependsOn Z' I) :
    DependsOn Z I := fun _ _ e => hZ _ _ (h e)

theorem dependsOn_pair {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {I I' : Finset Name} (h : DependsOn Z (I : Set Name))
    (h' : DependsOn Z' (I' : Set Name)) : DependsOn (pair Z Z') ((I ∪ I' : Finset Name) : Set Name) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [Finset.mem_coe.1 hn]))
    (h' fun n hn => e n (by simp [Finset.mem_coe.1 hn]))

theorem commute_of_disjoint {g h : Ren} {I I' : Finset Name} (hg : Renaming g.1 I) (hh : Renaming h.1 I')
    (hd : Disjoint I I') : g * h = h * g := by
  obtain ⟨g₁, g₂⟩ := renaming_iff.1 hg
  obtain ⟨h₁, h₂⟩ := renaming_iff.1 hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  change g.1 (h.1 ω) n = h.1 (g.1 ω) n
  by_cases hn : n ∈ I
  · rw [h₁ _ n (Finset.disjoint_left.1 hd hn)]
    exact g₂ _ _ (fun m hm => h₁ _ m (Finset.disjoint_left.1 hd hm)) n hn
  · rw [g₁ _ n hn]
    by_cases hn' : n ∈ I'
    · exact (h₂ _ _ (fun m hm => g₁ _ m (Finset.disjoint_right.1 hd hm)) n hn').symm
    · rw [h₁ _ n hn', h₁ _ n hn', g₁ _ n hn]

def ActsOff (Y Y' : Var Name) (g : Ren) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')

theorem actsOff_iff {I : Finset Name} {g : Ren} :
    ActsOff (fine I) (off I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [ActsOff, fine_iff, off_iff]
  constructor
  · rintro ⟨k₁, k₂⟩
    obtain ⟨J, hJ⟩ := g.2
    obtain ⟨g₁, g₂⟩ := renaming_iff.1 hJ
    refine ⟨J \ I, renaming_iff.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hI : n ∈ I
      · exact k₁ ω n hI
      · exact g₁ ω n fun hJ' => hn (Finset.mem_sdiff.2 ⟨hJ', hI⟩)
    · obtain ⟨hnJ, hnI⟩ := Finset.mem_sdiff.1 hn
      let ω₁ : NameSampleSpace := fun m => if m ∈ I then ω' m else ω m
      have e₁ : g.1 ω n = g.1 ω₁ n := k₂ ω ω₁ (fun m hm => by simp [ω₁, hm]) n hnI
      have e₂ : g.1 ω₁ n = g.1 ω' n := g₂ ω₁ ω' (fun m hm => by
        by_cases hI : m ∈ I
        · simp [ω₁, hI]
        · simpa [ω₁, hI] using e m (Finset.mem_sdiff.2 ⟨hm, hI⟩)) n hnJ
      exact e₁.trans e₂
  · rintro ⟨I', hI', hd⟩
    obtain ⟨g₁, g₂⟩ := renaming_iff.1 hI'
    refine ⟨fun ω n hn => g₁ ω n (Finset.disjoint_left.1 hd hn), fun ω ω' e n hn => ?_⟩
    by_cases hn' : n ∈ I'
    · exact g₂ ω ω' (fun m hm => e m (Finset.disjoint_right.1 hd hm)) n hn'
    · rw [g₁ ω n hn', g₁ ω' n hn', e n hn]

theorem actsOff_move {Y Y' : Var Name} (k g : Ren) :
    ActsOff (Y.move k.1) (Y'.move k.1) g ↔ ActsOff Y Y' (k⁻¹ * g * k) := by
  constructor
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => k₂ (k.1 ω) (k.1 ω') ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 ω))) (k.1.symm (k.1 ω)) := k₁ (k.1 ω)
      rwa [Equiv.symm_apply_apply] at this
    · change Y' (k.1.symm (k.1 ω)) (k.1.symm (k.1 ω'))
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm ω) := k₁ (k.1.symm ω)
      rwa [Equiv.apply_symm_apply] at this
    · have : Y' (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm (g.1 (k.1 (k.1.symm ω')))) := k₂ _ _ e
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

theorem renaming_conj {σ g : Ren} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = sampleSpacePerm τ) {I' I'' : Finset Name}
    (hI : ∀ n, n ∈ I'' ↔ nameMap τ n ∈ I') (hg : Renaming g.1 I') : Renaming (σ⁻¹ * g * σ).1 I'' := by
  obtain ⟨g₁, g₂⟩ := renaming_iff.1 hg
  have val : ∀ ω n, (σ⁻¹ * g * σ).1 ω n = g.1 (sampleSpacePerm τ ω) (nameMap τ n) := fun ω n => by
    change σ.1.symm (g.1 (σ.1 ω)) n = _
    rw [hσ]; rfl
  refine renaming_iff.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩
  · rw [val, g₁ _ _ (mt (hI n).2 hn)]
    exact congrFun ((sampleSpacePerm τ).symm_apply_apply ω) n
  · rw [val, val]
    refine g₂ _ _ (fun m hm => e (m.1, (τ m.1).symm m.2) ((hI _).2 ?_)) _ ((hI n).1 hn)
    have back : nameMap τ (m.1, (τ m.1).symm m.2) = m := Prod.ext rfl ((τ m.1).apply_symm_apply m.2)
    exact back.symm ▸ hm

theorem exchange_conj_renaming {σ g : Ren} {J J' : Finset Name} (hσ : ExchangesNames σ J J') {I' : Finset Name} (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hτ, inv, im, out⟩ := hσ
  have mem : ∀ n, n ∈ I'.image (nameMap τ) ↔ nameMap τ n ∈ I' := fun n => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨m, hm, e⟩ => by rwa [← e, inv], fun h => ⟨_, h, inv n⟩⟩
  refine ⟨_, renaming_conj hτ mem hg, fun hd => ?_, fun A hA hd => ?_⟩
  · refine Finset.disjoint_left.2 fun n hn hJ => Finset.disjoint_left.1 hd ((mem n).1 hn) ?_
    exact im ▸ Finset.mem_image_of_mem _ hJ
  · refine Finset.disjoint_left.2 fun n hn hn' => Finset.disjoint_left.1 hd hn ?_
    have hJ := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hn)
    exact out n hJ.1 hJ.2 ▸ (mem n).1 hn'

end AbcFoundations.JetTheory.FreshCopies
