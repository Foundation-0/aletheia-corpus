module

public import AbcConjecture.Foundations.JetTheory.LevelInduction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.WindowStep
open HCone Hadamard
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem exists_split (φ : Γ →+ Δ) (hφ : Function.Surjective φ) : ∃ (s : Δ → Γ) (ψ : Γ → φ.ker),
    (∀ x, s (φ x) + ψ x = x) ∧ (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have ker : ∀ k : φ.ker, φ k = 0 := fun k => k.2
  refine ⟨s, fun x => ⟨x - s (φ x), by simp [hs _]⟩, fun x => by simp, fun x k => Subtype.ext ?_,
    fun x y e => ?_, fun ⟨k, a⟩ => ⟨k + s a, ?_⟩⟩
  · simp only [map_add, ker, add_zero, AddSubgroup.coe_add]
    abel
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact sub_left_injective ((congrArg Subtype.val e₁).trans (congrArg (y - s ·) e₂.symm))
  · simp [ker, hs _]

variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : NameSampleSpace → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem indep_parts (hE : Unif E) {ψ : Γ → Θ} {φ : Γ → Δ} (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : NameSampleSpace → Λ} (h : Indep Z E) : Unif (ψ ∘ E) ∧ Indep (ψ ∘ E) (pair Z (φ ∘ E)) := by
  have parts : Unif (pair (ψ ∘ E) (φ ∘ E)) := hE.comp (balanced_equiv (Equiv.ofBijective _ bij))
  exact ⟨parts.fst, ((h.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e).assoc parts.indep).2⟩

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [W.IsDense]
theorem proj_varFiltration_comp {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ} (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (onto : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y) (hE : Unif (pair E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : Fix (χ ∘ E') y) : prZ E (c • FZ W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      prZ (φ ∘ E) (c • FZ W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  classical
  obtain ⟨s, ψ, -, add, bij⟩ := exists_split φ hφ
  obtain ⟨s', ψ', sum, -, bij'⟩ := exists_split χ hχ
  let μ' : χ.ker →+ φ.ker := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x => maps x x.2
  have onto' : Function.Surjective μ' := fun y =>
    let ⟨x, hx, e⟩ := onto y y.2
    ⟨⟨x, hx⟩, Subtype.ext e⟩
  obtain ⟨u', ind'⟩ := indep_parts hE.snd bij' hE.indep
  have high : Indep (fun ω => ψ (E ω + μ (E' ω))) (pair E (χ ∘ E')) := by
    convert ((ind'.mono (fun _ _ e => congrArg μ' e) fun _ _ e => e).shear (u'.comp (balanced_hom μ' onto'))
      fun a => Equiv.addRight (ψ (a.1 + μ (s' a.2)))).2 using 2 with ω
    conv_lhs => rw [← sum (E' ω), map_add, ← add_assoc]
    exact add _ (μ' (ψ' (E' ω)))
  have low : FunOf (fun ω => φ (E ω + μ (E' ω))) (pair (χ ∘ E') (φ ∘ E)) := fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have := maps (E' ω - E' ω') (by rw [map_sub]; exact sub_eq_zero.2 e₁)
    rw [map_sub, map_sub, sub_eq_zero] at this
    simp only [map_add, this]
    exact congrArg (· + _) e₂
  have less : FunOf (pair (χ ∘ E') (φ ∘ E)) (pair E (χ ∘ E')) := fun _ _ e =>
    congrArg (fun a => (a.2, φ a.1)) e
  have split : FZ W (fun ω => E ω + μ (E' ω)) =
      FZ W (fun ω => ψ (E ω + μ (E' ω))) ⊞₂ FZ W fun ω => φ (E ω + μ (E' ω)) := by
    rw [← (varFiltration_pair (high.mono (fun _ _ e => e) fun _ _ e => low _ _ (less _ _ e))).1]
    exact varFiltration_congr (fun _ _ e => bij.1 e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e
  have ind := (indep_parts hE.fst bij (hE.indep.symm.mono (fun _ _ e => congrArg χ e) fun _ _ e => e)).2
  have fixF := (cone_fix _).1.smul c _ ((fix_varFiltration (W := W) (ind.2.1.funOf low)).mono low)
  have fixy : Fix (pair (χ ∘ E') (φ ∘ E)) y := hy.mono fun _ _ e => congrArg Prod.fst e
  have fix := (cone_fix _).1.box _ fixF _ fixy
  have inN := (inInvariantPolarCone_variableFiltration (W := W) high.1).smul c
  have fix' := (cone_fix _).1.smul c _ (fix_varFiltration (W := W) high.1)
  have zero : InInvariantPolarCone (0 : W.M.F) := fun u _ => (coneInner_zero_left u).le
  have drop := proj_pair_box_left (Z := φ ∘ E) ind (fun _ _ e => congrArg Prod.snd e) zero (cone_fix _).1.zero fix
  rw [zero_box, zero_box] at drop
  rw [split, smul_box, ← (N_cancel_var high inN fix' (Fix.mono fixF less) (fixy.mono less)).2,
    proj_box_eq_of_indep high (fun _ _ e => congrArg Prod.fst e) inN fix' (Fix.mono fix less), ← drop]
  exact proj_congr_of_funOf (fun _ _ e => bij.1 e) (fun _ _ e => congrArg (fun x => (ψ x, φ x)) e) _

theorem meet_comp {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (NameSampleSpace → Δ) → W.M.F} (hy : Eqv y) (c : ℝ≥0)
    (hE : Unif E) : meet W c (fun E => y (φ ∘ E)) E = meet W c y (φ ∘ E) := by
  obtain ⟨E', hE', ind⟩ := exists_indep Γ hE.1
  have bal := balanced_hom φ hφ
  have u : Unif (pair E E') := unif_pair_iff.2 ⟨hE, hE', ind.symm⟩
  have u' : Unif (pair (φ ∘ E) (φ ∘ E')) := unif_pair_iff.2 ⟨hE.comp bal, hE'.comp bal,
    ind.symm.mono (fun _ _ e => congrArg φ e) fun _ _ e => congrArg φ e⟩
  have := proj_varFiltration_comp (μ := AddMonoidHom.id Γ) hφ hφ (fun _ e => e) (fun y e => ⟨y, e, rfl⟩) u c (hy.fix u'.snd)
  rw [meet_eq (hy.comp bal) c u, meet_eq hy c u', box_comm, box_comm (y _)]
  simpa only [AddMonoidHom.id_apply, map_add, Function.comp_apply] using this

end AbcFoundations.JetTheory.WindowStep
