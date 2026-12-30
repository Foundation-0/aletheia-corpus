module
public import AbcConjecture.Foundations.WittJets.ExactJets.Gradings
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory FiniteLengthSystem
variable {p m : ℕ} [Fact p.Prime] {Ω M : FiniteLengthSystem.{0} (Kb p)} (φ : Ω.toPP.Hom M.toPP)
  (h : ∀ A : Ω.Sub Unit, lg (M := M) (φ.app Unit A) = lg A)

theorem norm_mapFiltration₃ (x : Ω.F) : nrm (mapFiltration₂ φ h x) = nrm x := by
  rw [nrm, ← FiniteLengthSystem.mapFiltration_zero₂ φ h, (isometry_mapFiltration₂ φ h).dist_eq, nrm]

theorem normal_mapFiltration_iff {x : Ω.F} : Normal (mapFiltration₂ φ h x) ↔ Normal x := by
  rw [Normal, Normal, FiniteLengthSystem.law_mapFiltration, norm_mapFiltration₃]

theorem Cone.mapFiltration₃ {gen : Set Ω.F} {gen' : Set M.F} (e : ∀ y ∈ gen, mapFiltration₂ φ h y ∈ gen') {y : Ω.F} (hy : Cone gen y) :
    Cone gen' (mapFiltration₂ φ h y) := by
  induction hy with
  | gen hy => exact .gen (e _ hy)
  | zero => rw [FiniteLengthSystem.mapFiltration_zero₂]; exact .zero
  | box _ _ a b => rw [FiniteLengthSystem.mapFiltration_box]; exact .box a b
  | smul c _ a => rw [FiniteLengthSystem.mapFiltration_smul₂]; exact .smul c a

theorem mapF_labelsAtZeroOneInfty (a b c : Ω.F) :
    (fun v => mapFiltration₂ φ h (labelsAtZeroOneInfty a b c v)) = labelsAtZeroOneInfty (mapFiltration₂ φ h a) (mapFiltration₂ φ h b) (mapFiltration₂ φ h c) := by
  funext v
  simp only [labelsAtZeroOneInfty, apply_ite (mapFiltration₂ φ h)]

theorem curve_eq_of_mapFiltration {N : Finset (OnePoint (Kb p))} {z z' : OnePoint (Kb p) → Ω.F}
    (e : hC p N (fun v => mapFiltration₂ φ h (z v)) = hC p N fun v => mapFiltration₂ φ h (z' v)) : hC p N z = hC p N z' :=
  HarderNarasimhan.CurveFiltration.ext_fib _ _ fun s => (isometry_mapFiltration₂ φ h).injective <| by
    rw [hC_fib, hC_fib, ← hInf_hom, ← hInf_hom, ← hC_fib, ← hC_fib, e]

omit [Fact p.Prime] in
theorem isAdmissibleModule_span_of_finite {s : Set (AA p m)} (hs : s.Finite) : IsAdmissibleModule (Submodule.span _ s : Sm p m) :=
  .inl (Submodule.fg_span hs)

omit [Fact p.Prime] in
theorem isAdmissibleModule_phiM (g : FinitaryGLZModPow p m) (s : ZMod (p ^ (m + 1))) : IsAdmissibleModule (slopeSubmodule g s) := isAdmissibleModule_span_of_finite (Set.toFinite _)

variable {κ : ℝ} {ζ₀ : Sm p m → Ω.F} {ζ : Sm p m → M.F} (e : ∀ N, IsAdmissibleModule N → mapFiltration₂ φ h (ζ₀ N) = ζ N)
include e

theorem ExactModuleModularLaw.pull (mass : Ω.mass = M.mass) (z : ExactModuleModularLaw m κ ζ) : ExactModuleModularLaw m κ ζ₀ where
  mass := mass.trans z.mass
  pos := z.pos
  bot := (isometry_mapFiltration₂ φ h).injective (by rw [e _ (.inl Submodule.fg_bot), z.bot, FiniteLengthSystem.mapFiltration_zero₂])
  top := (isometry_mapFiltration₂ φ h).injective (by rw [e _ (.inr cof_top), z.top, FiniteLengthSystem.mapFiltration_zero₂])
  mod N N' a b := (isometry_mapFiltration₂ φ h).injective <| by
    rw [FiniteLengthSystem.mapFiltration_box, FiniteLengthSystem.mapFiltration_box, e _ a, e _ b, e _ (a.sup b), e _ (a.inf b), z.mod N N' a b]
  gram_fg_fg N N' a b := by rw [← FiniteLengthSystem.inner_mapFiltration₃ φ h, e _ (.inl a), e _ (.inl b), z.gram_fg_fg N N' a b]
  gram_fg_cofinite N N' a b := by rw [← FiniteLengthSystem.inner_mapFiltration₃ φ h, e _ (.inl a), e _ (.inr b), z.gram_fg_cofinite N N' a b]
  gram_cc N N' a b := by rw [← FiniteLengthSystem.inner_mapFiltration₃ φ h, e _ (.inr a), e _ (.inr b), z.gram_cc N N' a b]

theorem cone_pull (g : FinitaryGLZModPow p m) {y : Ω.F} (hy : Cone (ζ₀ '' {N | Split g N}) y) :
    Cone (ζ '' {N | Split g N}) (mapFiltration₂ φ h y) :=
  hy.mapFiltration₃ φ h (by rintro _ ⟨N, hN, rfl⟩; exact ⟨N, hN, (e N hN.adms).symm⟩)

theorem ExactModuleLaws.pull (mass : Ω.mass = M.mass) (z : ExactModuleLaws m κ ζ) : ExactModuleLaws m κ ζ₀ where
  toExactModuleModularLaw := z.toExactModuleModularLaw.pull φ h e mass
  flat g :=
    { zero := .zero
      smul := fun a _ hx => .smul a hx
      box := fun _ hx _ hy => .box hx hy
      add := fun x hx y hy w hw => by
        rw [← FiniteLengthSystem.inner_mapFiltration₃ φ h, ← FiniteLengthSystem.inner_mapFiltration₃ φ h w x, ← FiniteLengthSystem.inner_mapFiltration₃ φ h w y, FiniteLengthSystem.mapFiltration_box]
        exact (z.flat g).add _ (cone_pull φ h e g hx) _ (cone_pull φ h e g hy) _ (cone_pull φ h e g hw) }
  normal g y hy := (normal_mapFiltration_iff φ h).1 (z.normal g _ (cone_pull φ h e g hy))
  base g := by
    refine curve_eq_of_mapFiltration φ h ?_
    rw [mapF_labelsAtZeroOneInfty, mapF_labelsAtZeroOneInfty, e _ (isAdmissibleModule_phiM g 0), e _ (isAdmissibleModule_phiM g 1), e _ (isAdmissibleModule_span_of_finite (Set.finite_singleton _)),
      e _ (isAdmissibleModule_span_of_finite (Set.finite_singleton _)), e _ (isAdmissibleModule_span_of_finite (Set.finite_singleton _))]
    exact z.base g
  base_fib g s := by
    refine (isometry_mapFiltration₂ φ h).injective ?_
    rw [← hInf_hom, mapF_labelsAtZeroOneInfty, FiniteLengthSystem.mapFiltration_box, e _ (isAdmissibleModule_phiM g _), e _ (isAdmissibleModule_phiM g _),
      e _ (isAdmissibleModule_span_of_finite (Set.finite_singleton _)), e _ (isAdmissibleModule_span_of_finite (Set.finite_singleton _)),
      e _ (isAdmissibleModule_span_of_finite (Set.toFinite _))]
    exact z.base_fib g s

end AbcFoundations.WittJets
