/- Reading edition
Lifts MatrixDimInvariant families vanishing on an orbit to group actions on generated
submodels, and realizes a mass-one FiltrationProfile as a TransportedFamily.
-/

module

public import P.PrimeCoordinates.W.WeightedFamilyTransportAndLineNorms
public import P.Auxiliary.D.DimensionPreservingMapsAndGenerators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationProfiles
open MetricCone CompleteCATZeroSpace FiniteRankModel

section GroupAction2
variable {K : Type} [Field K] {N : FiniteRankModel.{0} K} {Γ T : Type}

def matrixSteps {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) : N.Sub κ :=
  ⨆ i, SubmoduleModel.Sub.mapVector (fun k => t k i) ((x i).step (α i))

theorem app_matrixSteps_of_hom {N' : FiniteRankModel.{0} K} (φ : N.toSubmoduleModel.Hom N'.toSubmoduleModel)
    (h : ∀ A : N.Sub Unit, relativeDimension (M := N') (φ.app Unit A) = relativeDimension A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (matrixSteps t x α) = matrixSteps t (fun i => mapFiltration φ h (x i)) α := by
  simp only [matrixSteps, app_iSup_finite, φ.app_vectorImage, mapFiltration_step]

def MatrixDimInvariant (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    relativeDimension (matrixSteps t (fun i => x (σ g (a i))) α) = relativeDimension (matrixSteps t (fun i => x (a i)) α)

theorem exists_hom_of_matrixDimInvariant {x : T → N.F} {σ : Γ → T → T} (inv : MatrixDimInvariant x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι], N.approxClosure (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toSubmoduleModel.Hom N.toSubmoduleModel, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), relativeDimension (M := N) (ψ.app ι A) = relativeDimension A := by
  let r : Option (T × ℝ) → T × ℝ := fun q => q.getD (o, 0)
  have range : (Set.range fun q => (x (r q).1).step (r q).2) = Set.range fun q : T × ℝ => (x q.1).step q.2 :=
    Function.Surjective.range_comp (f := r) (fun q => ⟨some q, rfl⟩) fun q : T × ℝ => (x q.1).step q.2
  obtain ⟨ψ, hψ, hlg⟩ := exists_hom_of_generators N N (fun q => (x (r q).1).step (r q).2) (fun q => (x (σ g (r q).1)).step (r q).2)
    (by simp [r, ho, Filtration2.zero_step]) (by simp [r, hσ, Filtration2.zero_step]) (fun ι _ => by rw [range, gen])
    fun a t => (inv g t (fun i => (r (a i)).1) fun i => (r (a i)).2).symm
  exact ⟨ψ, fun τ α => hψ (some (τ, α)), hlg⟩

theorem exists_action_of_matrixDimInvariant [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : MatrixDimInvariant x σ) {o : T} (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : FiniteRankModel.{0} K) (φ : M₀.toSubmoduleModel.Hom N.toSubmoduleModel)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), relativeDimension (M := N) (φ.app ι S) = relativeDimension S) (a : GroupAction2 Γ M₀) (x₀ : T → M₀.F),
      M₀.mass2 = N.mass2 ∧ (∀ τ, mapFiltration φ (hφ Unit) (x₀ τ) = x τ) ∧ ∀ g τ, a.toFiltration3 g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hφ := fun (ι : Type) [Fintype ι] => N.dim_closureInclusion 𝒰 (ι := ι)
  choose x₀ hx₀ using fun τ => exists_mapFiltration_of_steps_in_range (N.closureInclusion 𝒰) (hφ Unit) (y := x τ) fun α =>
    (N.mem_range_closureInclusion_iff 𝒰).2 (N.generated_mem_approxClosure2 𝒰 (.gen ⟨(τ, α), rfl⟩))
  have gen : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).approxClosure (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ => approxClosure_eq_univ_of_lifts <| by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, by rw [← mapFiltration_step _ (hφ Unit), hx₀]⟩
  have inv₀ : MatrixDimInvariant x₀ σ := fun g ι κ _ _ t a α => by
    rw [← hφ, ← hφ, app_matrixSteps_of_hom _ (hφ Unit), app_matrixSteps_of_hom _ (hφ Unit)]
    simpa only [hx₀] using inv g t a α
  have zero : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (mapFiltration_isometry _ (hφ Unit)).injective (by rw [hx₀, ho, FiniteRankModel.mapFiltration_zero])
  choose ψ hψ hlg using exists_hom_of_matrixDimInvariant inv₀ (by simpa only [one] using zero 1) zero gen
  refine ⟨N.gen 𝒰, N.closureInclusion 𝒰, hφ, ⟨⟨ψ, fun ι _ S => ?_, fun g h ι _ S => ?_⟩, hlg⟩, x₀, rfl, hx₀,
    fun g τ => Filtration2.ext (funext (hψ g τ))⟩
  · refine app_eq_of_approxClosure_eq_univ (ψ 1) (ψ := .id2 _) (gen ι) (hlg 1 ι) (fun _ => rfl) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [hψ, one, SubmoduleModel.Hom.id_app2]
  · refine app_eq_of_approxClosure_eq_univ (ψ (g * h)) (ψ := (ψ g).comp (ψ h)) (gen ι) (hlg _ ι)
      (fun A => by rw [SubmoduleModel.Hom.comp_app2, hlg, hlg]) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [SubmoduleModel.Hom.comp_app2, hψ, hψ, hψ, mul]
end GroupAction2

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := CoordSpace p ⊕ {φ : CoordDual p // IsAdmissibleForm p φ}

theorem admissible_comp_finitary_inv (g : finitaryGL p) {φ : CoordDual p} (h : IsAdmissibleForm p φ) : IsAdmissibleForm p (φ ∘ₗ g.1.symm.toLinearMap) := by
  refine ⟨fun e => h.1 (LinearMap.ext fun d => ?_), (h.2.and g.2).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun e (g.1 d)
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, g.1.symm_apply_eq.2 hn.2.symm, hn.1]
theorem admissible_smul_iff {c : ZMod p} (hc : c ≠ 0) {φ : CoordDual p} : IsAdmissibleForm p (c • φ) ↔ IsAdmissibleForm p φ := by
  simp only [IsAdmissibleForm, ne_eq, smul_eq_zero, hc, false_or, LinearMap.smul_apply]
theorem admissible_coordForm (i : ℕ) : IsAdmissibleForm p (coordForm2 p i) := by
  refine ⟨fun h => ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩
  · simpa [coordForm2, e] using LinearMap.congr_fun h (e p i)
  · simp [coordForm2, e, hn.ne]
theorem admissible_coordForm_zero_add_one : IsAdmissibleForm p (coordForm2 p 0 + coordForm2 p 1) := by
  refine ⟨fun h => ?_, ((admissible_coordForm (p := p) 0).2.and (admissible_coordForm (p := p) 1).2).mono fun n hn => ?_⟩
  · simpa [coordForm2, e] using LinearMap.congr_fun h (e p 0)
  · rw [LinearMap.add_apply, hn.1, hn.2, add_zero]

def Tag.move (g : finitaryGL p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, admissible_comp_finitary_inv g φ.2⟩

structure FiltrationProfile {N : FiniteRankModel.{0} (PrimeFieldClosure p)} (F : CoordSpace p → N.F) (H : CoordDual p → N.F) : Prop where
  embed_base_eq_zero : F 0 = 0
  inv : MatrixDimInvariant (Sum.elim F fun φ => H φ.1) Tag.move
  F_smul_invariant : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul_invariant : ∀ (c : ZMod p) φ, c ≠ 0 → IsAdmissibleForm p φ → H (c • φ) = H φ
  mean : (F (e p 0)).firstMoment = 0
  isOpposite_base : Filtration2.IsOpposite (F (e p 0)) (H (coordForm2 p 0))
  inner_zero_left3 : pairing2 (F (e p 0)) (F (e p 1)) = 0
  inner_zero_middle : pairing2 (F (e p 0)) (H (coordForm2 p 1)) = 0
  inner_zero_right3 : pairing2 (H (coordForm2 p 0)) (H (coordForm2 p 1)) = 0
  F_add_box_eq : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  G_add_box_eq : H (coordForm2 p 0 + coordForm2 p 1) ⊞₂ H (coordForm2 p 1) = H (coordForm2 p 0) ⊞₂ H (coordForm2 p 1)

open Classical in
theorem FiltrationProfile.nonempty_profile_realization {N : FiniteRankModel.{0} (PrimeFieldClosure p)} (hN : N.mass2 = 1) {F : CoordSpace p → N.F} {H : CoordDual p → N.F}
    (h : FiltrationProfile F H) : ∃ Z : TransportedFamily p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, IsAdmissibleForm p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, ι, hι, a, x₀, mass, hx, move⟩ := exists_action_of_matrixDimInvariant (σ := Tag.move) (by rintro (d | φ) <;> rfl)
    (by rintro g g' (d | φ) <;> rfl) h.inv (o := .inl 0) fun g => by simpa [Tag.move] using h.embed_base_eq_zero
  let H₀ : CoordDual p → M₀.F := fun φ => if hφ : IsAdmissibleForm p φ then x₀ (.inr ⟨φ, hφ⟩) else 0
  have hInrEq : ∀ {φ} (hφ : IsAdmissibleForm p φ), H₀ φ = x₀ (.inr ⟨φ, hφ⟩) := fun hφ => dite_eq_left hφ
  have hF : ∀ d, mapFiltration ι (hι Unit) (x₀ (.inl d)) = F d := fun d => hx _
  have hH : ∀ {φ}, IsAdmissibleForm p φ → mapFiltration ι (hι Unit) (H₀ φ) = H φ := fun hφ => by rw [hInrEq hφ, hx]; rfl
  have inj := (mapFiltration_isometry ι (hι Unit)).injective
  have e₀ := admissible_coordForm (p := p) 0
  have e₁ := admissible_coordForm (p := p) 1
  let X : EquivariantFiltrationPair a :=
    { F := fun d => x₀ (.inl d)
      H := H₀
      F_equivariant := fun g d _ => move g _
      G_equivariant := fun g φ hφ => by rw [hInrEq hφ, hInrEq (admissible_comp_finitary_inv g hφ), move]; rfl
      F_smul_invariant := fun c d hc => inj (by rw [hF, hF, h.F_smul_invariant c d hc])
      H_smul_invariant := fun c φ hc => by
        by_cases hφ : IsAdmissibleForm p φ
        · exact inj (by rw [hH hφ, hH ((admissible_smul_iff hc).2 hφ), h.H_smul_invariant c φ hc hφ])
        · simp only [H₀, admissible_smul_iff hc, hφ, dite_false]
      mean := by rw [← FiniteRankModel.firstMoment_mapFiltration ι (hι Unit), hF, h.mean]
      isOpposite_base := by rw [← isOpposite_mapFiltration_iff ι (hι Unit), hF, hH e₀]; exact h.isOpposite_base
      inner_zero_left3 := by rw [← FiniteRankModel.gram_mapFiltration ι (hι Unit), hF, hF, h.inner_zero_left3]
      inner_zero_middle := by rw [← FiniteRankModel.gram_mapFiltration ι (hι Unit), hF, hH e₁, h.inner_zero_middle]
      inner_zero_right3 := by rw [← FiniteRankModel.gram_mapFiltration ι (hι Unit), hH e₀, hH e₁, h.inner_zero_right3]
      F_add_box_eq := inj (by simp only [FiniteRankModel.mapFiltration_add, hF, h.F_add_box_eq])
      G_add_box_eq := inj (by simp only [FiniteRankModel.mapFiltration_add, hH e₀, hH e₁, hH admissible_coordForm_zero_add_one, h.G_add_box_eq]) }
  obtain ⟨B⟩ := AuxiliaryTheory.PrimeCoordinates.nonempty_profile_realization (mass.trans hN) X
  let Z : TransportedFamily p N := ⟨M₀, mass.trans hN, a, X, B, ι, hι⟩
  exact ⟨Z, fun d hd => (Z.F_one_eq hd).trans (hF d), fun φ hφ => (Z.H_one_eq hφ).trans (hH hφ)⟩

end AuxiliaryTheory.PrimeCoordinates.FiltrationProfiles
