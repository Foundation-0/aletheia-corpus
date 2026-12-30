module

public import AbcConjecture.Foundations.JetTheory.BandUniqueness
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.GradedPoints
open HCone Hadamard FiniteLengthSystem

section Act
variable {K : Type} [Field K] {N : FiniteLengthSystem.{0} K} {Γ T : Type}

def stepSum {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) : N.Sub κ :=
  ⨆ i, PP.Sub.col (fun k => t k i) ((x i).step (α i))

theorem app_stepSum {N' : FiniteLengthSystem.{0} K} (φ : N.toPP.Hom N'.toPP)
    (h : ∀ A : N.Sub Unit, lg (M := N') (φ.app Unit A) = lg A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (stepSum t x α) = stepSum t (fun i => mapFiltration₂ φ h (x i)) α := by
  simp only [stepSum, hom_iSup, φ.app_col, mapFiltration_step]

def ValueInv (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    lg (stepSum t (fun i => x (σ g (a i))) α) = lg (stepSum t (fun i => x (a i)) α)

theorem exists_hom_tags {x : T → N.F} {σ : Γ → T → T} (inv : ValueInv x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι], N.WordClosure (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toPP.Hom N.toPP, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), lg (M := N) (ψ.app ι A) = lg A := by
  let r : Option (T × ℝ) → T × ℝ := fun q => q.getD (o, 0)
  have range : (Set.range fun q => (x (r q).1).step (r q).2) = Set.range fun q : T × ℝ => (x q.1).step q.2 :=
    Function.Surjective.range_comp (f := r) (fun q => ⟨some q, rfl⟩) fun q : T × ℝ => (x q.1).step q.2
  obtain ⟨ψ, hψ, hlg⟩ := exists_hom N N (fun q => (x (r q).1).step (r q).2) (fun q => (x (σ g (r q).1)).step (r q).2)
    (by simp [r, ho, Fil.zero_step]) (by simp [r, hσ, Fil.zero_step]) (fun ι _ => by rw [range, gen])
    fun a t => (inv g t (fun i => (r (a i)).1) fun i => (r (a i)).2).symm
  exact ⟨ψ, fun τ α => hψ (some (τ, α)), hlg⟩

theorem exists_act_words [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : ValueInv x σ) {o : T} (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : FiniteLengthSystem.{0} K) (φ : M₀.toPP.Hom N.toPP)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), lg (M := N) (φ.app ι S) = lg S) (a : Act Γ M₀) (x₀ : T → M₀.F),
      M₀.mass = N.mass ∧ (∀ τ, mapFiltration₂ φ (hφ Unit) (x₀ τ) = x τ) ∧ ∀ g τ, a.fil g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hφ := fun (ι : Type) [Fintype ι] => N.length_genIncl 𝒰 (ι := ι)
  choose x₀ hx₀ using fun τ => exists_mapFiltration_eq (N.genIncl 𝒰) (hφ Unit) (y := x τ) fun α =>
    (N.mem_range_genIncl 𝒰).2 (N.word_mem_Cl 𝒰 (.gen ⟨(τ, α), rfl⟩))
  have gen : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).WordClosure (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ => cl_gen <| by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, by rw [← mapFiltration_step _ (hφ Unit), hx₀]⟩
  have inv₀ : ValueInv x₀ σ := fun g ι κ _ _ t a α => by
    rw [← hφ, ← hφ, app_stepSum _ (hφ Unit), app_stepSum _ (hφ Unit)]
    simpa only [hx₀] using inv g t a α
  have zero : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (isometry_mapFiltration₂ _ (hφ Unit)).injective (by rw [hx₀, ho, FiniteLengthSystem.mapFiltration_zero₂])
  choose ψ hψ hlg using exists_hom_tags inv₀ (by simpa only [one] using zero 1) zero gen
  refine ⟨N.gen 𝒰, N.genIncl 𝒰, hφ, ⟨⟨ψ, fun ι _ S => ?_, fun g h ι _ S => ?_⟩, hlg⟩, x₀, rfl, hx₀,
    fun g τ => Fil.ext (funext (hψ g τ))⟩
  · refine hom_unique (ψ 1) (ψ := .id _) (gen ι) (hlg 1 ι) (fun _ => rfl) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [hψ, one, PP.Hom.id_app]
  · refine hom_unique (ψ (g * h)) (ψ := (ψ g).comp (ψ h)) (gen ι) (hlg _ ι)
      (fun A => by rw [PP.Hom.comp_app, hlg, hlg]) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [PP.Hom.comp_app, hψ, hψ, hψ, mul]
end Act

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := Vec p ⊕ {φ : Form p // FinForm p φ}

theorem finForm_comp (g : FinitaryGL p) {φ : Form p} (h : FinForm p φ) : FinForm p (φ ∘ₗ g.1.symm.toLinearMap) := by
  refine ⟨fun e => h.1 (LinearMap.ext fun d => ?_), (h.2.and g.2).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun e (g.1 d)
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, g.1.symm_apply_eq.2 hn.2.symm, hn.1]
theorem finForm_smul {c : ZMod p} (hc : c ≠ 0) {φ : Form p} : FinForm p (c • φ) ↔ FinForm p φ := by
  simp only [FinForm, ne_eq, smul_eq_zero, hc, false_or, LinearMap.smul_apply]
theorem finForm_eStar (i : ℕ) : FinForm p (eStar p i) := by
  refine ⟨fun h => ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩
  · simpa [eStar, e] using LinearMap.congr_fun h (e p i)
  · simp [eStar, e, hn.ne]
theorem finForm_eStar_add : FinForm p (eStar p 0 + eStar p 1) := by
  refine ⟨fun h => ?_, ((finForm_eStar (p := p) 0).2.and (finForm_eStar (p := p) 1).2).mono fun n hn => ?_⟩
  · simpa [eStar, e] using LinearMap.congr_fun h (e p 0)
  · rw [LinearMap.add_apply, hn.1, hn.2, add_zero]

def Tag.move (g : FinitaryGL p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, finForm_comp g φ.2⟩

structure PreMember {N : FiniteLengthSystem.{0} (Kb p)} (F : Vec p → N.F) (H : Form p → N.F) : Prop where
  F_zero : F 0 = 0
  inv : ValueInv (Sum.elim F fun φ => H φ.1) Tag.move
  F_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul : ∀ (c : ZMod p) φ, c ≠ 0 → FinForm p φ → H (c • φ) = H φ
  mean : (F (e p 0)).mean = 0
  opp : Fil.Opp (F (e p 0)) (H (eStar p 0))
  inner_F_F_eq_zero : ip (F (e p 0)) (F (e p 1)) = 0
  inner_F_H_eq_zero : ip (F (e p 0)) (H (eStar p 1)) = 0
  inner_H_H_eq_zero : ip (H (eStar p 0)) (H (eStar p 1)) = 0
  flatF : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  flatH : H (eStar p 0 + eStar p 1) ⊞₂ H (eStar p 1) = H (eStar p 0) ⊞₂ H (eStar p 1)

open Classical in
theorem PreMember.exists_bands {N : FiniteLengthSystem.{0} (Kb p)} (hN : N.mass = 1) {F : Vec p → N.F} {H : Form p → N.F}
    (h : PreMember F H) : ∃ Z : Bands p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, FinForm p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, ι, hι, a, x₀, mass, hx, move⟩ := exists_act_words (σ := Tag.move) (by rintro (d | φ) <;> rfl)
    (by rintro g g' (d | φ) <;> rfl) h.inv (o := .inl 0) fun g => by simpa [Tag.move] using h.F_zero
  let H₀ : Form p → M₀.F := fun φ => if hφ : FinForm p φ then x₀ (.inr ⟨φ, hφ⟩) else 0
  have H₀_eq : ∀ {φ} (hφ : FinForm p φ), H₀ φ = x₀ (.inr ⟨φ, hφ⟩) := fun hφ => dite_eq_left hφ
  have hF : ∀ d, mapFiltration₂ ι (hι Unit) (x₀ (.inl d)) = F d := fun d => hx _
  have hH : ∀ {φ}, FinForm p φ → mapFiltration₂ ι (hι Unit) (H₀ φ) = H φ := fun hφ => by rw [H₀_eq hφ, hx]; rfl
  have inj := (isometry_mapFiltration₂ ι (hι Unit)).injective
  have e₀ := finForm_eStar (p := p) 0
  have e₁ := finForm_eStar (p := p) 1
  let X : Member a :=
    { F := fun d => x₀ (.inl d)
      H := H₀
      F_g := fun g d _ => move g _
      H_g := fun g φ hφ => by rw [H₀_eq hφ, H₀_eq (finForm_comp g hφ), move]; rfl
      F_smul := fun c d hc => inj (by rw [hF, hF, h.F_smul c d hc])
      H_smul := fun c φ hc => by
        by_cases hφ : FinForm p φ
        · exact inj (by rw [hH hφ, hH ((finForm_smul hc).2 hφ), h.H_smul c φ hc hφ])
        · simp only [H₀, finForm_smul hc, hφ, dite_false]
      mean := by rw [← FiniteLengthSystem.mean_mapFiltration₃ ι (hι Unit), hF, h.mean]
      opp := by rw [← mapFiltration_opp_iff ι (hι Unit), hF, hH e₀]; exact h.opp
      inner_F_F_eq_zero := by rw [← FiniteLengthSystem.inner_mapFiltration₃ ι (hι Unit), hF, hF, h.inner_F_F_eq_zero]
      inner_F_H_eq_zero := by rw [← FiniteLengthSystem.inner_mapFiltration₃ ι (hι Unit), hF, hH e₁, h.inner_F_H_eq_zero]
      inner_H_H_eq_zero := by rw [← FiniteLengthSystem.inner_mapFiltration₃ ι (hι Unit), hH e₀, hH e₁, h.inner_H_H_eq_zero]
      flatF := inj (by simp only [FiniteLengthSystem.mapFiltration_box, hF, h.flatF])
      flatH := inj (by simp only [FiniteLengthSystem.mapFiltration_box, hH e₀, hH e₁, hH finForm_eStar_add, h.flatH]) }
  obtain ⟨B⟩ := AbcFoundations.JetTheory.exists_bands (mass.trans hN) X
  let Z : Bands p N := ⟨M₀, mass.trans hN, a, X, B, ι, hι⟩
  exact ⟨Z, fun d hd => (Z.F_one hd).trans (hF d), fun φ hφ => (Z.H_one hφ).trans (hH hφ)⟩

end AbcFoundations.JetTheory.GradedPoints
