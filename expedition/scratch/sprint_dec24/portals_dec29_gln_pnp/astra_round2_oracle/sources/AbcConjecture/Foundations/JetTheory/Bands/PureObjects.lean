module

public import AbcConjecture.Foundations.JetTheory.Bands.GradedFiberProperties
public import AbcConjecture.Foundations.JetTheory.Bands.Degenerations
import AbcConjecture.Foundations.JetTheory.Bands.MinimalDegeneration.GeneratedObject
import AbcConjecture.Foundations.JetTheory.Bands.MinimalDegeneration.Existence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {a₂ : Act (FinitaryGL p) N}
open Member
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem exists_pure (O : Obj K (FinitaryGL p)) {ι : Type} (𝒢 : ι → Member O.a)
    (h : ∀ i k, Compat (𝒢 i) (𝒢 k)) :
    ∃ (O₁ O₀ : Obj K (FinitaryGL p)) (d : EDegen O.a O₁.a) (j : EquivariantHom O₀.a O₁.a) (𝒢₀ : ι → Member O₀.a),
      Central O₀.a ∧ ∀ i, d.Carries (𝒢 i) ((𝒢₀ i).mapH j) := by
  obtain ⟨O₁, d, keeps, min⟩ := exists_min_degen O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0) fun i => (𝒢 i).opp
  let 𝒢₁ : ι → Member O₁.a := fun i => (𝒢 i).map d (keeps i)
  have h₁ : ∀ i k, Compat (𝒢₁ i) (𝒢₁ k) := fun i k =>
    ((carries_map d (keeps i)).compat (carries_map d (keeps k)) (h i k)).1
  obtain ⟨O₀, j, 𝒢₀, eqv, cl, gen⟩ := exists_gen_obj O₁ 𝒢₁
  refine ⟨O₁, O₀, d, j, 𝒢₀, fun u hu => ?_, eqv⟩
  have fix : ∀ g, O₁.a.fil g (j.fil u) = j.fil u := fun g => by rw [← j.fil_act, hu]
  obtain ⟨O₂, c, V', gr, -⟩ := exists_equivariant_grAlong O₁ (j.fil u) fix
  have same := min O₂ c fun i => (grAlong_opp gr (keeps i) fun t =>
    keepsSub_of_fixed (fun k => h₁ k i) (cl (u.step t)) fun g => congrArg (Fil.step · t) (fix g)).1
  let 𝒰 : Set (O₀.M.Sub Unit) := {S | j.hom.app Unit S ∈ Set.range (d.gr Unit)}
  have top : ⊤ ∈ 𝒰 := ⟨⊤, (d.gr_top Unit).trans j.hom.app_top.symm⟩
  have gen' : ∀ κ [Fintype κ], O₀.M.WordClosure 𝒰 κ = Set.univ := fun κ _ => by
    refine Set.eq_univ_of_univ_subset ((gen κ).ge.trans (FiniteLengthSystem.cl_mono ?_))
    rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  obtain ⟨φ, hφ⟩ := exists_hom_eq_degen (j.degen.trans c).toDegen top gen' fun m n t A hA => by
    choose B hB using hA
    have e := congrFun same ⟨m, n, t, B⟩
    simp only [degenerateSumLength, EDegen.trans, OrderHom.comp_coe, Function.comp_apply, hB] at e
    rw [← j.lg, FiniteLengthSystem.hom_iSup]
    simp only [PP.Hom.app_col]
    exact e
  have lg : ∀ κ [Fintype κ] (A : O₀.M.Sub κ), FiniteLengthSystem.lg (M := O₂.M) (φ.app κ A) = FiniteLengthSystem.lg A :=
    fun κ _ A => by rw [hφ, FiniteLengthSystem.Degen.lengthGr]
  have fil : ∀ x, FiniteLengthSystem.mapFiltration₂ φ (lg Unit) x = c.fil (j.fil x) := fun x => Fil.ext (funext fun t => hφ Unit _)
  exact ⟨O₂.M, φ, lg, V', fil u ▸ gr.opp, fun x => fil u ▸ fil x ▸ gr.keeps _⟩
set_option linter.unusedVariables false in
theorem Fib.inner_bl_swap_bl_le (hM : M.mass = 1) (hc : Central a) {X : Member a} {ε ε' : ℝ} (Φ : Fib X ε) (hΦ : Φ.Stable ε)
    (Ψ : Fib X.dual ε') : ip Φ.bl (a.fil (finitarySwap p 0 1) Ψ.bl) ≤ ε * nrm Ψ.bl := by
  have hw := Ψ.dual_planeBarycenter_fixed
  refine (inner_swap_le_inner_tailBarycenter hw Φ.fil_reindex_bl_eq).trans ((Φ.inner_bl_le_of_fixed hc hΦ (tailBarycenter_swap_fixed hw)).trans ?_)
  exact mul_le_mul_of_nonneg_left ((isExchangeableSeq_swap hw).norm_tailBarycenter_le.trans_eq (norm_mapFiltration₂ _ _ _))
    ((abs_nonneg _).trans Φ.norm)

end AbcFoundations.JetTheory
