import GaussianModel.FormsAsCovers.Statement
import GaussianModel.LanglandsGroup.PrimeLabels.Transfer
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.NumberField.Places
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.Induction
import GaussianModel.SteinbergRankThree.Automorphic.IrreducibilityCriterion

namespace FormsAsCovers.Close
open GaussianFoundations Filter LanglandsGroupTheory LanglandsGroupTheory.Forms Matrix
open GaussianFoundations.Ideles (Place)
open Automorphic (IsChar)
variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} {d n : ℕ}
  {α : Place F → Multiset ℂ}

theorem irreducible_of_projections {G : Type} [Group G] [TopologicalSpace G] (σ : G →ₜ* unitaryGroup (Fin d) ℂ)
    (k : ∀ P, IsStarProjection P → (∀ g, Commute P (σ g).1) → P = 0 ∨ P = 1) (V : Submodule ℂ (Fin d → ℂ)) (h : ∀ g, ∀ v ∈ V, (σ g).1 *ᵥ v ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := V.comap (WithLp.linearEquiv 2 ℂ _).toLinearMap
  obtain ⟨P, e⟩ := EquivLike.surjective (toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) U.starProjection
  have s : star P = P := EquivLike.injective (toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (by rw [map_star, e]; exact isSelfAdjoint_starProjection U)
  have a (v) : P *ᵥ v = (U.starProjection (.toLp 2 v)).ofLp := by rw [← e]; rfl
  have m (v) : P *ᵥ v ∈ V := a v ▸ U.starProjection_apply_mem _
  have f {v} (m : v ∈ V) : P *ᵥ v = v := by rw [a, (U.starProjection_eq_self_iff (v := .toLp 2 v)).2 m]
  have i (g) : P * ((σ g).1 * P) = (σ g).1 * P := ext_iff_mulVec.2 fun v => by simpa using f (h g _ (m v))
  obtain rfl | rfl := k P ⟨ext_iff_mulVec.2 fun v => by simpa using f (m v), s⟩ fun g => Eq.trans (by simpa [s, mul_assoc] using congrArg star (i g⁻¹).symm) (i g)
  · exact .inl (V.eq_bot_iff.2 fun v k => by simpa using (f k).symm)
  · exact .inr (V.eq_top_iff'.2 fun v => by simpa using m v)

variable (Θ α) in
def IsSimple : Prop := ∀ ⦃β γ⦄, Represents Θ β → Represents Θ γ → ¬∀ᶠ v in cofinite, β v ≠ 0 ∧ γ v ≠ 0 ∧ α v = β v + γ v

variable [Integers.Large L]

theorem exists_represents (Λ : Labels N F) {χ : Λ.group → ℂ} (c : IsChar d χ) :
    ∃ α, Represents Θ α ∧ ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → ∀ j : ℕ, χ (u ^ j) = powerSum (α v) j := by
  obtain ⟨ρ, cont, unit, e⟩ := c
  let σ : Λ.group →ₜ* unitaryGroup (Fin d) ℂ := ⟨ρ.codRestrict _ unit, cont.subtype_mk _⟩
  obtain ⟨Fr, h⟩ := Λ.eventually_exists.choice
  refine ⟨fun v => (ρ (Fr v)).charpoly.roots, ⟨Z, N, Λ, Labels.represents_of_exists σ (h.mono fun v h => ⟨_, h, rfl⟩)⟩, ?_⟩
  filter_upwards [h, Λ.eventually_conj σ Motives.Local.noSmall_unitary] with v h conj u k j
  obtain ⟨g, eq⟩ := conj _ u h k
  rw [← e, ← Forms.trace_pow, map_pow, show ρ u = ρ _ from congrArg Subtype.val eq, ← map_pow, conj_pow, map_mul, trace_mul_comm, ← map_mul, inv_mul_cancel_left]

theorem exists_irreducible {Λ : Labels N F} (r : Λ.Represents α) (s : IsSimple Θ α) (card : ∀ v, (α v).card = n) :
    ∃ ρ : Λ.group →ₜ* unitaryGroup (Fin n) ℂ, (∀ᶠ v in cofinite, (∃ u, Λ.IsFrob v u) ∧ ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = α v) ∧
      ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (ρ g).1 *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤ := by
  obtain ⟨d, ρ, h⟩ := r
  replace h := Λ.eventually_exists.and h
  obtain rfl : d = n := by
    obtain ⟨v, ⟨u, k⟩, e⟩ := h.exists
    simpa [card, ← (IsAlgClosed.splits _).natDegree_eq_card_roots] using congrArg Multiset.card (e u k)
  refine ⟨ρ, h, irreducible_of_projections ρ fun P p k => ?_⟩
  by_contra! no
  obtain ⟨i, _, a⟩ := SteinbergRankThree.Analysis.More.isChar_projection ρ p k no.1
  obtain ⟨j, _, b⟩ := SteinbergRankThree.Analysis.More.isChar_projection ρ p.one_sub (fun g => (Commute.one_left _).sub_left (k g)) (sub_ne_zero.2 no.2.symm)
  obtain ⟨β, x, a⟩ := exists_represents Λ a
  obtain ⟨γ, y, b⟩ := exists_represents Λ b
  refine s x y ?_
  filter_upwards [h, a, b] with v ⟨⟨u, fr⟩, e⟩ a b
  refine ⟨fun z => NeZero.natCast_ne i ℂ ?_, fun z => NeZero.natCast_ne j ℂ ?_, Motives.Arithmetic.eq_of_power_sums fun j => ?_⟩
  · rw [← ‹IsChar i _›.map_one, ← pow_zero u, a u fr, z]; rfl
  · rw [← ‹IsChar j _›.map_one, ← pow_zero u, b u fr, z]; rfl
  change powerSum _ j = powerSum _ j
  rw [powerSum_add, ← a u fr, ← b u fr, ← trace_add, ← add_mul, add_sub_cancel, one_mul, ← e u fr]
  exact (Forms.trace_pow ((unitaryGroup _ _).subtype.comp ρ.1) u j).symm

end FormsAsCovers.Close
