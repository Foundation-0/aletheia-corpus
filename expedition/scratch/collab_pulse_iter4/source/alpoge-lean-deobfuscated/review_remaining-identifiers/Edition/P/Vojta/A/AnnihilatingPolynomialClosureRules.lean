/- Reading edition
Builds homomorphisms of parameter systems along reindexings and sigma extensions, and
shows that the bounded annihilating polynomial property survives reindexing, case splits
and coordinate evaluation, assembling the algebraic closure rules.
-/

import P.Vojta.H.HeightGapIntegralityCertificates
noncomputable section
namespace ArithmeticCore.Vojta
open scoped Classical

namespace AnnihilatingPolynomialRules
variable {P : Type} [HasSize P]

def reindexHom2 {P' : Type} [HasSize P'] (V : P → Type) (ρ : P' → P) (h : ShiftChainCondition ρ) :
    Hom ((GaussianRayAgreement.base_proof P').adjoinCoordinates fun π => V (ρ π)) ((GaussianRayAgreement.base_proof P).adjoinCoordinates V) :=
  ⟨ρ, h, fun x => x, fun _ v => v, fun _ _ _ r => r⟩

def sigmaExtendHom {Γ' : GaussianRayAgreement} {V I : P → Type} (ρ : Hom Γ' ((GaussianRayAgreement.base_proof P).adjoinCoordinates V)) (j : ∀ π, I (ρ.par π)) :
    Hom Γ' ((GaussianRayAgreement.base_proof (Σ π, I π)).adjoinCoordinates fun p => V p.1) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.components2.sigma_mk j, fun x => ρ.pt x, ρ.var, ρ.rep⟩

theorem congr' {V : P → Type} {φ ψ : ∀ π (τ : ValuedPoint (V π)), τ.k} (h : IsRegularFamily2 V φ) (e : ∀ π τ, ψ π τ = φ π τ) :
    IsRegularFamily2 V ψ := by
  have : ψ = φ := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem bounded_annihilating_pull {P' : Type} [HasSize P'] {V : P → Type} {φ : ∀ π (τ : ValuedPoint (V π)), τ.k} {ρ : P' → P} (h : IsRegularFamily2 V φ)
    (t : ShiftChainCondition ρ) : IsRegularFamily2 (fun π => V (ρ π)) fun π => φ (ρ π) :=
  ⟨fun π τ τ' σ e => h.map (ρ π) τ τ' σ e, h.liftData5.pull (reindexHom2 V ρ t)⟩

theorem exists_inr_of_not_exists_inl2 {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem dite_subtype_condition (p : P → Prop) {c₁ : {π // p π} → ℕ} {c₂ : {π // ¬p π} → ℕ} (t₁ : ShiftChainCondition c₁) (t₂ : ShiftChainCondition c₂) :
    ShiftChainCondition fun π => if h : p π then c₁ ⟨π, h⟩ else c₂ ⟨π, h⟩ := by
  obtain ⟨B₁, k₁, m₁, b₁⟩ := t₁
  obtain ⟨B₂, k₂, m₂, b₂⟩ := t₂
  refine ⟨fun n => B₁ n + B₂ n, Primrec.nat_add.to_comp.comp k₁ k₂, m₁.add m₂, fun π => ?_⟩
  dsimp only
  by_cases h : p π
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (b₁ ⟨π, h⟩).trans (Nat.le_add_right _ _)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (b₂ ⟨π, h⟩).trans (Nat.le_add_left _ _)

theorem cases' {V : P → Type} {f : ∀ π (τ : ValuedPoint (V π)), τ.k} (p : P → Prop)
    (h₁ : IsRegularFamily2 (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : IsRegularFamily2 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : IsRegularFamily2 V f := by
  refine ⟨fun π τ τ' σ e => ?_, ?_⟩
  · by_cases hp : p π
    · exact h₁.map ⟨π, hp⟩ τ τ' σ e
    · exact h₂.map ⟨π, hp⟩ τ τ' σ e
  obtain ⟨c₁, t₁, d₁⟩ := h₁.liftData5
  obtain ⟨c₂, t₂, d₂⟩ := h₂.liftData5
  refine ⟨_, dite_subtype_condition p t₁ t₂, fun π => ?_⟩
  by_cases hp : p π
  · obtain ⟨R, d, e⟩ := d₁ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact d
  · obtain ⟨R, d, e⟩ := d₂ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_right_of_eq_false (eq_false hp)]
    exact d

theorem definable_coordinate_eval (hd : DefinableLogic) {V : P → Type} (a : ∀ π, V π) :
    IsDefinableValue ((GaussianRayAgreement.base_proof P).adjoinCoordinates V) fun π x => x.2 (a π) :=
  (hd.var (Γ := GaussianRayAgreement.base_proof P) V).pullback4 (Hom.identity4 _) a

end AnnihilatingPolynomialRules

open AnnihilatingPolynomialRules in
theorem algebraic_rules_statement_holds : algebraicRulesStatement := by
  intro hd ht
  refine
    { pull := fun h t => bounded_annihilating_pull h t
      atom := fun a => ⟨fun π τ τ' σ e => by rw [e]; rfl, definable_coordinate_eval hd a⟩
      nat := fun hn => ⟨fun π τ τ' σ _ => (map_natCast σ _).symm, ht.nat hn⟩
      zero := ⟨fun π τ τ' σ _ => (map_zero σ).symm, ht.zero⟩
      one := ⟨fun π τ τ' σ _ => (map_one σ).symm, ht.one⟩
      add := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_add, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.add hf.liftData5 hg.liftData5⟩
      sub := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_sub, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.sub hf.liftData5 hg.liftData5⟩
      mul := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_mul, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.mul hf.liftData5 hg.liftData5⟩
      div := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_div₀, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.div hf.liftData5 hg.liftData5⟩
      pow := fun hf hn => ⟨fun π τ τ' σ e => by rw [map_pow, hf.map π τ τ' σ e], ht.pow hf.liftData5 hn⟩
      cases := fun p h₁ h₂ => cases' p h₁ h₂
      elim := ?_
      ite := ?_
      prod := ?_
      det := ?_ }
  · intro P _ V I J f j hI hJCases
    refine cases' (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine congr' (hI _ Subtype.val (ShiftChainCondition.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine congr' (hJCases _ Subtype.val (ShiftChainCondition.val .id') fun π => Classical.choose (exists_inr_of_not_exists_inl2 _ π.2)) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (exists_inr_of_not_exists_inl2 _ π.2))
  · intro P _ V I S f g hS hf hg
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · have hs : S π τ' = σ ∘ S π τ := funext fun i => hS.2.map ⟨π, i⟩ τ τ' σ e
      by_cases h0 : S π τ = 0
      · have h1 : S π τ' = 0 := by
          rw [hs, h0]
          funext i
          simp
        rw [if_pos h1, if_pos h0]
        exact hf.map π τ τ' σ e
      · have h1 : ¬S π τ' = 0 := fun h => h0 (funext fun i => by simpa [hs] using congrFun h i)
        rw [if_neg h1, if_neg h0]
        exact hg.map π τ τ' σ e
    · refine ht.ite ?_ hf.liftData5 hg.liftData5
      exact UniformlyDefinable.congr (e := fun π x => funext_iff)
        (hd.forallIndex hS.1 fun Γ' ρ j => ht.eq (hS.2.liftData5.pull (sigmaExtendHom ρ j)) ht.zero)
  · intro P _ V I _ S hS
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => hS.2.map ⟨π, i⟩ τ τ' σ e
    · refine ht.prod ?_ fun Γ' ρ j _ => hS.2.liftData5.pull (sigmaExtendHom ρ j)
      exact hS.1.2.of_le2 fun π => by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  · intro P _ V n M hn hM
    have A := hM (Σ π, Fin (n π) × Fin (n π)) Sigma.fst (ShiftChainCondition.sigma2 .id') Sigma.snd
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [RingHom.map_det]
      congr 1
      ext a b
      exact A.map ⟨π, (a, b)⟩ τ τ' σ e
    · exact ht.det hn (IsDefinableFamily.intro fun Γ' ρ j => A.liftData5.pull (sigmaExtendHom ρ j))

end ArithmeticCore.Vojta
