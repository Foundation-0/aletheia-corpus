import GaussianModel.Foundations.RiemannHypothesisAndCodes
import GaussianModel.Foundations.Galois.Main
import GaussianModel.Foundations.Integers.Nonvacuity
import GaussianModel.Foundations.LargeExtensions.Splitting.Main

namespace GaussianFoundations.Main
open Galois

theorem theorem1 (K : Lin) [Tensor K] [Complete K] (rich : (⊤ : SubField K).Rich) :
    ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (i : SitedFieldEmbedding K L), i.IsLargest ∧
      (∀ (M : Lin) [Tensor M] [Complete M] (j : SitedFieldEmbedding K M), j.IsLargest → ∃ τ : SitedFieldEmbedding M L, τ.Surjective ∧ τ.comp j = i) ∧
      (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G)
        (ρ : Galois.Action G L), ρ.Faithful ∧ ρ.fixed = i.range ∧
          Set.BijOn (fun H : Subgroup G => ρ.fixedBy H) {H | IsClosed (H : Set G)} {F | i.range ≤ F}) ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
        [MeasurableSpace G] [BorelSpace G] (c : Label K G) (S g), c.IsCocycle S g → ∃ u : Label L G, u.Solves (c.image i.toEmb) S g :=
  theorem_1 K rich

theorem every_group (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (ρ : Galois.Action G L), ρ.Faithful ∧ ρ.fixed.Rich := every_group_occurs G

section
variable {K L : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] {i : SitedFieldEmbedding K L}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {ρ : Galois.Action G L}

theorem galoisA (f : ρ.Faithful) (rich : ρ.fixed.Rich) :
    Set.BijOn (fun H : Subgroup G => ρ.fixedBy H) {H | IsClosed (H : Set G)} {F | ρ.fixed ≤ F} ∧ ∀ H : Subgroup G, IsClosed (H : Set G) →
      (IsGaloisExt ρ.fixed (ρ.fixedBy H) ↔ H.Normal) ∧ ∀ [H.Normal], Nonempty (GalExt ρ.fixed (ρ.fixedBy H) (G ⧸ H)) :=
  ⟨theorem_A ρ f rich, fun _ c => ⟨theorem_A_normal ρ f c, theorem_A_quotient ρ f c⟩⟩

theorem galoisB (rich : (⊤ : SubField K).Rich) : ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (i : SitedFieldEmbedding K L), i.IsLargest ∧
    (∀ (M : Lin) [Tensor M] [Complete M] (j : SitedFieldEmbedding K M), j.IsLargest → ∃ τ : SitedFieldEmbedding M L, τ.Surjective ∧ τ.comp j = i) ∧
    ∀ (M : Lin) [Tensor M] [Complete M] (k : SitedFieldEmbedding L M), k.range.IsGalois → k.Surjective :=
  let ⟨L, _, _, i, h, k⟩ := theorem_B rich; ⟨L, _, ‹_›, i, h, fun _ _ _ _ => theorem_B_unique h, k⟩

theorem galoisC [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (rich : (⊤ : SubField K).Rich) (h : i.IsLargest)
    {c : Label K G} {S g} (k : c.IsCocycle S g) : ∃ (u : Label L G) (H : Subgroup G),
      u.Solves (c.image i.toEmb) S g ∧ IsClosed (H : Set G) ∧ Nonempty (GalExt i.range (i.range ⊔ u.field) H) := theorem_C rich h k

theorem galoisC_converse [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (f : ρ.Faithful) (rich : ρ.fixed.Rich) :
    ∃ (c u : Label L G) (S g : _), c.In ρ.fixed.toClass ∧ c.IsCocycle S g ∧ u.Solves c S g ∧ ρ.Normal u ∧ ρ.fixed ⊔ u.field = ⊤ :=
  ρ.exists_cocycle f rich

theorem galoisD (f : ρ.Faithful) (rich : ρ.fixed.Rich) (fix : ρ.fixed = i.range) (α : Galois.Action (Multiplicative ℝ) K) :
    let Lifts (β : Galois.Action (Multiplicative ℝ) L) := ∀ (ι : Type) [Finite ι] (t),
      (∀ X : K.Sub ι, β t (i X) = i (α t X)) ∧ ∀ g (X : L.Sub ι), β t (ρ g X) = ρ g (β t X)
    (∃ β, Lifts β) ∧ ∀ β, Lifts β → (∀ t F, i.range ≤ F → F ≤ F.preimage (β t)) ∧ ∀ β', Lifts β' →
      ∃ z : Multiplicative ℝ →* G, Continuous z ∧ z.range ≤ .center G ∧ ∀ {ι : Type} [Finite ι] (t) (X : L.Sub ι), β' t X = β t (ρ (z t) X) :=
  ⟨(theorem_D ρ f rich fix α).imp fun _ h _ _ t => ⟨h.1 t, h.2.1 t⟩, fun β h =>
    ⟨fun t _ l => ρ.preserves f rich (fix.trans_le l) _ (h _ t).2, fun β' h' => theorem_D_unique ρ f β β'
      (fun t ι _ _ x => by obtain ⟨X, -, rfl⟩ := fix.le x; exact ((h' ι t).1 X).trans ((h ι t).1 X).symm) (fun t => (h _ t).2) fun t => (h' _ t).2⟩⟩

end

open Integers Filter Topology

theorem large_exists : Statement.LargeExtensions := largeExtensions

theorem theorems234 : Statement.FieldOfIntegers := fieldOfIntegers

theorem theta_is_code {L : Lin} [World L] [Sheaves L] [Places L] (Θ : Integers.Theta L) :
    ∃ θ : Classes Θ.primes .line, let A := fun z => Θ.A (Flow.line.pos z)
      θ.IsCode A ∧ (∀ z, ¬Neutral (A z)) ∧ θ.Full ∧ Integers.Faithful A := Θ.is_code

theorem cyclotomic {N : ℕ} (n : N ≠ 0) : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (Θ : Integers.Theta L)
    (Z Z' : Flow) (q : Ideles.Onto ℚ Z) (M : Cover Θ Z') (i : Z' →ₜ* Z), (∀ u, q.map u = 1 → u ∈ Ideles.U ℚ N) ∧ Finite Z.ker ∧ Z'.Lie ∧
      Function.Bijective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ ∀ Fr : ℕ → Z', (∀ p, Z'.pos (Fr p) = Real.log p) →
        Tendsto (fun p => placesOver Θ.primes p {v | ¬∃ u ∈ M.act.periods v, IsConj (Fr p) u}) cofinite (𝓝 0) →
          HoldsForMostPlaces Θ.primes fun x => i (Fr x.1) = q.map (Ideles.primeClass (GaussianFoundations.Theta.ratPrimes x.1).1) := Integers.cyclotomic n

theorem proper_cover : ∃ (L : Lin) (_ : World L) (_ : Integers.Large L) (Θ : Integers.Theta L) (F : SubField L),
    IsGaloisExt Θ.field F ∧ Θ.field < F := Integers.proper_cover

theorem large_extensions {L L₁ : Lin} [World L] [World L₁] (π : PrimeDivisors L Nat.Primes) (φ : Ext L L₁) (k : φ.KeepsSlopes)
    (s : (Neutral : Class L₁).HasSwaps) : ∃ (L₂ : Lin) (_ : World L₂) (ψ : Ext L₁ L₂),
      Integers.Large L₂ ∧ ψ.KeepsSlopes ∧ (ψ.comp φ).KeepsSlopes ∧ ∃ Y : L₂.Sub Unit, ∀ X, ψ X ≠ Y :=
  let ⟨L₂, _, ψ, k', h, new⟩ := exists_proper_large (φ.weak.primes π) s
  ⟨L₂, _, ψ, h, k'.slopes, (k'.comp (k.keeps π)).slopes, new⟩

end GaussianFoundations.Main
