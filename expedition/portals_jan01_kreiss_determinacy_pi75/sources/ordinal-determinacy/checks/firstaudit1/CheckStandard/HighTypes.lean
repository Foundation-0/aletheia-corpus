import ExteriorHigh.Result

namespace UniversalDet
open ExteriorHigh Foundations ZFSet Search.Code Forcing Iteration
variable {M X A : Z}

example (m : ModelsZFC M) (sc : UnboundedSupercompacts M) :
    Bound.Uniform (Berkeley.N M).carrier M ∧ AllGroundGames (Berkeley.N M).carrier M :=
  ⟨ExteriorHigh.uniform m sc, ExteriorHigh.games m sc⟩

example (m : ModelsZFC M) (sc : Standard.ManySmall M)
    (hx : X ∈ (Berkeley.N M).carrier) (ne : X.Nonempty)
    (ha : A ∈ (Berkeley.N M).carrier) (p : ∀ x ∈ A, IsFunc omegaZ X x) :
    ∀ μ : Ord, μ.toZFSet ∈ M →
      ∃ γ ν : Ord, γ.toZFSet ∈ M ∧ ν.toZFSet ∈ M ∧
        ∃ t : PairTrees (Letter X) (Letter γ.toZFSet) (Letter ν.toZFSet),
          (treeZ t.positive ∈ M ∧ treeZ t.negative ∈ M) ∧
          t.Represents (Tracks M X) (Tracks M _) (Tracks M _) (fun x => playZ x ∈ A) ∧
          (∀ P R, GroundOrder M P R → (∃ f ∈ M, Onto μ.toZFSet P f) →
            ∀ q ∈ P, forces M P R q ExteriorHigh.sentence
              (check q ∘ ![omegaZ,X,γ.toZFSet,ν.toZFSet,treeZ t.positive,treeZ t.negative])) ∧
          ∀ E, (∃ P R, GroundOrder M P R ∧ (∃ f ∈ M, Onto μ.toZFSet P f) ∧
            ∃ g, Generic M P R g ∧ Evaluates M E g) →
              t.Covers (Tracks E X) (Tracks E _) (Tracks E _) :=
  fun _ h => ExteriorHigh.simultaneous m ((Standard.many_iff m.1).mp sc) hx ne
    ⟨ha,fun _ k => isFunc_iff_play.mp (p _ k)⟩ h

example (m : ModelsZFC M) (sc : UnboundedSupercompacts M)
    (hx : X ∈ (Berkeley.N M).carrier) (ne : X.Nonempty)
    (ha : IsPayoff (Berkeley.N M).carrier X A) :
    (∀ μ : Ord, μ.toZFSet ∈ M → AtBound M X A μ) ∧
    ((∃ s : Strategy (Letter X), strategyZ s ∈ M ∧ ∀ x, playZ x ∈ M →
        Follows .first s x → playZ x ∈ A) ∨
      (∃ s : Strategy (Letter X), strategyZ s ∈ M ∧ ∀ x, playZ x ∈ M →
        Follows .second s x → playZ x ∉ A)) :=
  external_i_ii m sc hx ne ha

open Descriptive Foundations.Tower

example (m : ModelsZFC M) (sc : UnboundedSupercompacts M)
    (hx : X ∈ M) (ne : X.Nonempty) (ha : A ∈ M) (p : ∀ y ∈ A, IsFunc omegaZ X y)
    (h : ∀ μ : Ord, μ.toZFSet ∈ M →
      ∃ γ ν : Ord, γ.toZFSet ∈ M ∧ ν.toZFSet ∈ M ∧
        ∃ t : PairTrees (Letter X) (Letter γ.toZFSet) (Letter ν.toZFSet),
          (treeZ t.positive ∈ M ∧ treeZ t.negative ∈ M) ∧
          t.Represents (Tracks M X) (Tracks M _) (Tracks M _) (fun x => playZ x ∈ A) ∧
          ∀ P R, GroundOrder M P R → (∃ f ∈ M, Onto μ.toZFSet P f) →
            ∀ q ∈ P, forces M P R q ExteriorHigh.sentence
              (check q ∘ ![omegaZ,X,γ.toZFSet,ν.toZFSet,treeZ t.positive,treeZ t.negative]))
    (χ : Ord) (a : χ.toZFSet ∈ M) :
    ∃ K ∈ M, ∃ μ : List (Letter X) → Z,
      ZFSet.range (fun l => pair (posZ l) (μ l)) ∈ M ∧ Function.Injective μ ∧
      (∀ l, TA.IsMeasure M (book M (natZ l.length) K) (μ l)) ∧
      (∀ l, ∀ j ∈ χ.toZFSet, ∀ F ∈ M, IsFunc j (μ l) F →
        ∃ S ∈ μ l, ∀ k ∈ j, ∀ B, pair k B ∈ F → S ⊆ B) ∧
      (∀ l : List (Letter X), ∀ i ≤ l.length, ∀ b ∈ M, b ⊆ book M (natZ i) K →
        (b ∈ μ (l.take i) ↔ (book M (natZ l.length) K).sep
          (fun v => ∃ q ∈ b, ∀ z ∈ q, z ∈ v) ∈ μ l)) ∧
      (∀ x : Play (Letter X), playZ x ∈ M →
        ((∀ g : ℕ → Z, seqZ g ∈ M → (∀ n, g n ∈ μ (prefixAt x n)) →
          ∃ y : Play (Letter K), playZ y ∈ M ∧ ∀ n, posZ (prefixAt y n) ∈ g n) ↔ playZ x ∈ A)) ∧
      ∃ t : tree (Letter X × Letter K), treeZ t ∈ M ∧
        (∀ l : List (Letter X), ∃ b ∈ μ l, ∀ q ∈ b, pair (posZ l) q ∈ treeZ t) ∧
        ∀ x : Play (Letter X), playZ x ∈ M →
          ((∃ y : Play (Letter K), playZ y ∈ M ∧
            ∀ n, prefixAt (fun k => (x k,y k)) n ∈ t) ↔ playZ x ∈ A) := by
  obtain ⟨K,μ,d,b,c,t⟩ := ExteriorHigh.rich m sc hx ne
    ⟨ha,fun _ j => isFunc_iff_play.mp (p _ j)⟩ h a
  exact ⟨K,d.support,μ,d.internal,b,d.measure,d.complete,d.projects,c,t⟩

example (m : ModelsZFC M) (sc : UnboundedSupercompacts M)
    (hx : X ∈ M) (ne : X.Nonempty) (ha : IsPayoff M X A)
    (c : ∀ μ : Ord, μ.toZFSet ∈ M → AtBound M X A μ) :
    ∀ χ : Ord, CardinalIn M χ → Ordinal.omega0 ≤ χ → Homogeneous M X A χ :=
  ExteriorHigh.high m sc hx ne ha c

example (m : ModelsZFC M) (sc : UnboundedSupercompacts M)
    (hx : X ∈ (Berkeley.N M).carrier) (ne : X.Nonempty)
    (ha : IsPayoff (Berkeley.N M).carrier X A) :
    (∀ μ : Ord, μ.toZFSet ∈ M → AtBound M X A μ) ∧
    ((∃ s : Strategy (Letter X), strategyZ s ∈ M ∧ ∀ x, playZ x ∈ M →
        Follows .first s x → playZ x ∈ A) ∨
      (∃ s : Strategy (Letter X), strategyZ s ∈ M ∧ ∀ x, playZ x ∈ M →
        Follows .second s x → playZ x ∉ A)) ∧
    (∀ χ : Ord, CardinalIn M χ → Ordinal.omega0 ≤ χ → Homogeneous M X A χ) :=
  ExteriorHigh.external m sc hx ne ha

example (m : ModelsZFC M) (sc : Standard.ManySmall M)
    (hx : X ∈ (Berkeley.N M).carrier) (ne : X.Nonempty)
    (ha : IsPayoff (Berkeley.N M).carrier X A) :
    ∀ χ : Ord, χ.toZFSet ∈ M → ExteriorHigh.Flow.Rich M X A χ :=
  fun _ h => ExteriorHigh.external_rich m ((Standard.many_iff m.1).mp sc) hx ne ha h
end UniversalDet
