import Continuum.BinaryOutcome
namespace CanonicalContinuum.Arithmetic
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "𝟚" => natZ 2

variable {ρ : UniversalDet.Ord}
local notation "Θ" => δ.toZFSet
open CanonicalContinuum.Arithmetic

variable {o u₁ v₁ r₁ s₁ L₁ : Z}

open UniversalDet.Limit.OrderTest
variable {μ : UniversalDet.Ord}

open CanonicalContinuum.ChainCondition

open CanonicalContinuum.Diagram.Blocks

open CanonicalContinuum.Collapse

theorem build_dc (m : ModelsZF B) (dc : HistoryDC B I.rank) (a : I ∈ B) (b : X ∈ B) (n : X.Nonempty)
    (o : I.IsOrdinal) (f : F ∈ B) (s : UniqueValues F)
    (small : ∀ i ∈ I, ¬ Lists B i X) :
    ∃ G ∈ B, IsFunc I X G ∧ One I G ∧ (Iteration.Covers I X F → Iteration.Covers I X G) := by
  let R := filterPairs (prod (histories B I X) X) (Request I X F)
  have h (i) (hi : i ∈ I) (H) (u : H ∈ B) (v : IsFunc i X H) :
      ∃ y ∈ X, pair H y ∈ R := by
    have p := in_histories (o.isTransitive _ hi) u v
    by_cases l : ∃ x ∈ X, pair i x ∈ F ∧ Fresh I H x
    · obtain ⟨x,k,t,r⟩ := l
      exact ⟨x,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,k⟩,_,hi,v,
        fun _ => ⟨r,fun _ _ e _ => s t e⟩⟩⟩
    by_cases w : ∃ x ∈ X, Fresh I H x
    · obtain ⟨x,k,r⟩ := w
      exact ⟨x,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,k⟩,_,hi,v,
        fun _ => ⟨r,fun _ j e q => (l ⟨_,j,e,q⟩).elim⟩⟩⟩
    obtain ⟨x,k⟩ := n
    exact ⟨x,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,k⟩,_,hi,v,fun t => (w t).elim⟩⟩
  unfold HistoryDC at dc
  rw [o.toZFSet_rank_eq] at dc
  obtain ⟨G,c,g,l⟩ := dc _ b _ (requests_mem m a b f) h
  have rule (i) (hi : i ∈ I) (x) (t : pair i x ∈ G) :
      Fresh I (takeBelow i G) x ∧ ∀ y ∈ X, pair i y ∈ F → Fresh I (takeBelow i G) y → x = y := by
    obtain ⟨j,_,q,r⟩ := (pair_filterPairs.mp (l _ hi _ t)).2
    obtain rfl := equal_length q (take_function g (o.isTransitive _ hi))
    apply r
    by_contra w
    apply small _ hi
    refine ⟨G,c,isFunc_unique g,?_⟩
    intro y hy
    by_contra u
    exact w ⟨_,hy,fun _ _ k => u ⟨_,(take_pair.mp k).2,(take_pair.mp k).1⟩⟩
  refine ⟨_,c,g,?_,?_⟩
  · intro i hi j hj y p q
    rcases (o.mem hi).mem_trichotomous (o.mem hj) with k|k|k
    · exact ((rule _ hj _ q).1 _ hi (take_pair.mpr ⟨p,k⟩)).elim
    · exact k
    exact ((rule _ hi _ p).1 _ hj (take_pair.mpr ⟨q,k⟩)).elim
  intro v y hy
  obtain ⟨i,hi,p⟩ := v _ hy
  obtain ⟨x,t,_⟩ := g.2 _ hi
  by_contra u
  have k := (rule _ hi _ t).2 _ hy p (fun _ j w => u ⟨_,j,(take_pair.mp w).1⟩)
  exact u ⟨_,hi,k ▸ t⟩

theorem cantor (m : ModelsZF B) (a : I ∈ B) : ¬ Lists B I (space B I) := by
  rintro ⟨F,f,u,r⟩
  let X := I.sep fun i => ∃ y ∈ space B I, pair i y ∈ F ∧ i ∉ y
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ y ∈ v (some 0), pair (v none) y ∈ v (some 1) ∧ v none ∉ y) := by firstOrder
  have h : X ∈ B := e.sep m a ![space B I,F] (by
    intro i; fin_cases i; exact m.power _ a; exact f)
  have k : X ∈ space B I := in_space.mpr ⟨sep_subset,h⟩
  obtain ⟨i,a,b⟩ := r _ k
  have j : i ∉ X := by
    intro t
    obtain ⟨_,y,_,p,w⟩ := mem_sep.mp t
    exact w (u b p ▸ t)
  exact j (mem_sep.mpr ⟨a,X,k,b,j⟩)


def EqualSize (B I X : Z) :=
  ∃ F ∈ B, Approx.Surjects I X F ∧ Collapse.One I F

theorem equal_size (m : ModelsZF B) (dc : HistoryDC B γ)
    (s : Collapse.Size B X γ) (a : X ∈ B) (n : X.Nonempty) : EqualSize B Γ X := by
  obtain ⟨f,r,u,c⟩ := s.cover
  have t : HistoryDC B γ.toZFSet.rank := by rwa [Ordinal.rank_toZFSet]
  obtain ⟨F,k,g,v,w⟩ := build_dc m t s.mem a n (isOrdinal_toZFSet _) r u (by
    intro i h
    obtain ⟨β,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    exact s.least _ l)
  exact ⟨_,k,⟨g,w c⟩,v⟩

theorem power_size (m : ModelsZF B) (a : Γ ∈ B) (c : HistoryDC B δ) (b : Next B γ δ)
    (v : Lists B Θ (space B Γ)) : EqualSize B Θ (space B Γ) := by
  have h := m.power _ a
  have p : Collapse.Size B (space B Γ) δ :=
    ⟨b.mem,v,fun _ l r => cantor m a ((b.small _ l).chain r m a (low m b.mem l) h)⟩
  exact equal_size m c p h ⟨_,Coding.empty_space m _⟩

end
end CanonicalContinuum.Arithmetic
