import Continuum.MembershipBits
namespace CanonicalContinuum.Diagram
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
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q w l m₁ b₁ p₁ : Z}

def Labelling (N K F S T : Z) :=
  ∀ i ∈ K, ∀ x ∈ N, pair i x ∈ T →
    (∀ y ∈ x, ∃ j ∈ K, Edge F S j i ∧ pair j y ∈ T) ∧
    (∀ j ∈ K, Edge F S j i → ∃ y ∈ x, pair j y ∈ T)

def Reads (N K F S i x : Z) := ∃ T ∈ N, Labelling N K F S T ∧ pair i x ∈ T

theorem labelling_code (k f s t : ι) :
    Expressible (fun M v => Labelling M (v k) (v f) (v s) (v t)) := by
  unfold Labelling
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (by firstOrder)
  apply Expressible.conj
  · apply Expressible.boundedAll
    apply Expressible.bounded
    exact (edge_code _ _ _ _).conj (by firstOrder)
  apply Expressible.boundedAll
  exact (edge_code _ _ _ _).impl (by firstOrder)

theorem reads_code (k f s i x : ι) :
    Expressible (fun M v => Reads M (v k) (v f) (v s) (v i) (v x)) := by
  unfold Reads
  apply Expressible.bound
  exact (labelling_code _ _ _ _).conj (by firstOrder)

def labels (M K F H : Z) := filterPairs (prod K H) (Computes M K F)

theorem labels_mem (m : ModelsZF M) (k : K ∈ M) (f : F ∈ M) (h : H ∈ M) :
    labels M K F H ∈ M := by
  let p := fun i : Fin 2 => some (some (some i))
  have l : InModel M ![K,F] := by intro i; fin_cases i; exact k; exact f
  exact Long.filter_in m (m.product k h) (computes_code (p 0) (p 1) (some none) none)
    l (fun _ _ _ => Iff.rfl)

theorem accurate (m : ModelsZF M) (k : K ∈ M) (p : Chart M K F)
    (h : H ∈ M) (t : H.IsTransitive) (r : ∀ x ∈ H, Reached M K F x) :
    Labelling N K F (bits M K F) (labels M K F H) := by
  obtain ⟨q,v⟩ := chart_full m k p
  intro i l x _ u
  obtain ⟨a,c⟩ := pair_filterPairs.mp u
  have b := (pair_mem_prod.mp a).2
  constructor
  · intro y d
    have z := t _ b d
    obtain ⟨j,e,w⟩ := r y z
    exact ⟨j,e,(edge_iff q v e l).mpr ⟨y,m.trans _ h z,x,m.trans _ h b,w,c,d⟩,
      pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,z⟩,w⟩⟩
  intro j e w
  obtain ⟨y,_,z,_,s,g,d⟩ := (edge_iff q v e l).mp w
  obtain rfl := computes_unique m v l c g
  exact ⟨y,d,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,t _ b d⟩,s⟩⟩

theorem unique (m : ModelsZF M) (n : ModelsZF N) (k : K ∈ M) (p : Chart M K F)
    (h : H ∈ M) (t : H.IsTransitive) (r : ∀ x ∈ H, Reached M K F x)
    (b : x ∈ H) (l : i ∈ K) (c : Computes M K F i x) (a : y ∈ N)
    (s : Labelling N K F (bits M K F) T) (u : pair i y ∈ T) : x = y := by
  obtain ⟨q,v⟩ := chart_full m k p
  induction x using ZFSet.inductionOn generalizing y i with
  | _ x ih =>
    obtain ⟨d,e⟩ := s _ l _ a u
    ext z
    constructor
    · intro j
      have f := t _ b j
      obtain ⟨w,g,o⟩ := r z f
      obtain ⟨v₁,v₂,v₃⟩ := e _ g ((edge_iff q v g l).mpr
        ⟨z,m.trans _ h f,x,m.trans _ h b,o,c,j⟩)
      exact (ih _ j f g o (n.trans _ a v₂) v₃).symm ▸ v₂
    intro j
    obtain ⟨w,g,o,z'⟩ := d _ j
    obtain ⟨l₁,_,_,_,l₂,l₃,l₄⟩ := (edge_iff q v g l).mp o
    obtain rfl := computes_unique m v l c l₃
    exact (ih _ l₄ (t _ b l₄) g l₂ (n.trans _ a j) z') ▸ l₄

end
end CanonicalContinuum.Diagram
