import Continuum.LowClasses
namespace CanonicalContinuum.Low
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
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
open UniversalDet.Search.Code.Small
local notation "HH" => Star.hereditary V₁ Γ
local notation "KD" => rankIn K ε
open UniversalDet.Foundations UniversalDet.Comparison.Hull
def Default (M X A : Z) :=
  X = natZ 1 ∧ ∃ w ∈ M, Seed.Omega w ∧ ∀ z ∈ M, z ∈ A ↔ IsFunc w X z

def Select (M X A : Z) :=
  FirstBad M X A ∨ ((∀ Y ∈ M, ∀ B ∈ M, ¬ FirstBad M Y B) ∧ Default M X A)

theorem default_code (x a : ι) :
    Expressible (fun M v => Default M (v x) (v a)) := by
  unfold Default
  apply Expressible.conj (number_code 1 _)
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  firstOrder

theorem select_code (x a : ι) :
    Expressible (fun M v => Select M (v x) (v a)) := by
  unfold Select
  apply Expressible.disj (first_code _ _)
  apply Expressible.conj
  · apply Expressible.univ
    apply Expressible.univ
    exact (first_code _ _).neg
  exact default_code _ _

theorem default_iff (m : ModelsZF M) (a : A ∈ M) :
    Default M X A ↔ X = natZ 1 ∧ A = sequences M X := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨w,_,p,h⟩
    obtain rfl := Seed.omega_iff.mp p
    ext z
    constructor
    · intro k
      have t := m.trans _ a k
      have u := (h _ t).mp k
      exact mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr u.1,t⟩,u⟩
    intro k
    exact (h _ (mem_inter.mp (mem_sep.mp k).1).2).mpr (mem_sep.mp k).2
  rintro rfl
  refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,fun z k => ?_⟩
  exact ⟨fun h => (mem_sep.mp h).2,fun p => mem_sep.mpr
    ⟨mem_inter.mpr ⟨mem_powerset.mpr p.1,k⟩,p⟩⟩

theorem select_unique (m : ModelsZF M) (x : X ∈ M) (a : A ∈ M) (y : Y ∈ M) (b : B ∈ M)
    (h : Select M X A) (k : Select M Y B) : X = Y ∧ A = B := by
  rcases h with i|⟨j,q⟩ <;> rcases k with e|⟨g,t⟩
  · exact first_unique m x a y b i e
  · exact (g _ x _ a i).elim
  · exact (j _ y _ b e).elim
  obtain ⟨rfl,rfl⟩ := (default_iff m a).mp q
  obtain ⟨rfl,rfl⟩ := (default_iff m b).mp t
  exact ⟨rfl,rfl⟩

theorem select_exists (m : ModelsZF M) :
    ∃ α : UniversalDet.Ord, 0 < α ∧ α.toZFSet ∈ M ∧ ∃ A, Select M α.toZFSet A ∧
      IsPayoff M α.toZFSet A ∧ (Psi M ∨ Broken M α.toZFSet A) := by
  by_cases h : Psi M
  · have o := (isOrdinal_toZFSet Ω₀).mem (natZ_in_omega 1)
    have x : natZ 1 ∈ M := m.trans _ m.omega_mem (natZ_in_omega _)
    have u := sequences_in m x
    refine ⟨_,positive o ⟨_,natZ_lt.mpr (show 0 < 1 by decide)⟩,?_⟩
    rw [o.toZFSet_rank_eq]
    refine ⟨x,_,.inr ⟨?_,(default_iff m u).mpr ⟨rfl,rfl⟩⟩,
      ⟨u,fun _ i => isFunc_iff_play.mp (mem_sep.mp i).2⟩,.inl h⟩
    intro Y k B a b
    obtain ⟨v,n,p,d,q⟩ := (broken_iff m k a).mp b.2.1
    have e := h _ (m.rankOrdinal k) (positive v n)
    rw [v.toZFSet_rank_eq] at e
    exact q (e _ p (rank_definition m d))
  obtain ⟨X,k,A,a,f⟩ := first_exists m h
  obtain ⟨o,n,p,_⟩ := (broken_iff m k a).mp f.2.1
  refine ⟨_,positive o n,?_⟩
  rw [o.toZFSet_rank_eq]
  exact ⟨k,A,.inl f,p,.inr f.2.1⟩

end
end CanonicalContinuum.Low
