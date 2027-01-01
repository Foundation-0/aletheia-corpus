import Continuum.IsolationPlay
namespace CanonicalContinuum.Isolation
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

def Through (M H T i x : Z) := ∃ y ∈ M, pair i y ∈ H ∧ pair y x ∈ T

def AllHits (M I J T B H : Z) := ∀ i ∈ I, ∀ y, pair i y ∈ H → Hit M I J T B H i y

theorem fresh (m : ModelsZF M) (h : T ∈ M) (l : i ∈ j) (k : j ∈ I)
    (a : AllHits M I J T B H) (e : Through M H T i x) (d : Through M H T j x) : False := by
  obtain ⟨y,v,b,r⟩ := e
  obtain ⟨z,t,c,u⟩ := d
  obtain ⟨⟨q,_,p,w,rfl,o⟩,_⟩ := a _ k _ c
  exact o.1 _ l _ v b x (snd_in m.trans (m.trans _ h r)) r ⟨p,w,_,t,rfl,u⟩

theorem stop (m : ModelsZF M) (c : CardinalIn M γ) (t : T ∈ M) (b : B ∈ M)
    (s : SmallDomain M γ (B : Set Z)) (h : H ∈ M) (e : IsFunc Γ (prod J Γ) H) :
    ¬ AllHits M Γ J T B H := by
  intro a
  let F := filterPairs (prod Γ B) (Through M H T)
  have f : F ∈ M := by
    let l := fun i : Fin 2 => some (some (some i))
    have v : InModel M ![H,T] := by intro i; fin_cases i; exact h; exact t
    have d : Expressible (fun M (v : Forcing.Three (Fin 2) → Z) =>
        Through M (v (l 0)) (v (l 1)) (v (some none)) (v none)) := by
      unfold Through; firstOrder
    exact Long.filter_in m (m.product c.1 b) d v (fun _ _ _ => Iff.rfl)
  have u : Lists M B Γ := by
    apply reverse_list m c.1 b f
    · intro i j x y z
      obtain ⟨r,p⟩ := pair_filterPairs.mp y
      obtain ⟨v,q⟩ := pair_filterPairs.mp z
      have k := (pair_mem_prod.mp r).1
      have w := (pair_mem_prod.mp v).1
      have o := isOrdinal_toZFSet γ
      rcases (o.mem k).mem_trichotomous (o.mem w) with l|l|l
      · exact (fresh m t l w a p q).elim
      · exact l
      exact (fresh m t l k a q p).elim
    intro i r
    obtain ⟨y,v,_⟩ := e.2 _ r
    obtain ⟨x,d,z⟩ := (a i r y v).2
    exact ⟨x,d,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨r,d⟩,
      y,snd_in m.trans (m.trans _ h v),v,z⟩⟩
  obtain ⟨β,l,f⟩ := s
  have w : Lists M β.toZFSet B := f
  exact (w.chain u m (low m c.1 l) b c.1).contra m c l

theorem earliest (m : ModelsZF M) (c : CardinalIn M γ) (t : T ∈ M) (b : B ∈ M)
    (s : SmallDomain M γ (B : Set Z)) (h : H ∈ M) (e : IsFunc Γ (prod J Γ) H)
    (z : Legal M Γ J T B H) :
    ∃ i ∈ Γ, (∀ a ∈ i, ∀ y, pair a y ∈ H → Hit M Γ J T B H a y) ∧
      ¬ ∃ y ∈ prod J Γ, Hit M Γ J T B H i y := by
  let P := {i : Z | i ∈ Γ ∧ ¬ ∀ y, pair i y ∈ H → Hit M Γ J T B H i y}
  have n : P.Nonempty := by
    by_contra v
    exact stop m c t b s h e (fun i r => Classical.byContradiction fun k => v ⟨i,r,k⟩)
  obtain ⟨i,⟨r,v⟩,f⟩ := ZFSet.mem_wf.has_min P n
  exact ⟨i,r,fun j k => Classical.byContradiction fun l =>
    f j ⟨(isOrdinal_toZFSet _).mem_trans k r,l⟩ k,fun y => v (fun _ u => z _ r _ u y)⟩

end
end CanonicalContinuum.Isolation
