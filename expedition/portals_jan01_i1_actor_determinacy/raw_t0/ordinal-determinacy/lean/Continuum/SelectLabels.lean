import Continuum.TotalTable
namespace CanonicalContinuum.Mixture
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
local notation "Y₀" => Matrix.space M (prod A P)

def Selected (I A P L F : Z) :=
  filterPairs (prod A P) (fun a q => ∃ i ∈ I, pair i a ∈ L ∧ pair i q ∈ F)

theorem selected_mem (m : ModelsZF M) (i : I ∈ M) (a : A ∈ M) (p : P ∈ M)
    (l : L ∈ M) (f : F ∈ M) : Selected I A P L F ∈ Y₀ := by
  have e : InModel M ![I,L,F] := by intro j; fin_cases j; exact i; exact l; exact f
  let v := fun a : Fin 3 => some (some (some a))
  have t : Expressible (fun _ (g : Forcing.Three (Fin 3) → Z) =>
      ∃ j ∈ g (v 0), pair j (g (some none)) ∈ g (v 1) ∧ pair j (g none) ∈ g (v 2)) := by
    firstOrder
  exact mem_inter.mpr ⟨mem_powerset.mpr (by unfold Selected filterPairs; exact sep_subset),Long.filter_in m (m.product a p)
    t e (fun _ _ _ => Iff.rfl)⟩

theorem single (o : I.IsOrdinal) (e : Separated I P R F) (l : IsFunc I A L)
    (hq : q ∈ P) (hr : r ∈ P) (u : pair a q ∈ Selected I A P L F)
    (v : pair b r ∈ Selected I A P L F) (w : Common P R q r) : a = b := by
  obtain ⟨_,i,d,y,k⟩ := pair_filterPairs.mp u
  obtain ⟨_,j,c,z,t⟩ := pair_filterPairs.mp v
  rcases (o.mem d).mem_trichotomous (o.mem c) with h|rfl|h
  · obtain ⟨x,m,s,n⟩ := w
    exact (e j c _ t i h _ hq k ⟨x,m,n,s⟩).elim
  · exact (l.2 _ d).unique y z
  exact (e i d _ k j h _ hr t w).elim

def Labels (I A P T x F : Z) := filterPairs (prod I A)
  (fun i a => ∃ q ∈ P, pair i q ∈ F ∧ pair (pair x a) q ∈ T)

theorem labels (m : ModelsZF M) (h : SmallChoice M δ) (d : Θ ∈ M) (l : α < δ)
    (a : A ∈ M) (p : P ∈ M) (t : T ∈ M) (j : x ∈ M) (f : F ∈ M)
    (v : IsFunc A₀ D F) (u : ∀ q ∈ D, q ∈ P ∧ ∃ y ∈ A, pair (pair x y) q ∈ T) :
    ∃ L ∈ M, IsFunc A₀ A L ∧ ∀ i ∈ A₀, ∀ y, pair i y ∈ L →
      ∀ q, pair i q ∈ F → pair (pair x y) q ∈ T := by
  have i := m.trans _ d (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  have e : InModel M ![P,F,x,T] := by intro k; fin_cases k; exact p; exact f; exact j; exact t
  let c := fun a : Fin 4 => some (some (some a))
  have r : Expressible (fun _ (g : Forcing.Three (Fin 4) → Z) =>
      ∃ q ∈ g (c 0), pair (g (some none)) q ∈ g (c 1) ∧
        pair (pair (g (c 2)) (g none)) q ∈ g (c 3)) := by
    apply Expressible.bounded
    exact Expressible.conj (by firstOrder) (Limit.pair_link _ _ _ _)
  have b : Labels A₀ A P T x F ∈ M :=
    Long.filter_in m (m.product i a) r e (fun _ _ _ => Iff.rfl)
  have s : ∀ y ∈ A₀, ∃ z, pair y z ∈ Labels A₀ A P T x F := by
    intro y k
    obtain ⟨q,g,_⟩ := v.2 y k
    obtain ⟨o,z,w,n⟩ := u _ (pair_mem_prod.mp (v.1 g)).2
    exact ⟨z,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,w⟩,q,o,g,n⟩⟩
  obtain ⟨L,k,n,o⟩ := h α l A a _ b (by unfold Labels filterPairs; exact sep_subset) s
  refine ⟨L,k,n,?_⟩
  intro y b z l q g
  obtain ⟨_,r,_,v',e⟩ := pair_filterPairs.mp (o l)
  rwa [(v.2 _ b).unique g v']

end
end CanonicalContinuum.Mixture
