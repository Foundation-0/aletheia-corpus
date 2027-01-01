import Continuum.IsolationStop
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

def Separates (M I J T t B : Z) :=
  (∀ x ∈ B, ¬ Has M I T t x) ∧ ∀ j ∈ J, j ≠ t → ∃ x ∈ B, Has M I T j x

theorem at_stop (j : J.IsOrdinal) (u : UniqueValues T) (v : t ∈ J)
    (r : Separates M I J T t B)
    (e : ∀ a ∈ A, ∀ y, pair a y ∈ H → Hit M I J T B H a y)
    (f : ¬ ∃ y ∈ prod J I, Hit M I J T B H A y) :
    First M I T H A t := by
  have a : Avoid M I T H A t := by
    intro i l y _ p x _ q
    obtain ⟨z,h,s⟩ := (e _ l y p).2
    obtain rfl := u s q
    exact r.1 _ h
  obtain ⟨x,⟨l,p⟩,d⟩ := ZFSet.mem_wf.has_min {x | x ∈ J ∧ Avoid M I T H A x} ⟨t,v,a⟩
  have z : First M I T H A x := ⟨p,fun i h g => d i ⟨j.mem_trans h l,g⟩ h⟩
  by_cases k : x = t
  · exact k ▸ z
  obtain ⟨b,h,i,w,y,_,rfl,q⟩ := r.2 x l k
  exact (f ⟨_,pair_mem_prod.mpr ⟨l,w⟩,⟨x,l,i,w,rfl,z⟩,b,h,q⟩).elim

theorem certificate (m : ModelsZF M) (c : CardinalIn M γ) (j : J ∈ M) (o : J.IsOrdinal)
    (z : T ∈ M) (u : UniqueValues T) (v : t ∈ J) (b : B ∈ M)
    (r : Separates M Γ J T t B) (s : SmallDomain M γ (B : Set Z))
    (l : 0 < γ) (d : HistoryDC M γ) :
    ∃ F ∈ M, ∃ A ∈ Γ, ∃ H ∈ M, Certificate M Γ J T H A F t := by
  obtain ⟨H,h,e,q⟩ := play m c.1 j z b ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l⟩ ⟨_,v⟩ d
  obtain ⟨A,a,k,n⟩ := earliest m c z b s h e q
  have y := at_stop o u v r k n
  have g := isOrdinal_toZFSet γ
  have p := take_function e (g.isTransitive _ a)
  have w := m.trans _ c.1 a
  have i := take_mem m w h
  have t' (D) (s' : D ⊆ A) (x) : First M Γ T H D x ↔ First M Γ T (takeBelow A H) D x :=
    same_prefix (fun _ v _ => ⟨fun z => take_pair.mpr ⟨z,s' v⟩,fun z => (take_pair.mp z).1⟩)
  refine ⟨_,code_mem m c.1 j i w,A,a,_,i,p,projected p,(t' A (fun _ z => z) _).mp y,?_⟩
  intro x f
  obtain ⟨v,p',_⟩ := e.2 _ (g.mem_trans f a)
  have m₁ := snd_in m.trans (m.trans _ h p')
  obtain ⟨⟨j',l,i',b,rfl,o'⟩,_⟩ := k x f v p'
  have y' := take_pair.mpr ⟨p',f⟩
  exact ⟨j',l,i',b,_,m₁,rfl,y',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨f,b⟩,
    _,pair_mem_prod.mpr ⟨l,b⟩,y',j',l,rfl⟩,(t' x ((g.mem a).isTransitive _ f) _).mp o'⟩

theorem bound (m : ModelsZF M) (c : CardinalIn M γ) (l : 0 < γ) (d : HistoryDC M γ)
    (z : T ∈ M) (u : UniqueValues T) (a : Lists M Γ (SmallGraphs M Γ)) (n : Next M γ δ)
    (e : ∀ t ∈ Θ, ∃ B ∈ M, Separates M Γ Θ T t B ∧ SmallDomain M γ (B : Set Z)) : False := by
  have w := enumerate m c.1 n.mem z (isOrdinal_toZFSet _) (isOrdinal_toZFSet _) (by
    intro t h
    obtain ⟨B,b,r,s⟩ := e _ h
    exact certificate m c n.mem (isOrdinal_toZFSet _) z u h b r s l d)
  exact n.large (a.chain w m c.1 (graphs_mem m c.1) n.mem)

end
end CanonicalContinuum.Isolation
