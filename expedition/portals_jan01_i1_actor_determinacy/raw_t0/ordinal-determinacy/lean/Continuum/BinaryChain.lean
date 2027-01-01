import Continuum.OppositeBits
namespace CanonicalContinuum.Binary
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
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)


theorem failure (m : ModelsZF M) (a : p ∈ P₀) (b : q ∈ P₀)
    (z : ¬ ∃ x ∈ against M Γ E₀ p, x ∈ q)
    (u : pair i x ∈ p) (v : pair i y ∈ q) : x = y := by
  by_contra h
  have r := (member.mp a).2.1 u
  have s := (member.mp b).2.1 v
  exact z ⟨_,mem_sep.mpr ⟨s,_,u,i,fst_in m.trans (m.trans _ (member.mp a).1 u),
    x,(pair_mem_prod.mp r).2,y,(pair_mem_prod.mp s).2,rfl,rfl,Ne.symm h⟩,v⟩

include w

theorem compatible (a : p ∈ P₀) (b : q ∈ P₀)
    (z : ¬ ∃ x ∈ against M Γ E₀ p, x ∈ q) :
    ∃ r ∈ P₀, relates R₀ r p ∧ relates R₀ r q := by
  obtain ⟨x,s,u,_⟩ := member.mp a
  obtain ⟨y,t,v,_⟩ := member.mp b
  have h : p ∪ q ∈ P₀ := by
    apply member.mpr
    refine ⟨w.model.un x y,fun _ r => (mem_union.mp r).elim (fun k => s k) (fun k => t k),
      ?_,union_small w a b⟩
    intro i l k o e
    rcases mem_union.mp o with r|r <;> rcases mem_union.mp e with d|d
    · exact u r d
    · exact failure w.model a b z r d
    · exact (failure w.model a b z d r).symm
    exact v r d
  exact ⟨_,h,reverse_mem.mpr ⟨h,a,fun _ i => mem_union.mpr (.inl i)⟩,
    reverse_mem.mpr ⟨h,b,fun _ i => mem_union.mpr (.inr i)⟩⟩

def Chain (M P R : Z) (δ : UniversalDet.Ord) :=
  ∀ F ∈ M, IsFunc δ.toZFSet P F →
    ∃ i ∈ δ.toZFSet, ∃ j ∈ δ.toZFSet, i ≠ j ∧ ∃ p, pair i p ∈ F ∧
      ∃ q, pair j q ∈ F ∧ ∃ r ∈ P, relates R r p ∧ relates R r q

theorem chain (l : Rows.Level M ε) (n : Next M γ δ) (o : δ < ε)
    (a : Lists M Γ (Arithmetic.SmallGraphs M Γ)) : Chain M P₀ R₀ δ := by
  intro F f e
  have m := w.model
  have c := short_choice m w.height l.dc
  obtain ⟨T,z,u,h⟩ := Isolation.table m c o n.mem w.row (base w).order.conditions f e
    (fun _ v => (member.mp v).2.2.2)
  by_contra k
  apply Isolation.bound m w.cardinal (Ordinal.omega0_pos.trans w.infinite)
    (l.dc _ w.below) z u a n
  intro i x
  obtain ⟨p,y,_⟩ := e.2 i x
  have q := (pair_mem_prod.mp (e.1 y)).2
  obtain ⟨b,v⟩ := small_against w q
  refine ⟨_,b,⟨fun _ t s => avoids (member.mp q).2.2.1 t ((h _ _ y _).mp s),?_⟩,v⟩
  intro j d g
  obtain ⟨r,s,_⟩ := e.2 j d
  have b := (pair_mem_prod.mp (e.1 s)).2
  by_contra t
  exact k ⟨i,x,j,d,g.symm,p,y,r,s,compatible w q b (by
    rintro ⟨a,w,e⟩
    exact t ⟨a,w,(h _ _ s _).mpr e⟩)⟩

omit w in
theorem after_two (d : Arithmetic.Double N V M γ δ ε) : Chain M P₀ R₀ δ := by
  obtain ⟨_,_,l,n,_,_,a,_⟩ := d.arithmetic
  exact chain d.ready l n d.second.ready.below a

end
end CanonicalContinuum.Binary
