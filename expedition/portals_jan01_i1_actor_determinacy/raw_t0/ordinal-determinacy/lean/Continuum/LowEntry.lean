import Continuum.LowSupport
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


include w

theorem union_small (h : p ∈ P₀) (k : q ∈ P₀) :
    SmallDomain M γ ((p ∪ q : Z) : Set Z) := by
  let r : Iteration.Row {s | SmallDomain M γ s} := ⟨M,w.model,γ,
    Ordinal.omega0_pos.trans w.infinite,w.row,short_choice w.model w.row w.dc,
    w.regular,w.rectangles,fun _ => Iff.rfl⟩
  have a : (2 : UniversalDet.Ord) < γ := by
    have l := Ordinal.natCast_lt_omega0 (2 : ℕ)
    rw [Nat.cast_ofNat] at l
    exact l.trans w.infinite
  exact r.two_domains (X := p) (Y := q) a (member.mp h).1 (member.mp k).1
    (member.mp h).2.2.2 (member.mp k).2.2.2 (fun _ i => mem_union.mp i)

theorem one (d : t ∈ Graph Γ E₀) : ({t} : Z) ∈ P₀ := by
  have m := w.model
  have k := m.trans _ (graph_mem m w.row w.height) d
  apply member.mpr
  refine ⟨m.sing k,fun _ i => (mem_singleton.mp i).symm ▸ d,?_,Ω₀,w.infinite,
    (Star.Iterate.labels m m.omega_mem le_rfl).sing k⟩
  intro i x y a b
  exact (pair_inj.mp ((mem_singleton.mp a).trans (mem_singleton.mp b).symm)).2

theorem combine (a : p ∈ P₀) (b : q ∈ P₀)
    (u : ∀ i x y, pair i x ∈ p → pair i y ∈ q → x = y) : p ∪ q ∈ P₀ := by
  obtain ⟨h,v,s,_⟩ := member.mp a
  obtain ⟨k,l,t,_⟩ := member.mp b
  apply member.mpr
  refine ⟨w.model.un h k,fun _ i => (mem_union.mp i).elim (fun r => v r) (fun r => l r),
    ?_,union_small w a b⟩
  intro i x y g e
  rcases mem_union.mp g with j|j <;> rcases mem_union.mp e with r|r
  · exact s j r
  · exact u i x y j r
  · exact (u i y x r j).symm
  exact t j r

theorem add (k : p ∈ P₀) (h : b ∈ E₀) (r : b ∉ Γ) (s : a ∈ b) :
    ∃ q ∈ P₀, relates R₀ q p ∧ ∃ i ∈ Γ, pair (pair b i) a ∈ q := by
  obtain ⟨β,d,v⟩ := bound w k
  have l := Ordinal.toZFSet_mem_toZFSet_iff.mpr d
  have e := one w ((cell (isOrdinal_toZFSet ε).isTransitive).mpr ⟨h,r,l,s⟩)
  have q := combine w k e (by
    intro i x y j t
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (mem_singleton.mp t)
    exact (ZFSet.mem_irrefl _ (v _ _ _ j)).elim)
  exact ⟨_,q,reverse_mem.mpr ⟨q,k,fun _ z => mem_union.mpr (.inl z)⟩,
    _,l,mem_union.mpr (.inr (mem_singleton.mpr rfl))⟩

end
end CanonicalContinuum.Low
