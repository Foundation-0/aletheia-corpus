import V3Main.CrossCode
import Continuum.OwnLegal
import Continuum.Acquires
import V3Invariant.Positive
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
open UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
open CanonicalContinuum.Width CanonicalContinuum.Stationary CanonicalContinuum.Definition
open UniversalDet.Companion UniversalDet.Search.Code.Small CanonicalContinuum.Obstruction
open UniversalDet.ClubGame
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {κ η θ α β δ μ σ γ ρ ν : UniversalDet.Ord} {ι : Type} {φ : Form (Fin 2)}
local notation "V₁" => extension M G
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Σ₀" => σ.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "w₀" => omegaZ

namespace Across
variable {f₁ f₂ : Z → Z}
local notation "A₀" => α.toZFSet

/-- Adapt the shared club construction to questions about other grounds
    of an extension. A positive answer is tested by forcing below a condition. -/
structure Bundle (M J : Z) (μ : UniversalDet.Ord) : Prop where
  model : ModelsZFC M
  mem : J ∈ M
  big : Omega.Big M μ
  size : Lists M μ.toZFSet J

abbrev points (K H : Z) := cluster K (above K H)
local notation "Υ" => μ.toZFSet

theorem Bundle.find (d : Bundle V J μ) (b : Omega.Big V κ) (l : μ < κ)
    (c : Omega.Club V κ C) (φ : Form (Fin 2)) :
    ∃ H ∈ Thin V Υ Λ Λ, Queries (Possible φ) V J (Thin V Υ Λ Λ) Υ H ∧
      Omega.Club V κ (points Λ H) ∧ points Λ H ⊆ C := by
  have v := d.model
  have k := b.card.1
  have a := regular_tall v b
  have h := c.mem
  have c := (Omega.closed_iff c.mem).mpr c
  have co (x) (i : x ∈ Λ) : ∃ y ∈ Λ, pair x y ∈ ahead Λ C := by
    obtain ⟨y,j,u⟩ := c.2.1 x i
    exact ⟨y,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,u⟩⟩
  obtain ⟨F,f',fn,s'⟩ := Omega.select v k k (ahead_mem v.1 k h) co
  have n : (Λ).Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l⟩
  have l' := d.big
  have f := partial_thin v.1 l'.card.1 ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l'.uncountable⟩
    k k n f' fn.1 (isFunc_unique fn)
  obtain ⟨H,t,p,ask⟩ := Width.common v l' k k n (possible_code φ) d.mem d.size f
  obtain ⟨⟨_,r⟩,q⟩ := (thin_iff v.1 l'.card.1 k k n).mp t
  have g := above_mem v.1 k r
  have u := cluster_mem v.1 k g
  have next (x) (i : x ∈ Λ) : ∃ y ∈ Λ, pair x y ∈ above Λ H := by
    have z := slot_mem v.1 k r (v.1.trans _ k i)
    have t := (lists_iff v.1 d.big.card.1 z).mp (q _ i)
    obtain ⟨y,j,t⟩ := a.bound _ z sep_subset (higher t (Order.succ_le_iff.mpr l))
    obtain ⟨a₀,b₀,d₀⟩ := (isFunc_iff.mp fn).2.2 _ i
    have w := t (mem_sep.mpr ⟨b₀,p d₀⟩)
    have z' := (a.ord.mem j).mem_trans (pair_filterPairs.mp (s' d₀)).2.1 w
    exact ⟨y,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,z',
      fun _ a b => t (mem_sep.mpr ⟨a,b⟩)⟩⟩
  refine ⟨H,t,ask,(Omega.closed_iff u).mp (a.club v g next (fun _ _ _ _ w => (pair_filterPairs.mp w).2.1)),?_⟩
  intro y y'
  obtain ⟨j,b',d'⟩ := mem_sep.mp y'
  apply c.2.2 y j b'
  intro x i
  obtain ⟨y₀,y₁,z,z',t,w⟩ := d' _ i
  obtain ⟨s,s₁,s₂⟩ := (isFunc_iff.mp fn).2.2 _ (a.ord.mem_trans y₁ j)
  have b₀ := (pair_filterPairs.mp (s' s₂)).2
  have q' := (a.ord.mem j).mem_trans ((pair_filterPairs.mp w).2.2 _ s₁ (p s₂)) z'
  exact ⟨s,q',((a.ord.mem j).mem q').mem_trans t b₀.1,b₀.2⟩

theorem Bundle.meets (d : Bundle M J μ) (b : Omega.Big M κ) (l : μ < κ)
    (φ : Form (Fin 2)) : OwnMoves.MeetsClubs M (book φ M Υ Λ J) κ := by
  intro C c
  obtain ⟨H,h,q,v,s⟩ := d.find b l c φ
  obtain ⟨f,t⟩ := Cone.listing d.model b v
  have w (n : ℕ) := sub b.uncountable.le (natZ_in_omega n)
  let x : Play (Letter Λ) := fun n => ⟨f (natZ n),t.mem (w n)⟩
  have r : playZ x = graphOn omegaZ f := by
    ext j
    constructor
    · intro i
      obtain ⟨n,rfl⟩ := mem_range.mp i
      exact pair_graphOn.mpr ⟨natZ_in_omega n,rfl⟩
    intro i
    obtain ⟨a,u,rfl⟩ := mem_graphOn.mp i
    obtain ⟨n,rfl⟩ := omegaZ_cases u
    exact mem_range.mpr ⟨n,rfl⟩
  have m := d.model.1
  have z : playZ x ∈ M := r.symm ▸ m.restrictGraph t.graph m.omega_mem (sub b.uncountable.le)
  refine ⟨x,z,?_,fun i j a => t.inc _ (w i) _ (w j) (natZ_lt.mpr a),
    fun n => s (t.maps _ (w n))⟩
  refine mem_sep.mpr ⟨all_sequences x z,H,h,q,_,v.mem,derived.mpr rfl,t.club,_,t.graph,
    (enum_iff m b.card.1 v t.graph).mpr ⟨_,t,rfl⟩,?_⟩
  rw [r]
  intro i a y _ p
  exact pair_graphOn.mpr ⟨sub b.uncountable.le a,(pair_graphOn.mp p).2⟩

theorem book_sub {x₁ : Play (Letter Λ)} (v : ModelsZF V) (n : ModelsZFC N) (k : Λ ∈ V) (b : Omega.Big N κ)
    (p : playZ x₁ ∈ book φ V I Λ J)
    (h : ∀ H ∈ Thin V I Λ Λ, Queries (Possible φ) V J (Thin V I Λ Λ) I H → H ∈ N) :
    playZ x₁ ∈ N := by
  obtain ⟨_,H,a,e,C,c,u,o,f,i,j,r⟩ := mem_sep.mp p
  obtain rfl := derived.mp u
  have cn := cluster_mem n.1 b.card.1 (above_mem n.1 b.card.1 (h _ a e))
  obtain ⟨g,d⟩ := Cone.listing n b ((Omega.closed_iff cn).mp o)
  obtain ⟨l,t,rfl⟩ := (enum_iff v k ((Omega.closed_iff c).mp o) i).mp j
  have q : playZ x₁ = graphOn w₀ g := by
    ext y
    constructor
    · intro u
      obtain ⟨m,rfl⟩ := mem_range.mp u
      have z := (pair_graphOn.mp (r _ (natZ_in_omega m) _ (x₁ m).property
        ((at_nat x₁ m).mpr rfl))).2
      exact pair_graphOn.mpr ⟨natZ_in_omega _,z.trans (rigid t d (sub b.uncountable.le (natZ_in_omega m)))⟩
    intro u0
    obtain ⟨z,u,rfl⟩ := mem_graphOn.mp u0
    obtain ⟨m,rfl⟩ := omegaZ_cases u
    have a := (pair_graphOn.mp (r _ u _ (x₁ m).property ((at_nat x₁ m).mpr rfl))).2
    exact (at_nat x₁ _).mpr (a.trans (rigid t d (sub b.uncountable.le u)))
  rw [q]
  exact n.1.restrictGraph d.graph n.1.omega_mem (sub b.uncountable.le)

end Across
end
end V3Main
