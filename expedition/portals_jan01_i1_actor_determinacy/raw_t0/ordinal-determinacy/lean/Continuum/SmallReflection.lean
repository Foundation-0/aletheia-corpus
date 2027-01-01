import Continuum.OppositeSeeds
namespace CanonicalContinuum.Seeds
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
variable {s : OrdinaryTower M δ}
local notation "F₀" => Long.lists M Λ E
local notation "C₀" => trace M Λ
variable {q : Cross.Supported M δ} {e r : Z}
local notation "X₀" => q.f.support
local notation "U₀" => CountableIn M X₀
local notation "h₀" => q.f.graph
namespace Point
variable (p : Point M α δ s)
include p

theorem converse (ref : Reflects M Λ) (her : Cross.AllHereditary s)
    (y : E ∈ M) (h : Fixed s E) (a : S ∈ M) (l : S ⊆ E)
    (t : ∀ f ∈ F₀, Constant (score s Λ) f → Hit E C₀ f S) :
    Fixed s S := by
  suffices sub : ∀ i j, (s.images i).map S ⊆ (s.images j).map S from
    fun i j => ZFSet.ext fun _ => ⟨fun k => sub i j k,fun k => sub j i k⟩
  intro i j z w
  by_contra b
  have m := p.model.1
  have u := image_sub m (s.images i) a y l w
  have c : z.rank.toZFSet ∈ M := by
    apply old_ordinal s.base (g := s.filters i)
    have q := (s.images i).trans _ ((s.images i).elem.maps y) u
    rw [((maps_ordinal (s.images i).elem m.trans (s.images i).trans y
      (isOrdinal_toZFSet η)).mem u).toZFSet_rank_eq]
    exact s.target i q
  obtain ⟨q,_,r,o⟩ := her _ c
  have eq := ((maps_ordinal (s.images i).elem m.trans (s.images i).trans y
    (isOrdinal_toZFSet η)).mem u).toZFSet_rank_eq
  rw [eq] at r
  have v : ∀ k, z ∈ (s.images k).map E := fun k => by rw [h k i]; exact u
  obtain ⟨D,d,en,⟨k,x,hx,g,e⟩,n,x',_,g',e'⟩ :=
    p.opposed (q := q) ref y a r v i j w b
  have ne : (E : Z).Nonempty := by
    have code : Expressible (fun _ (v : Fin 1 → Z) => ∃ t ∈ v 0, t = t) := by firstOrder
    have w : InModel M ![E] := by intro t; fin_cases t; exact y
    obtain ⟨t,j,_⟩ := (code.transfer (s.images i).elem m.trans (s.images i).trans _ w).mpr ⟨z,u,rfl⟩
    exact ⟨t,j⟩
  obtain ⟨f,r,c,pf⟩ := p.smaller y ne h d en o k hx g
  have funs (i : s.Index) := lift m (s.images i) (countable_in m q.f.inside) q.hy q.vis q.f.fn
  rcases (p.hits y r a).mp (t _ r c) with aa|bb
  · exact e' (isFunc_unique (funs n) (pf n) g' ▸ aa n)
  exact bb k (isFunc_unique (funs k) g (pf k) ▸ e)

end Point

theorem criterion (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (a : Next M Ordinal.omega0 α)
    (ref : Reflects M Λ) (y : E ∈ M) : Criterion M Λ E := by
  obtain ⟨δ,w,sc⟩ := unb _ a.mem
  have supply := Concrete.tower_theorem _ m cnt unb
  obtain ⟨s,h⟩ := supply _ sc
  have p : Point M α δ s := ⟨m,a,sc.2.1.limit m.1 sc.1.le,w⟩
  have z := h.2.1 _ y (isOrdinal_toZFSet η)
  refine ⟨_,_,p.scores cnt ref h.1 y z,fun S b l => ?_⟩
  have o : OrdSet M S := ⟨b,fun _ t => (isOrdinal_toZFSet η).mem (l t)⟩
  rw [Berkeley.mem_sets,and_iff_right ⟨l,b⟩,Cross.canonical_iff m cnt unb supply.hereditary
    sc s h.1.reps o]
  exact ⟨p.fixed_test y b,p.converse ref h.1 y z b l⟩

end
end CanonicalContinuum.Seeds
