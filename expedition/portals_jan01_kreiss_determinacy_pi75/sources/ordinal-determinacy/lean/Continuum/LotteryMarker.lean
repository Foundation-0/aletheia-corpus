import Continuum.LotteryTuple
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Validation
variable {u' t' P' R' L' : Z}
local notation "O₀" => lot L
local notation "R₁" => prior L
variable {d : Bool} {J₀ : Z} {v : Env (Fin n)}
local notation "F₁" => prod (insert s (∅ : Z)) G

theorem tuple_marker (g : Generic N P R G) (a : Class M IsOrdinal N) (c : N ⊆ M)
    (φ : Form (Option (Fin n))) (w : InModel N v)
    (e : ∀ y ∈ M, Holds M φ (bindVar y v) ↔ y = t)
    {F : Fin n → Z → Z → Prop} (h : ∀ j, Marker M N R G (v j) (F j)) :
    Marker M N R G t (Names M N φ F) := by
  refine ⟨names_pred φ h a c,?_,?_⟩
  · rintro x y b l ⟨u,i,k,j⟩
    exact ⟨u,i,k,fun p => (h p).lower _ _ _ l (j p)⟩
  intro y i
  constructor
  · intro k
    obtain ⟨x,b,d⟩ := simultaneous g (S := fun j x => F j x (v j))
      (fun j => ((h j).value _ (w j)).mp rfl)
      (fun j _ _ => (h j).lower _ _ _)
    exact ⟨_,b,v,w,(e y (c i)).mpr k,d⟩
  rintro ⟨x,b,u,l,q,r⟩
  have z₀ : u = v := funext fun j => ((h j).value _ (l j)).mpr ⟨_,b,r j⟩
  rw [z₀] at q
  exact (e y (c i)).mp q

structure Session (M N T L s P R G t u : Z) : Prop where
  core : Core M N
  description : Class M IsOrdinal N
  level : L ∈ N
  known : OD M L
  trans : L.IsTransitive
  tag : s ∈ L
  site : Site L s P R t u
  filter : Generic N P R G
  check : u ∈ G
  family : T ∈ N
  unique : UniqueValues (val G t)
  covers : ∀ x ∈ T, ∃ i ∈ N, i.IsOrdinal ∧ pair i x ∈ val G t

namespace Session
variable (d₀ : Session M N T L s P R G t u)
include d₀

theorem generic : Generic N O₀ R₁ F₁ :=
  d₀.site.generic d₀.trans d₀.tag d₀.core.inner d₀.level d₀.filter

theorem parameter_marker (i : x ∈ M) (a : Params T x) :
    x ∈ N ∧ ∃ D, Marker M N R₁ F₁ x D := by
  have c := d₀.core
  rcases a with o|b
  · refine ⟨c.contains (ordinal_hod c.ambient i o),fun _ y => y = x,?_,fun _ _ _ _ k => k,?_⟩
    · intro ι p y
      exact (parameter (T := IsOrdinal) i o).2.relabel (fun _ => y)
    intro y _
    obtain ⟨p,k⟩ := d₀.generic.nonempty
    exact ⟨fun e => ⟨_,k,e⟩,fun ⟨_,_,e⟩ => e⟩
  obtain ⟨j,l,o,h⟩ := d₀.covers _ b
  refine ⟨c.inner.trans _ d₀.family b,fun p y => Seen true N L p j y,?_,?_,?_⟩
  · intro ι p y
    exact (seen_pred c d₀.description d₀.level d₀.known true (some p) none (some y)).fix
      (parameter (c.inside l) o)
  · exact fun _ _ _ r => seen_mono c.inner d₀.level d₀.trans r
  intro y e
  rw [← seen_iff c.inner d₀.level d₀.trans d₀.tag d₀.site d₀.filter d₀.check l e]
  exact ⟨fun k => k.symm ▸ h,fun k => d₀.unique k h⟩

theorem marker (a : Def M (Params T) x) : ∃ D, Marker M N R₁ F₁ x D := by
  obtain ⟨_,_,φ,v,l,h,e⟩ := def_iff.mp a
  have b (i) := d₀.parameter_marker (l i) (h i)
  choose F k using fun i => (b i).2
  exact ⟨_,tuple_marker d₀.generic d₀.description d₀.core.inside φ (fun i => (b i).1) e k⟩

end Session

end
end CanonicalContinuum.Parameters
