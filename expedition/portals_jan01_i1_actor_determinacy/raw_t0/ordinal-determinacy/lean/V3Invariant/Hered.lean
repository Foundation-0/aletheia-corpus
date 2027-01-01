import V3Invariant.Relation
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing

/-- The hereditary-size cut in M. A transitive witness includes the point as
    an element. Its listing is required to belong to M. -/
def Hered (M K : Z) : Z := M.sep fun x =>
  ∃ X ∈ M, X.IsTransitive ∧ x ∈ X ∧ Lists M K X

theorem I.listing (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Δ)
    (x : X ∈ Hod M A) (t : X.IsTransitive) (u : Lists (Hod M A) Δ X) :
    X ∈ I M A ∧ Lists (I M A) Δ X := by
  have m := (d.hod a.1).1
  have n := (zfc d w a).1
  by_cases e : X.Nonempty
  · obtain ⟨F,f,g,r⟩ := u
    have b := d.ord (A:=A) l.old l.ord
    obtain ⟨L,h,y⟩ := UniversalDet.Columns.total m b x e f g r
    obtain ⟨R,i,s,p⟩ := present m b t h y
    obtain ⟨z,v⟩ := p.recover n (ordinal d l.old l.ord) (relation d w a l i s)
    exact ⟨z,L,v,isFunc_unique y.1,y.2⟩
  have eq : X = ∅ := by
    ext y
    exact iff_of_false (fun h=>e ⟨_,h⟩) (notMem_empty _)
  subst X
  exact ⟨n.empty,(Lists.idle n n.empty).adjust (empty_subset _) (empty_subset _)⟩

theorem I.hereditary (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Δ) :
    Hered (Hod M A) Δ = Hered (I M A) Δ := by
  ext x
  simp only [Hered,mem_sep]
  constructor
  · rintro ⟨_,X,h,t,v,u⟩
    obtain ⟨r,b⟩ := listing d w a l h t u
    exact ⟨transitive d a _ r v,X,r,t,v,b⟩
  rintro ⟨y,X,h,t,v,F,f,u⟩
  exact ⟨sub d a y,X,sub d a h,t,v,F,sub d a f,u⟩

theorem I.successor (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Δ) :
    ∃ η, Next (Hod M A) δ η ∧ Next (I M A) δ η := by
  have m := (d.hod a.1).1
  obtain ⟨η,p⟩ := next_exists m (d.ord l.old l.ord)
  refine ⟨η,p,ordinal d (Berkeley.sub _ (Parameters.sub p.mem)) (isOrdinal_toZFSet _),?_,?_⟩
  · rintro ⟨F,f,g⟩
    exact p.large ⟨F,sub d a f,g⟩
  intro β b
  exact (listing d w a l (Limit.Packing.low m p.mem b)
    (isOrdinal_toZFSet _).isTransitive (p.small _ b)).2

theorem I.preserve (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Δ)
    (v : Geology.Ground M V) (i : Interprets M A V B) (q : OmegaOne V Δ) :
    Hered (Hod M A) Δ = Hered (Hod V B) Δ ∧
    ∃ η, Next (Hod M A) δ η ∧ Next (Hod V B) δ η := by
  obtain ⟨E,⟨j,c⟩,_⟩ := d.parameter a v
  obtain rfl := j.unique v i
  have r := d.up v
  have u := ta d.m d.cnt d.u w v
  have t := eq d w a v i
  refine ⟨by rw [hereditary d w a l,hereditary r u c q,t],?_⟩
  obtain ⟨η,h,e⟩ := successor d w a l
  obtain ⟨β,g,b⟩ := successor r u c q
  rw [t] at e
  have f : η = β := le_antisymm
    (le_of_not_gt (fun o=>b.large (e.small _ o)))
    (le_of_not_gt (fun o=>e.large (b.small _ o)))
  exact ⟨η,h,f.symm ▸ g⟩

end
end V3Invariant
