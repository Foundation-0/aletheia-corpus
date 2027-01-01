import Foundations.ProgramCertificate

/-! Decode and certify the term evaluation table against the full
first-order construction of the elementary shift. -/
namespace UniversalDet.Foundations.Program
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
variable {l : Z → Z}
open Lift

theorem link_iff (m : ModelsZF P) (d : Scale Q I R J j)
    (g : graphOn (ambient Q I) j ∈ P) (f k : Point Q I J) :
    Lift.link P ![Q,I,J,graphOn (ambient Q I) j] k.code f.code ↔ Lift.Belongs j f k := by
  rw [← d.rel_iff m g f k]
  exact ⟨fun h => relation_iff.mpr ⟨k.mem,f.mem,h⟩,fun h => (relation_iff.mp h).2.2⟩

theorem collapse_of (d : Built P Q I R J j D l) (g : graphOn (ambient Q I) j ∈ P) :
    Program.Collapse P Q I J (graphOn (ambient Q I) j) (terms Q I J) D (graphOn (terms Q I J) l) := by
  let b := d.values
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro z t
    obtain ⟨_,i,rfl⟩ := mem_graphOn.mp t
    obtain ⟨_,rfl⟩ := point_of i
    exact pair_mem_prod.mpr ⟨i,b.maps _⟩
  · intro p i
    exact ⟨_,pair_graphOn.mpr ⟨i,rfl⟩,fun _ h => (pair_graphOn.mp h).2⟩
  · intro y i
    obtain ⟨f,rfl⟩ := (b.range _).mp i
    exact ⟨_,f.mem,pair_graphOn.mpr ⟨f.mem,rfl⟩⟩
  intro p i x _ h y _
  obtain ⟨f,rfl⟩ := point_of i
  obtain rfl := (pair_graphOn.mp h).2
  constructor
  · intro v
    obtain ⟨a,w,rfl⟩ := (b.members f _).mp v
    exact ⟨_,a.mem,(link_iff d.model.1 b.toScale g a f).mpr w,pair_graphOn.mpr ⟨a.mem,rfl⟩⟩
  rintro ⟨_,l,u,v⟩
  obtain ⟨a,rfl⟩ := point_of l
  exact (b.members f _).mpr ⟨_,(link_iff d.model.1 b.toScale g a f).mp u,(pair_graphOn.mp v).2.symm⟩

theorem decode_collapse (m : ModelsZFC P) (d : Scale Q I R J j)
    (q : Q ∈ P) (z : J ∈ P) (a : D ∈ P)
    (g : graphOn (ambient Q I) j ∈ P) (b : L ∈ P)
    (h : Program.Collapse P Q I J (graphOn (ambient Q I) j) (terms Q I J) D L) :
    ∃ l, L = graphOn (terms Q I J) l ∧ Built P Q I R J j D l := by
  obtain ⟨l,rfl,u⟩ := function_graph h.1
  refine ⟨l,rfl,⟨d,?_,?_⟩,m,q,z,a,b⟩
  · intro x
    constructor
    · intro i
      obtain ⟨_,k,w⟩ := h.2.1 _ i
      obtain ⟨f,rfl⟩ := point_of k
      exact ⟨f,(pair_graphOn.mp w).2.symm⟩
    rintro ⟨f,rfl⟩
    exact u _ f.mem
  intro f x
  have i := u _ f.mem
  have t := h.2.2 _ f.mem _ i (pair_graphOn.mpr ⟨f.mem,rfl⟩)
  constructor
  · intro w
    obtain ⟨_,k,r,s⟩ := (t _ (m.1.trans _ (m.1.trans _ a i) w)).mp w
    obtain ⟨v,rfl⟩ := point_of k
    exact ⟨v,(link_iff m.1 d g v f).mp r,(pair_graphOn.mp s).2.symm⟩
  rintro ⟨r,y,rfl⟩
  exact (t _ (m.1.trans _ a (u _ r.mem))).mpr ⟨_,r.mem,(link_iff m.1 d g r f).mpr y,
    pair_graphOn.mpr ⟨r.mem,rfl⟩⟩

end
end UniversalDet.Foundations.Program
