import Continuum.LotteryRead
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

/-- The enumeration is needed only at the given generic. No uniform decision
or top condition is part of the input. -/
theorem enumeration (b : Base N P R) (g : Generic N P R G) (k : T ∈ N)
    (v₀ : ModelsZFC (extension N G)) :
    ∃ t ∈ N, UniqueValues (val G t) ∧ ∀ x ∈ T, ∃ i ∈ N, i.IsOrdinal ∧ pair i x ∈ val G t := by
  have h := b.ground g (b.model.adjoin b.model.empty k)
  have a : (insert (∅ : Z) T).Nonempty := ⟨_,mem_insert _ _⟩
  obtain ⟨δ,l⟩ := Collapse.size_exists v₀ h a
  obtain ⟨F,f,⟨e,w⟩,_⟩ := l.bijection v₀ h a
  obtain ⟨t,i,rfl⟩ := (eval_extension _ _ _).mp f
  refine ⟨_,i,isFunc_unique e,?_⟩
  intro x hx
  obtain ⟨j,kj,r⟩ := w x (mem_insert_of_mem _ hx)
  exact ⟨_,b.model.trans _ (Successor.old_ordinal b l.mem) kj,(isOrdinal_toZFSet _).mem kj,r⟩

theorem Core.reduction (c : Core M N) (a : Class M IsOrdinal N) (k : T ∈ N)
    (f : ∀ x ∈ N, Def M (Params T) x) (b : Base N P R) (g : Generic N P R G)
    (v₀ : ModelsZFC (extension N G)) : Geology.Ground (HOD M) (extension N G) := by
  obtain ⟨t,i,h,e⟩ := enumeration b g k v₀
  obtain ⟨u,j⟩ := g.nonempty
  obtain ⟨L,l,o,z₀,s,w,d'⟩ := c.room a b i (b.point (g.cond _ j))
  have r : Session M N T L s P R G t u := ⟨c,a,l,o,z₀,w,d',g,j,k,h,e⟩
  exact d'.conclude c l o z₀ w g v₀ (r.reads f)

/-- Note 317. The set of allowed parameters may even be empty. -/
theorem ground317 (m : ModelsZF M) (a : OD M T) (k : T ∈ hereditary M T)
    (b : Base (hereditary M T) P R) (g : Generic (hereditary M T) P R G)
    (v₀ : ModelsZFC (extension (hereditary M T) G)) :
    Geology.Ground (HOD M) (extension (hereditary M T) G) :=
  (core m a).reduction (description m (od_iff.mp a)) k (fun _ => definable m) b g v₀

theorem missing317 (m : ModelsZF M) (a : OD M T) (k : T ∈ hereditary M T)
    (b : Base (hereditary M T) P R) (g : Generic (hereditary M T) P R G)
    (v₀ : ModelsZFC (extension (hereditary M T) G))
    (h : x ∈ hereditary M T) (p : x ⊆ omegaZ) (r : x ∉ HOD M) :
    ¬ Obstruction.Often (extension (hereditary M T) G) ∧
    ¬ UniversalOD (extension (hereditary M T) G) := by
  have u := Obstruction.fails_of_new_real (ground317 m a k b g v₀) (b.ground g h) p r
  exact ⟨u,fun e => u (Obstruction.often v₀ e)⟩

end
end CanonicalContinuum.Parameters
