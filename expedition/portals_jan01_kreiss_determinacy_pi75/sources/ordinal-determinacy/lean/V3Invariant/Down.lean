import V3Invariant.Result
import Continuum.PrefixHOD
import Foundations.ChangeOrder
import Continuum.Downward
import Continuum.ArbitraryTop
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
variable {r g Q E₀ : Z}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Referee

def Ghod (M : Z) := M.sep fun x=>∀ ⦃V⦄, Geology.Ground M V → x ∈ HOD V

theorem Ghod.self (m : ModelsZFC M) : Ghod M ⊆ HOD M :=
  fun _ h=>(mem_sep.mp h).2 (Validation.self m)

theorem Ghod.extension (v : Geology.Ground M V) : Ghod M ⊆ Ghod V := by
  intro x h
  exact mem_sep.mpr ⟨v.sub (mem_sep.mp h).1,fun _ e=>(mem_sep.mp h).2 (Composition.nested v e)⟩

theorem Situation.empty_interpretation (d : Situation M) (v : Geology.Ground M V) :
    Interprets M ∅ V ∅ := by
  have p := d.up v
  have a : IsPayoff (J M) Two ∅ := ⟨d.inner.zf.empty,fun _ i=>(notMem_empty _ i).elim⟩
  obtain ⟨B,b⟩ := d.interpret a v
  have e : B = ∅ := by
    obtain ⟨T,U,s,_,rfl⟩ := b
    ext y
    apply iff_of_false _ (notMem_empty _)
    intro w
    obtain ⟨_,q⟩ := mem_projection.mp w
    obtain ⟨z,rfl⟩ := q.play
    obtain ⟨_,o,_,l⟩ := s.pos.path p.m.1 v.sub (natZ_mem d.m.1 _) q
    obtain ⟨_,t,g,_⟩ := reflect_product d.m (natZ_mem d.m.1 _) o o s.pos.1 s.pos.1 l l
    exact notMem_empty _ ((s.yes _ t).mpr g)
  obtain rfl := e
  exact b

theorem I.ghod (d : Situation M) : I M ∅ ⊆ Ghod M := by
  intro x h
  refine mem_sep.mpr ⟨(mem_sep.mp h).1,?_⟩
  intro V v
  have p := d.up v
  have c : Definition.Class V IsOrdinal (J V) :=
    (Definition.Pred.of_code p.m.1 (Berkeley.inside_code ())).change
      (fun _ _=>Berkeley.inside_iff p.m.1)
  apply inner_hod (Berkeley.sub V) c
  have b := d.empty_interpretation v
  rw [← fixed_empty p.inner.zf]
  exact (mem_sep.mp h).2 v b

namespace Hereditarily

theorem reverse_def (m : ModelsZF M) (p : Def M IsOrdinal P) : Def M IsOrdinal (reverse P) := by
  have h : Expressible (fun _ (v : Option Unit → Z) =>
    ∃ a ∈ v (some ()), ∃ b ∈ v (some ()), v none = pair a b ∧ ∀ z ∈ b, z ∈ a) := by firstOrder
  have t : Definition.Class M IsOrdinal (reverse P) := by
    apply ((Definition.Pred.of_code m h).constants (f:=fun _=>P) (fun _=>p)).change
    intro v _
    rw [reverse,mem_sep]
    exact ⟨fun ⟨a,b,x,y,q,z⟩=>⟨mem_prod.mpr ⟨a,b,x,y,q⟩,a,b,x,y,q,fun _ i=>z _ i⟩,
      fun ⟨_,a,b,x,y,q,z⟩=>⟨a,b,x,y,q,fun _ i=>z i⟩⟩
  exact t.capture m (m.product p.1 p.1) sep_subset

theorem levy_def (m : ModelsZF M) (l : Λ ∈ M) : Def M IsOrdinal (levy κ) := by
  have e : ∀ i, Def M IsOrdinal (![omegaZ,Λ] i) := by
    intro i
    fin_cases i
    · exact parameter m.omega_mem (isOrdinal_toZFSet _)
    exact parameter l (isOrdinal_toZFSet _)
  have t : Definition.Class M IsOrdinal (levy κ) := by
    apply ((Definition.Pred.of_code m (levy_expressible (some 0) (some 1) none)).constants
      (f:=![omegaZ,Λ]) e).change
    intro v i
    exact (levy_iff m l (i ())).trans levy_mem.symm
  exact t.capture m (levy_in m l) (fun _ i=>i)

theorem collapse_down (m : ModelsZF M) (l : Λ ∈ M)
    (g : Generic M (levy κ) (reverse (levy κ)) G) : HOD (extension M G) ⊆ HOD M := by
  have b := levy_order m l
  have c : Cone.Decides M (levy κ) (reverse (levy κ)) ∅ G :=
    Cone.decides_of_homogeneous b (UniversalDet.Search.Code.Collapse.top κ)
    (UniversalDet.Search.Code.Collapse.homogeneous m l) g
  have t : Definition.Descent M (extension M G) IsOrdinal IsOrdinal := by
    apply Definition.descent b g c (levy_def m l) (reverse_def m (levy_def m l))
      (parameter m.empty (by simp))
    intro x i o
    apply parameter _ o
    rw [← o.toZFSet_rank_eq] at i ⊢
    exact old_ordinal b i
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro h
    have r := (od_iff.mp (HOD.od h))
    have a := old_ordinal b ((b.zf g).rankOrdinal r.1)
    have s : x ⊆ HOD M := fun _ i=>ih _ i (HOD.trans _ _ h i)
    apply Parameters.join_hod m _ s
    exact od_iff.mpr (t.subsets m r (m.rank_mem a) (fun _ i=>
      rankIn_iff.mpr ⟨(HOD.od (s i)).1,rank_lt_of_mem i⟩))

end Hereditarily
end
end V3Invariant
