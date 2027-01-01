import Continuum.SameCanonical
import Unified.Result
namespace CanonicalContinuum.Canonical
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Foundations UniversalDet.Foundations.Sealing UniversalDet.Foundations.Persist
open UniversalDet.Foundations.Berkeley UniversalDet.Successor
open CanonicalContinuum.Collapse CanonicalContinuum.Definition CanonicalContinuum.Geology
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q H D E S J : Z}
variable {α β κ ι δ η : UniversalDet.Ord}
local notation "A₁" => extension B G
local notation "C₁" => extension A₁ H

open UniversalDet.Companion
variable {Ω : Cardinal.{0}}

theorem ground_parameters (w : Integration.Joint Ω D K B) (u : Compared B C) :
    Unified.ParameterGames D C := by
  let T := fun z : Z => z.IsOrdinal ∨ z ∈ D
  have incl (z) (i : z.IsOrdinal) : T z := .inl i
  have old (z) (i : z ∈ C) (j : T z) := j.elim (u.transfer.old_ord i) (fun k => w.inner.sub k)
  intro X x ne A p n φ v h f
  have d : Def C T A := def_iff.mpr ⟨p.1,n,φ,v,fun i => u.shared.ground (w.inner.sub (h i)),
    fun i => .inr (h i),f⟩
  obtain ⟨a,y⟩ := pay_down w.zfc.1 u.shared (u.transfer.trace T incl old) (w.inner.sub x) p d
  obtain ⟨_,m,ψ,q,r,s,t⟩ := def_iff.mp y
  have b : InModel D q := by
    intro i
    rcases s i with o|z
    · have e := o.toZFSet_rank_eq
      exact e ▸ w.inner.ordinals _ (e.symm ▸ r i)
    exact z
  obtain ⟨k,g⟩ := Unified.parameterGames w X x ne A a m ψ q b t
  exact ⟨k,(u.outcomes (w.inner.sub x) a).2.2.1.mpr g⟩

theorem sequence_parameters (w : Integration.Joint Ω D K B) (u : Compared B C) :
    Unified.SequenceGames D C := by
  have e := Unified.sequenceGames w
  refine ⟨?_,?_,?_⟩
  · intro s h f
    exact e.1 s ((u.shared.lists w.zfc.1 s (fun i => w.inner.sub (f i))).mp h) f
  · intro X x a A p b c
    have pay : IsPayoff B X A := ⟨w.inner.sub p.1,p.2⟩
    exact ((u.outcomes (w.inner.sub x) pay).2.1 b).mpr (e.2.1 X x a A p b c)
  intro α h a A p s z i n φ v f r d
  have t : Def C (With (seqZ s)) A := def_iff.mpr ⟨p.1,n,φ,v,f,r,d⟩
  obtain ⟨_,q,_,k,_⟩ := u.transfer.paper w h a p s z (fun i' => (i i').2) t
  exact ⟨q,k⟩

theorem restored (w : Integration.Joint Ω D K B) :
    ∃ C, Compared B C ∧ D = (Berkeley.N C).carrier ∧ Identity B C ∧ HOD C = HOD B ∧
      UniversalOD C ∧ Unified.ParameterGames D C ∧ Unified.SequenceGames D C ∧
      (∀ α : UniversalDet.Ord, α.toZFSet ∈ C → 0 < α → ∀ A, IsPayoff C α.toZFSet A →
        ∀ s : ℕ → Z, seqZ s ∈ C → (∀ i, (s i).IsOrdinal) → Def C (With (seqZ s)) A →
        seqZ s ∈ D ∧ A ∈ D ∧ WinnerIn B α.toZFSet A ∧ WinnerIn C α.toZFSet A ∧
        (∀ i, Wins C α.toZFSet A i ↔ Wins B α.toZFSet A i)) := by
  obtain ⟨C,u⟩ := direct w.zfc w.countable w.exteriorLarge
  have e := stages_identity u.stages
  exact ⟨C,u,w.identity.trans (congrArg Expanded.carrier e.expanded),e,u.hod,
    u.determined.mpr w.determinate,ground_parameters w u,sequence_parameters w u,
    fun _ a p _ f _ h z t => u.transfer.paper w a p f _ h z t⟩

theorem from_vopenka (v : Vopenka Ω) :
    ∃ D K B C, Integration.Joint Ω D K B ∧ Compared B C ∧
      D = (Berkeley.N C).carrier ∧ Berkeley.N B = Berkeley.N C ∧
      CH C ∧ HOD C = HOD B ∧ UniversalOD C ∧
      Unified.ParameterGames D C ∧ Unified.SequenceGames D C := by
  obtain ⟨D,K,B,w⟩ := Unified.joint v
  obtain ⟨C,u,t,e,h,g,p,s,_⟩ := restored w
  exact ⟨D,K,B,C,w,u,t,e.expanded,u.ch,h,g,p,s⟩

end
end CanonicalContinuum.Canonical
