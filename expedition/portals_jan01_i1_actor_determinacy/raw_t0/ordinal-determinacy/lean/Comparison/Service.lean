import Comparison.Visit

/-! One game in a countable hull satisfies all scheduled extension
requirements. The final index and sequence need not be hull elements. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tape
namespace Tuples
variable {R S P n k j x y p q r l G O E N : Z} {w : Weak.Program D X}

def Service (D I Y U H : Z) := ∀ A ∈ H, A ∈ moves D I Y U →
    ∃ b f, Witness D I Y U H A b f

theorem service_for (d : Arena D I Y U)
    {w : Weak.Program D (moves D I Y U)} (win : w.Wins .second (game D I Y U)) :
    Prepare D (fun _ H => Service D I Y U H) := by
  have m := d.zf
  have dc := d.dc
  have hx := moves_mem d
  have hg := links_mem d
  apply (Prepare.both m dc (Prepare.referee m dc hx w)
    (Prepare.both m dc (Prepare.naturals m) (Prepare.named m hg))).refine_of
  rintro M hm tr H hh c ⟨⟨q,av⟩,o,inH⟩ A ha hA
  have sub := (countable_parts hh).2
  let J := tasks D I Y U H
  let C := H ∩ moves D I Y U
  let B := H ∩ w.state
  have hJ : J ∈ D := m.intersection (countable_parts hh).1 (m.power _ hg)
  have gJ : links D I Y U ∈ J := mem_inter.mpr ⟨inH,mem_powers.mpr ⟨hg,fun _ k => k⟩⟩
  obtain ⟨F,hf,fair⟩ := schedule m hh o hJ (fun _ k => (mem_inter.mp k).1) gJ
  have hb : B ∈ D := (countable_parts (trace_small m w.states hh)).1
  have hc : C ∈ D := (countable_parts (trace_small m hx hh)).1
  have ready : Setup D B C A (links D I Y U) J F := by
    refine ⟨m,dc,hb,hc,mem_inter.mpr ⟨ha,hA⟩,hg,hJ,hf,fair.1,?_,
      fun _ h => (mem_powers.mp (mem_inter.mp h).2).2⟩
    intro R hr
    obtain ⟨rh,r⟩ := mem_inter.mp hr
    obtain ⟨S,e⟩ := advance d r
    exact local_reply tr sub c inH (fun _ k => k) rh e
  obtain ⟨y,hy,ok,dir⟩ := ready.play q av
  have s : B ⊆ w.state := fun _ k => (mem_inter.mp k).2
  have t : C ⊆ moves D I Y U := fun _ k => (mem_inter.mp k).2
  have result := finish m hx hb hc win s t y hy ok
  let x := visible y
  let full : Play (Letter (moves D I Y U)) := fun i => incl t (x i)
  have g := directed_grows fair dir
  obtain ⟨sh,r⟩ := second (x := full) m (visible_mem m hb hc y hy) result g
  exact visit d hm tr sub c fair dir g sh r

theorem service (d : Arena D I Y U) (ta : Weak.Universal D) :
    Prepare D (fun _ H => Service D I Y U H) := by
  obtain ⟨w,win⟩ := nonempty_wins d ta
  exact service_for d win

theorem Witness.fresh (v : Witness D I Y U H A b f)
    (ht : T ∈ H) (sub : T ⊆ links D I Y U) (k : ℕ)
    (total : ∀ n : ℕ, k ≤ n → ∀ R ∈ H, R ∈ moves D I Y U →
      Arity I Y (Positions D Y) (natZ n) R →
      (∀ i ∈ I, ∀ t ∈ Positions D Y, pair i t ∈ R → Fits (Positions D Y) i t A) →
      ∃ S, pair R S ∈ T) :
    ∃ R ∈ H, ∃ S ∈ H, pair R S ∈ T ∧ Fits (Positions D Y) b f S := by
  obtain ⟨n,le,R,r,h,a,e,S,s,_,u,w⟩ := v.visits _ ht sub k
  exact ⟨_,r,_,s,w (total n le R r h a e),u⟩

end Tuples

end
end UniversalDet.TA
