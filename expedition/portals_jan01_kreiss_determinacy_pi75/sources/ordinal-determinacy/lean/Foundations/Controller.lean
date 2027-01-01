import Foundations.Transcript
import UniversalDet.SearchGraph

/-! A strategy obtained from internal state transition and output tables.
There is no assumption of closure under arbitrary infinite transcripts. -/
namespace UniversalDet.Foundations.Machine
noncomputable section
open ZFSet Search.Code Companion
variable {M X B H : Z} (a : Letter B) (step : Letter B → Letter X → Letter B)

def states := ZFSet.range fun l : List (Letter X) => pair (posZ l) (current a step l).val

theorem states_iff (l : List (Letter X)) (y : Z) :
    pair (posZ l) y ∈ states a step ↔ (current a step l).val = y := by
  simp [states,posZ_injective.eq_iff]

def test (M : Z) (v : Option (Fin 7) → Z) :=
  ∃ p ∈ M, ∃ r ∈ v (some 3), v none = pair p r ∧
    ∃ n ∈ v (some 0), ∃ f ∈ M, pair n r ∈ f ∧
      Run (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4))
        (v (some 5)) (v (some 6)) n p f

theorem test_code : Expressible test := by
  unfold test Run Succ
  firstOrder

theorem states_mem (m : ModelsZF M) (hx : X ∈ M) (hb : B ∈ M) (hh : H ∈ M)
    (table : Table H step) : states a step ∈ M := by
  let v := ![omegaZ,natZ 0,X,B,prod B X,H,a.val]
  have hv : InModel M v := by
    intro i; fin_cases i
    exact m.omega_mem
    exact natZ_mem m _
    exact hx
    exact hb
    exact m.product hb hx
    exact hh
    exact m.trans _ hb a.property
  have eq : states a step = (prod (Positions M X) B).sep fun z => test M (bindVar z v) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      obtain ⟨l,rfl⟩ := mem_range.mp h
      have t := (current a step l).property
      exact ⟨pair_mem_prod.mpr ⟨position m hx l,t⟩,_,posZ_internal m hx l,_,t,rfl,_,
        natZ_in_omega l.length,_,posZ_internal m hb (prefixAt (run a step l) (l.length+1)),
        (Match.history_mem _ _ _).mpr ⟨l.length,Nat.lt_succ_self _,rfl⟩,
        exists_run a step table l⟩
    · rintro ⟨_,p,_,r,_,rfl,n,hn,f,_,e,h⟩
      obtain ⟨j,rfl⟩ := omegaZ_cases hn
      obtain ⟨l,rfl,rfl⟩ := posZ_onto (X := X) h.1
      obtain ⟨_,_,_,fn⟩ := h.2.1
      exact (states_iff a step l r).mpr
        ((isFunc_iff.mp fn).2.1 (unique_run a step table l h _ le_rfl) e)
  rw [eq]
  exact test_code.sep m (m.product (positions_in m hx) hb) v hv

def strategy (out : Letter B → Letter X) : Strategy (Letter X) :=
  fun l => out (current a step l)

theorem strategy_mem (m : ModelsZF M) (hx : X ∈ M) (hb : B ∈ M) (hh : H ∈ M)
    (table : Table H step) {out : Letter B → Letter X} (ho : letterZ out ∈ M) :
    strategyZ (strategy a step out) ∈ M := by
  have eq : strategyZ (strategy a step out) =
      Iteration.compose (Positions M X) B X (states a step) (letterZ out) := by
    ext z
    constructor
    · intro h
      obtain ⟨l,rfl⟩ := mem_range.mp h
      exact Iteration.pair_mem_compose.mpr ⟨position m hx l,(strategy a step out l).property,
        _,(current a step l).property,(states_iff a step l _).mpr rfl,
        (letterZ_at out _ _).mpr rfl⟩
    · intro h
      obtain ⟨p,hp,y,_,rfl,r,_,e,k⟩ := mem_pairSep.mp h
      obtain ⟨l,rfl⟩ := as_list hp
      obtain rfl := (states_iff a step l r).mp e
      exact (strategyZ_at _ l y).mpr ((letterZ_at out _ y).mp k)
  rw [eq]
  exact m.compose_mem (positions_in m hx) hb hx (states_mem a step m hx hb hh table) ho

theorem path_mem (m : ModelsZF M) (hx : X ∈ M) (hb : B ∈ M) (hh : H ∈ M)
    (table : Table H step) {x : Play (Letter X)} (h : playZ x ∈ M) :
    playZ (path a step x) ∈ M := by
  let Q := fun (D : Z) (v : Option (Fin 5) → Z) =>
    ∃ i ∈ v (some 0), ∃ r ∈ v (some 1), v none = pair i r ∧
      ∃ p ∈ D, Cut (v (some 2)) i (v (some 3)) p ∧ pair p r ∈ v (some 4)
  have c : Expressible Q := by unfold Q Cut; firstOrder
  let v := ![omegaZ,B,X,playZ x,states a step]
  have eq : playZ (path a step x) = (prod omegaZ B).sep fun z => Q M (bindVar z v) := by
    ext z
    rw [mem_sep]
    constructor
    · intro hz
      refine ⟨(play_isFunc _).1 hz,?_⟩
      obtain ⟨n,rfl⟩ := mem_range.mp hz
      exact ⟨_,natZ_in_omega n,_,(path a step x n).property,rfl,_,
        posZ_internal m hx (prefixAt x n),(cut_play x n).mpr rfl,
        (states_iff a step _ _).mpr (congrArg Subtype.val (current_path a step x n))⟩
    · rintro ⟨_,i,hi,r,_,rfl,p,_,k,t⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      have edge : pair p r ∈ states a step := t
      rw [← (cut_play x n).mp k,states_iff,current_path] at edge
      exact (at_nat _ n).mpr edge
  rw [eq]
  exact c.sep m (m.product m.omega_mem hb) v (by
    intro i; fin_cases i
    exact m.omega_mem
    exact hb
    exact hx
    exact h
    exact states_mem a step m hx hb hh table)

theorem follows {out : Letter B → Letter X} {x : Play (Letter X)} {i : Seat} :
    Follows i (strategy a step out) x ↔ ∀ n, turn n = i → x n = out (path a step x n) := by
  simp only [Follows,strategy,current_path]

end
end UniversalDet.Foundations.Machine
