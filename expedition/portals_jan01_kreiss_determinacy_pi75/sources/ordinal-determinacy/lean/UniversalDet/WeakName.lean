import UniversalDet.WeakSafety
import UniversalDet.ForcingZF

/-! The witness uses a single bounded name and a single condition.
The positive table records all smaller decisions and hence does not
select representatives, externally or in the ground. -/
namespace UniversalDet.Weak
noncomputable section
open ZFSet Forcing Search.Code Iteration
variable {D M W X A P R G U B t p q τ H : Z} {b : Seat}

def safetyArgs (t X A τ : Z) : Fin 5 → Z :=
  ![check t omegaZ,check t (natZ 0),check t X,check t A,τ]

theorem args_mem (m : ModelsZF D) (ht : t ∈ D) (hx : X ∈ D) (ha : A ∈ D)
    (hn : τ ∈ D) : InModel D (safetyArgs t X A τ) := by
  intro i; fin_cases i
  · exact check_mem m ht m.omega_mem
  · exact check_mem m ht (natZ_mem m 0)
  · exact check_mem m ht hx
  · exact check_mem m ht ha
  · exact hn

theorem read_safe (o : Base D P R) (top : IsTop P R t) (gen : Generic D P R G)
    (hx : X ∈ D) (ha : A ∈ D) (hn : τ ∈ D) :
    Holds (extension D G) (safe_code b).choose (val G ∘ safetyArgs t X A τ) ↔
      Safe b (extension D G) omegaZ (natZ 0) X A (val G τ) := by
  have eq : val G ∘ safetyArgs t X A τ = ![omegaZ,natZ 0,X,A,val G τ] := by
    funext i
    fin_cases i <;> first | exact val_check (top.member gen) _ | rfl
  rw [eq]
  have v : InModel (extension D G) ![omegaZ,natZ 0,X,A,val G τ] := by
    intro i; fin_cases i
    · exact o.ground gen o.model.omega_mem
    · exact o.ground gen (natZ_mem o.model 0)
    · exact o.ground gen hx
    · exact o.ground gen ha
    · exact (eval_extension D G _).mpr ⟨τ,hn,rfl⟩
  exact (safe_code b).choose_spec _ (o.transitive G) _ _ v

structure Witness (D X A : Z) (b : Seat) where
  P : Z
  R : Z
  t : Z
  base : Base D P R
  top : IsTop P R t
  cnt : (D : Set Z).Countable
  closed : LiteralClosed D P R
  letters : X ∈ D
  payoff : A ∈ D
  name : Z
  internal : name ∈ D
  start : Z
  cond : start ∈ P
  sound : ∀ G, Generic D P R G → start ∈ G →
    Safe b (extension D G) omegaZ (natZ 0) X A (val G name)

theorem witness (o : Base D P R) (top : IsTop P R t) (gen : Generic D P R G)
    (cnt : (D : Set Z).Countable) (cl : LiteralClosed D P R)
    (hx : X ∈ D) (ha : A ∈ D) (hn : τ ∈ D)
    (ok : Safe b (extension D G) omegaZ (natZ 0) X A (val G τ)) :
    Nonempty (Witness D X A b) := by
  have v := args_mem o.model (o.point top.1) hx ha hn
  obtain ⟨p,hp,k⟩ := (o.truth gen _ _ v).mp ((read_safe o top gen hx ha hn).mpr ok)
  refine ⟨⟨P,R,t,o,top,cnt,cl,hx,ha,τ,hn,p,gen.cond _ hp,?_⟩⟩
  intro F f hit
  exact (read_safe o top f hx ha hn).mp (o.sound f hit _ _ v k)

namespace Witness
variable (w : Witness D X A b)

def state := w.P.sep fun p => relates w.R p w.start
def bound (D X : Z) := prod (histories D omegaZ X) X
def positive := table D w.P w.R w.t w.name (bound D X)

theorem state_mem : w.state ∈ D := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      relates (v (some 0)) (v none) (v (some 1))) := by unfold relates; firstOrder
  exact e.sep w.base.model w.base.order.conditions ![w.R,w.start]
    (by intro i; fin_cases i; exact w.base.order.order; exact w.base.point w.cond)

theorem first : w.start ∈ w.state := mem_sep.mpr ⟨w.cond,w.base.reflexive w.cond⟩

theorem below {r s : Z} (hr : r ∈ w.state) (hs : s ∈ w.P) (le : relates w.R s r) :
    s ∈ w.state := mem_sep.mpr ⟨hs,w.base.chain le (mem_sep.mp hr).2⟩

theorem old {r G : Z} (gen : Generic D w.P w.R G) (hr : r ∈ w.state) (hit : r ∈ G) :
    w.start ∈ G := gen.upward _ hit _ w.cond (mem_sep.mp hr).2

include w

theorem hist (l : List (Letter X)) : posZ l ∈ histories D omegaZ X :=
  in_histories (fun _ h => (isOrdinal_toZFSet Ordinal.omega0).mem_trans h
    (natZ_in_omega _)) (posZ_internal w.base.model w.letters l) (posZ_isFunc l)

theorem bound_mem : bound D X ∈ D :=
  w.base.model.product (histories_mem w.base.model w.base.model.omega_mem w.letters) w.letters

theorem positive_mem : w.positive ∈ D :=
  table_mem w.base (w.base.point w.top.1) w.internal w.bound_mem

theorem table_for (gen : Generic D w.P w.R G) :
    TableFor w.P w.R G (bound D X) w.name w.positive :=
  reads w.base gen (w.top.member gen) w.internal w.bound_mem

theorem reply (l : List (Letter X)) (r : Letter w.state) :
    ∃ q ∈ w.state, ∃ x ∈ X,
      relates w.R q r.val ∧ pair (pair (posZ l) x) q ∈ w.positive := by
  obtain ⟨G,gen,hit⟩ := w.base.through w.cnt (mem_sep.mp r.property).1
  have ok := w.sound G gen (w.old gen r.property hit)
  obtain ⟨x,hx,k⟩ := ok.reply (w.base.zf gen) (w.base.ground gen w.letters) l
  have h := pair_mem_prod.mpr ⟨w.hist l,hx⟩
  have tbl := w.table_for gen
  obtain ⟨s,hs,hq⟩ := (tbl.truth _ h).mp k
  obtain ⟨q,hg,lq,ls⟩ := gen.directed _ hit _ hs
  exact ⟨q,w.below r.property (gen.cond _ hg) lq,x,hx,lq,
    tbl.decreasing _ h _ (gen.cond _ hs) _ (gen.cond _ hg) ls hq⟩

end Witness

end
end UniversalDet.Weak
