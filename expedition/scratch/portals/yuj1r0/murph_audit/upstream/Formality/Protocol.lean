import Formality.Triangle
import Formality.Transfer

/-!
# How much can the triangle prove by messages alone?

All local consequences are allowed. A message in either direction can be
any predicate of the two shared bits. A local proof may combine any finite
number of received messages. It cannot send a relation between two ports.

The first result applies even if every site starts by assuming a false target.
The second gives two explicit finite proof trees, one for each possible
starting bit under that assumption. A final external case split discharges
these hypotheses. No split rule is hidden in the original network.
-/

namespace Formality.Protocol

open Triangle
open Transfer (Network Derivation)

abbrev Formula := View → Prop
abbrev Context := Site → View → Prop

def incoming (p : Bool → Bool → Prop) (v : View) : Prop := p v.target v.left
def outgoing (p : Bool → Bool → Prop) (v : View) : Prop := p v.target v.right

inductive Link : Site → Site → Formula → Formula → Prop where
  | forward (i : Site) (p : Bool → Bool → Prop) :
      Link i i.next (outgoing p) (incoming p)
  | backward (i : Site) (p : Bool → Bool → Prop) :
      Link i.next i (incoming p) (outgoing p)

def given (ctx : Context) (i : Site) (v : View) : Prop :=
  v.premise = true ∧ ctx i v

def network (ctx : Context) : Network Site (fun _ => Formula) where
  input i a := a = given ctx i
  rule _ _ ps a := ∀ v, Local v → (∀ k, ps k v) → a v
  bridge := Link

def holds (i : Site) (a : Formula) (w : World) : Prop := a (w i)

/-- Every compatible world satisfying the inputs validates the network. -/
theorem model {ctx : Context} {w : World} (hw : Triangle.Compatible w)
    (inputs : ∀ i, given ctx i (w i)) :
    Transfer.Compatible (network ctx) holds w := by
  constructor
  · intro i a eq
    change a = given ctx i at eq
    exact eq.symm ▸ inputs i
  · intro i n ps a rule children
    exact rule (w i) (hw i).1 children
  · intro i j a b link
    change Link i j a b at link
    cases link with
    | forward i p =>
      unfold holds outgoing incoming
      rw [(hw i).2.1, (hw i).2.2]
    | backward _ p =>
      unfold holds outgoing incoming
      rw [(hw j).2.1, (hw j).2.2]

/-! ## Without a split -/

/-- A common assumption is allowed to restrict the target alone. -/
def common (allowed : Bool → Prop) : Context := fun _ v => allowed v.target

/-- Each assignment of target and shared bit extends to both endpoint views. -/
theorem full_projection (g b : Bool) :
    ∃ u v : View, Local u ∧ Local v ∧ u.premise = true ∧ v.premise = true ∧
      u.target = g ∧ v.target = g ∧ u.right = b ∧ v.left = b := by
  exact ⟨⟨g, true, !b, b⟩, ⟨g, true, b, !b⟩,
    fun _ _ => by cases b <;> cases g <;> decide, fun _ _ => by cases b <;> cases g <;> decide,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every derivation is already valid on the local input alone. The induction
uses a fresh local extension for each send, never a single global world. -/
theorem no_narrowing {allowed : Bool → Prop} {i : Site} {a : Formula}
    (d : Derivation (network (common allowed)) i a) :
    ∀ v, Local v → v.premise = true → allowed v.target → a v := by
  induction d with
  | input eq =>
    change _ = given (common allowed) _ at eq
    rw [eq]
    exact fun _ _ active ok => ⟨active, ok⟩
  | infer rule _ ih =>
    exact fun v hv active ok => rule v hv (fun k => ih k v hv active ok)
  | send link _ ih =>
    change Link _ _ _ _ at link
    cases link with
    | forward i p =>
      intro v _ _ ok
      obtain ⟨u, _, hu, _, active, _, target, _, port, _⟩ :=
        full_projection v.target v.left
      have msg := ih u hu active (target.symm ▸ ok)
      unfold outgoing at msg
      rw [target, port] at msg
      exact msg
    | backward i p =>
      intro v _ _ ok
      obtain ⟨_, u, _, hu, _, active, _, target, _, port⟩ :=
        full_projection v.target v.right
      have msg := ih u hu active (target.symm ▸ ok)
      unfold incoming at msg
      rw [target, port] at msg
      exact msg

/-- With a common target restriction the network proves exactly the local
consequences. The reverse direction uses just one inference and no sends. -/
theorem derivable_iff_local {allowed : Bool → Prop} {i : Site} {a : Formula} :
    Nonempty (Derivation (network (common allowed)) i a) ↔
      ∀ v, Local v → v.premise = true → allowed v.target → a v := by
  constructor
  · rintro ⟨d⟩
    exact no_narrowing d
  · intro valid
    exact ⟨Derivation.infer (N := network (common allowed)) (i := i) (a := a)
      (n := 1) (premises := fun _ => given (common allowed) i)
      (fun v hv hs => valid v hv (hs ⟨0, by decide⟩).1 (hs ⟨0, by decide⟩).2)
      (fun _ => .input rfl)⟩

def target (v : View) : Prop := v.target = true
def absurdity : Formula := fun _ => False

theorem no_unconditional_target (i : Site) :
    ¬ Nonempty (Derivation (network (common (fun _ => True))) i target) := by
  rintro ⟨d⟩
  exact Bool.noConfusion (no_narrowing d ⟨false, true, false, true⟩
    (fun _ _ => by decide) rfl trivial)

theorem no_refutation_without_port_split (i : Site) :
    ¬ Nonempty (Derivation (network (common (fun g => g = false))) i absurdity) := by
  rintro ⟨d⟩
  exact no_narrowing d ⟨false, true, false, true⟩ (fun _ _ => by decide) rfl rfl

/-! ## Two runs with a conditional starting bit -/

private def combine {ctx : Context} {i : Site} {p q a : Formula}
    (left : Derivation (network ctx) i p) (right : Derivation (network ctx) i q)
    (rule : ∀ v, Local v → p v → q v → a v) :
    Derivation (network ctx) i a :=
  Derivation.infer (N := network ctx) (i := i) (a := a)
    (n := 2) (premises := fun k => if k.val = 0 then p else q)
    (fun v hv hs => rule v hv (hs ⟨0, by decide⟩) (hs ⟨1, by decide⟩))
    (fun k => by dsimp only; split <;> assumption)

/-- Only site a receives the extra hypothesis about its left port. -/
def branch (b : Bool) : Context :=
  fun i v => v.target = false ∧ (i = .a → v.left = b)

def bit (b : Bool) : Bool → Bool → Prop := fun _ x => x = b

private def start (b : Bool) :
    Derivation (network (branch b)) .a (incoming (bit b)) :=
  Derivation.infer (N := network (branch b)) (i := .a) (a := incoming (bit b))
    (n := 1) (premises := fun _ => given (branch b) .a)
    (fun _ _ hs => (hs ⟨0, by decide⟩).2.2 rfl) (fun _ => .input rfl)

/-- One local inference and one edge crossing. -/
def relay {b x : Bool} {i : Site}
    (source : Derivation (network (branch b)) i (incoming (bit x))) :
    Derivation (network (branch b)) i.next (incoming (bit (!x))) :=
  .send (Link.forward i (bit (!x)))
    (combine (p := given (branch b) i) (.input rfl) source (by
      intro v localRule active value
      have flip := localRule active.1 active.2.1
      change v.left = x at value
      change v.right = !x
      rw [value] at flip
      cases x <;> cases hr : v.right <;> rw [hr] at flip <;> first | rfl | contradiction))

/-- After three sends, site a receives the complement of its starting bit. -/
def refute (b : Bool) : Derivation (network (branch b)) .a absurdity :=
  combine (start b) (relay (relay (relay (start b)))) (by
    intro v _ original returned
    change v.left = b at original
    change v.left = !(!(!b)) at returned
    have impossible := original.symm.trans returned
    cases b <;> contradiction)

/-- The external case rule applies soundness to the branch with the actual
starting bit. It does not assume a global constraint beyond compatibility. -/
theorem split_sound (proofs : ∀ b, Derivation (network (branch b)) .a absurdity)
    {w : World} (hw : Triangle.Compatible w) (active : ∀ i, (w i).premise = true) :
    (w .a).target = true := by
  cases hg : (w .a).target with
  | true => rfl
  | false =>
    have off (i : Site) : (w i).target = false := by
      have hb := (hw .a).2.1.symm.trans hg
      have hc := (hw .b).2.1.symm.trans hb
      cases i
      · exact hg
      · exact hb
      · exact hc
    have assumptions (i : Site) : given (branch (w .a).left) i (w i) :=
      ⟨active i, off i, fun eq => by rw [eq]⟩
    exact False.elim (Transfer.sound (proofs (w .a).left) (model hw assumptions))

theorem target_by_split {w : World} (hw : Triangle.Compatible w)
    (active : ∀ i, (w i).premise = true) : (w .a).target = true :=
  split_sound refute hw active

end Formality.Protocol
