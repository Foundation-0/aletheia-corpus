import UniversalDet.ForcingSyntax
import Mathlib.Data.Fintype.Sum

/-! Truth and uniform definability, simultaneously for set forcing and
for forcing by the coherent union of set stages. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration

variable {σ α : Type} {d : Code σ} {M V g : Z} {u : Env σ}

/-- Decision of every definable set of conditions. For a class union,
the ambient generic has to see these sets, not just the ground sets. -/
def Decisions (M g : Z) (le : Z → Z → Prop) : Prop :=
  ∀ {α : Type} [Fintype α] (φ : Form (Option α)) (v : Env α), InModel M v →
    (∃ p ∈ g, Holds M φ (bindVar p v)) ∨
      (∃ p ∈ g, ∀ q ∈ M, le q p → ¬ Holds M φ (bindVar q v))

structure Context (d : Code σ) (M g : Z) (u : Env σ) : Prop where
  parameters : InModel M u
  inside : g ⊆ M
  refl : ∀ p ∈ g, d.below M u p p
  chain : ∀ p ∈ M, ∀ q ∈ M, ∀ r ∈ M, d.below M u p q → d.below M u q r → d.below M u p r
  upward : ∀ p ∈ g, ∀ q ∈ M, d.below M u p q → q ∈ g
  directed : ∀ p ∈ g, ∀ q ∈ g, ∃ r ∈ g, d.below M u r p ∧ d.below M u r q
  decide : Decisions M g (d.below M u)
  equality : ∀ x ∈ M, ∀ y ∈ M,
    val g x = val g y ↔ ∃ p ∈ g, Code.test d.equal M u x y p
  membership : ∀ x ∈ M, ∀ y ∈ M,
    val g x ∈ val g y ↔ ∃ p ∈ g, Code.test d.member M u x y p

def Code.query (d : Code σ) (φ : Form α) : Form (Option (σ ⊕ α)) :=
  d.translate φ (some ∘ Sum.inr) none (some ∘ Sum.inl)

theorem query_spec (φ : Form α) (v : Env α) (p : Z) :
    Holds M (d.query φ) (bindVar p (Sum.elim u v)) ↔ d.forces M u φ v p :=
  d.holds_translate _ _ _ _ _ _

namespace Context
variable (c : Context d M g u)
include c

theorem atomic_mono {a : Form (Three σ)} {x y p q : Z}
    (hp : p ∈ M) (hq : q ∈ M) (l : d.below M u q p)
    (h : d.atomic a M u x y p) : d.atomic a M u x y q := by
  obtain ⟨r,hr,w,k⟩ := h
  exact ⟨r,hr,c.chain _ hq _ hp _ hr l w,k⟩

theorem monotone (φ : Form α) (v : Env α) {p q : Z}
    (hp : p ∈ M) (hq : q ∈ M) (l : d.below M u q p) :
    d.forces M u φ v p → d.forces M u φ v q := by
  induction φ with
  | eq | mem => exact c.atomic_mono hp hq l
  | pred => exact id
  | neg => exact fun h _ hr k => h _ hr (c.chain _ hr _ hq _ hp k l)
  | conj _ _ ih jh => exact fun h => ⟨ih v h.1,jh v h.2⟩
  | ex _ ih => exact fun ⟨x,hx,h⟩ => ⟨x,hx,ih _ h⟩

theorem atom_correct (a : Form (Three σ)) (x y : Z) :
    (∃ p ∈ g, Code.test a M u x y p) ↔ ∃ p ∈ g, d.atomic a M u x y p := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨p,hp,p,c.inside hp,c.refl _ hp,h⟩
  · rintro ⟨p,hp,q,hq,l,h⟩
    exact ⟨q,c.upward _ hp _ hq l,h⟩

variable [Fintype σ]

theorem negation [Fintype α] (φ : Form α) (v : Env α) (hv : InModel M v) :
    (¬ ∃ p ∈ g, d.forces M u φ v p) ↔ ∃ p ∈ g, d.forces M u (.neg φ) v p := by
  constructor
  · intro no
    have env : InModel M (Sum.elim u v) := by
      rintro (i|j)
      · exact c.parameters i
      · exact hv j
    rcases c.decide (d.query φ) _ env with ⟨p,hp,h⟩ | ⟨p,hp,h⟩
    · exact (no ⟨p,hp,(query_spec _ _ _).mp h⟩).elim
    · exact ⟨p,hp,fun q hq l e => h q hq l ((query_spec _ _ _).mpr e)⟩
  · rintro ⟨p,hp,h⟩ ⟨q,hq,k⟩
    obtain ⟨r,hr,l,m⟩ := c.directed _ hp _ hq
    exact h r (c.inside hr) l (c.monotone φ v (c.inside hq) (c.inside hr) m k)

theorem truth (ext : Evaluates M V g)
    (φ : Form α) : ∀ [Fintype α] (v : Env α), InModel M v →
    (Holds V φ (val g ∘ v) ↔ ∃ p ∈ g, d.forces M u φ v p) := by
  induction φ with
  | eq i j => intro _ v hv; exact (c.equality _ (hv i) _ (hv j)).trans (c.atom_correct d.equal _ _)
  | mem i j => intro _ v hv; exact (c.membership _ (hv i) _ (hv j)).trans (c.atom_correct d.member _ _)
  | pred => intro _ v hv; exact ⟨False.elim, fun ⟨_,_,h⟩ => h⟩
  | neg φ ih => intro _ v hv; exact (not_congr (ih v hv)).trans (c.negation φ v hv)
  | conj φ ψ ih jh =>
    intro _ v hv
    have join := and_congr (ih v hv) (jh v hv)
    apply join.trans
    constructor
    · rintro ⟨⟨p,hp,h⟩,q,hq,k⟩
      obtain ⟨r,hr,l,m⟩ := c.directed _ hp _ hq
      exact ⟨r,hr,c.monotone _ _ (c.inside hp) (c.inside hr) l h,
        c.monotone _ _ (c.inside hq) (c.inside hr) m k⟩
    · rintro ⟨p,hp,h,k⟩
      exact ⟨⟨p,hp,h⟩,p,hp,k⟩
  | ex φ ih =>
    intro _ v hv
    have eq (x : Z) : val g ∘ bindVar x v = bindVar (val g x) (val g ∘ v) := by
      funext i; cases i <;> rfl
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨x,hx,rfl⟩ := (ext _).mp hz
      have k := ih _ (hv.cons hx)
      rw [eq] at k
      obtain ⟨p,hp,hf⟩ := k.mp h
      exact ⟨p,hp,x,hx,hf⟩
    · rintro ⟨p,hp,x,hx,h⟩
      have k := (ih _ (hv.cons hx)).mpr ⟨p,hp,h⟩
      rw [eq] at k
      exact ⟨_,(ext _).mpr ⟨x,hx,rfl⟩,k⟩
end Context

def Code.uniform (d : Code Empty) : UniformForcing :=
  fun φ => d.translate φ some none Empty.elim

theorem uniform_truth {d : Code Empty} (c : Context d M g Empty.elim)
    (ext : Evaluates M V g) : Interprets d.uniform M V g := by
  intro α inst φ v hv
  apply (c.truth ext φ v hv).trans
  refine exists_congr fun p => and_congr_right fun _ => ?_
  have eq : bindVar p v ∘ (Empty.elim : Empty → Option α) = (Empty.elim : Empty → Z) :=
    funext fun i => i.elim
  have h := d.holds_translate M φ (bindVar p v) some none Empty.elim
  rw [eq] at h
  exact h.symm
end
end UniversalDet.Forcing
