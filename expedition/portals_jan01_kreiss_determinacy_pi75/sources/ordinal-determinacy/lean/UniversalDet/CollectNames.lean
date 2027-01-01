import UniversalDet.GroundCapture
import UniversalDet.CutTransfer

/-! Obtain names for definable collections with a ground bound on
possible names of their elements. The bound need not cover all names
of any one member of the collection. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration Search.Code
variable {M P R L g t x : Z} {α : Type}

def makeName (M P R L : Z) (φ : Form (Option α)) (v : Env α) :=
  (prod L P).sep fun z => ∃ u ∈ L, ∃ q ∈ P, z = pair u q ∧ forces M P R q φ (bindVar u v)

def nameTest (φ : Form (Option α)) (M : Z) (w : Env (Option (Three α))) :=
  ∃ u ∈ w (some none), ∃ q ∈ w (some (some none)), w none = pair u q ∧
    forces M (w (some (some none))) (w (some (some (some none)))) q φ
      (bindVar u (fun i => w (some (some (some (some i))))))

theorem nameTest_code (φ : Form (Option α)) : Expressible (nameTest φ) := by
  unfold nameTest
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj
  · apply Expressible.ordered
  let f := fun i : α => some (some (some (some (some (some i)))))
  have h := forces_code φ (some (some (some (some none))))
    (some (some (some (some (some none))))) none (put (some none) f)
  simp only [compose_put] at h
  exact h

theorem value_bound (ht : val g t = x) :
    ∀ z ∈ x, ∃ a ∈ coords t, val g a = z := by
  intro z hz
  rw [← ht] at hz
  obtain ⟨a,p,_,w,e⟩ := mem_val.mp hz
  exact ⟨a,(components w).1,e⟩

namespace Base
variable (b : Base M P R) (gen : Generic M P R g)
include b

theorem name_mem [Fintype α] (hl : L ∈ M) (φ : Form (Option α)) (v : Env α) (hv : InModel M v) :
    makeName M P R L φ v ∈ M :=
  select (nameTest_code φ) b.model (b.model.product hl b.order.conditions) _
    (((hv.cons b.order.order).cons b.order.conditions).cons hl)

theorem transitive (g : Z) : (extension M g).IsTransitive :=
  extension_transitive b.model.trans (eval_extension _ _)

include gen

theorem ground : M ⊆ extension M g := by
  obtain ⟨p,hp⟩ := gen.nonempty
  exact ground_in b.model (eval_extension _ _) hp (b.point (gen.cond _ hp))

theorem name_eq [Fintype α] (hl : L ∈ M) (φ : Form (Option α)) (v : Env α)
    (hv : InModel M v) :
    ∀ z : Z, z ∈ val g (makeName M P R L φ v) ↔
      (∃ u ∈ L, val g u = z) ∧ Holds (extension M g) φ (bindVar z (val g ∘ v)) := by
  have eq (u : Z) : val g ∘ bindVar u v = bindVar (val g u) (val g ∘ v) := by
    funext i; cases i <;> rfl
  intro z
  rw [mem_val]
  constructor
  · rintro ⟨u,q,hq,h,rfl⟩
    obtain ⟨_,a,ha,p,_,e,f⟩ := mem_sep.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    have k := b.sound gen hq φ _ (hv.cons (b.model.trans _ hl ha)) f
    rw [eq] at k
    exact ⟨⟨_,ha,rfl⟩,k⟩
  · rintro ⟨⟨u,hu,rfl⟩,h⟩
    rw [← eq] at h
    obtain ⟨q,hq,f⟩ := (b.truth gen φ _ (hv.cons (b.model.trans _ hl hu))).mp h
    have hp := gen.cond _ hq
    refine ⟨u,q,hq,?_,rfl⟩
    rw [makeName,mem_sep]
    exact ⟨pair_mem_prod.mpr ⟨hu,hp⟩,u,hu,q,hp,rfl,f⟩

/-- The parameter environment is in the extension. Pass to ground names
only at this point. -/
theorem collect [Fintype α] (hl : L ∈ M) {Y : Z}
    {T : Z → Env (Option α) → Prop} (code : Expressible T)
    (v : Env α) (hv : InModel (extension M g) v)
    (bounded : ∀ z ∈ Y, ∃ a ∈ L, val g a = z)
    (test : ∀ z ∈ extension M g, z ∈ Y ↔ T (extension M g) (bindVar z v)) :
    ∃ a ∈ M, a ⊆ prod L P ∧ val g a = Y := by
  obtain ⟨φ,hφ⟩ := code
  choose w hw eq using fun i => (eval_extension _ _ _).mp (hv i)
  have e : val g ∘ w = v := funext eq
  refine ⟨_,b.name_mem hl φ w hw,sep_subset,?_⟩
  ext z
  rw [b.name_eq gen hl φ w hw z,e]
  have iff (u : Z) (hu : u ∈ L) (h : val g u = z) :
      Holds (extension M g) φ (bindVar z v) ↔ z ∈ Y := by
    have k := (eval_extension M g z).mpr ⟨u,b.model.trans _ hl hu,h⟩
    exact (hφ _ (b.transitive g) _ _ (hv.cons k)).trans (test z k).symm
  constructor
  · rintro ⟨⟨u,hu,h⟩,k⟩
    exact (iff _ hu h).mp k
  · intro h
    obtain ⟨u,hu,k⟩ := bounded z h
    exact ⟨⟨u,hu,k⟩,(iff _ hu k).mpr h⟩
end Base
end
end UniversalDet.Forcing
