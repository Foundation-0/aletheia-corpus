import UniversalDet.ForcingTruth
/-!
# The ordinary set-forcing truth lemma

There is no forcing theorem among the hypotheses. The generic is required
only to meet dense open subsets belonging to the transitive ZF ground.
-/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code Iteration Comparison.Hull

variable {M P R g V x y p q : Z} {α : Type}

theorem subset_mem [Fintype α] (m : ModelsZF M) (hP : P ∈ M)
    (φ : Form (Option α)) (v : Env α) (hv : InModel M v) :
    P.sep (fun p => Holds M φ (bindVar p v)) ∈ M := by
  let e := Fintype.equivFin α
  let w := v ∘ e.symm
  have he : w ∘ e = v := funext fun i => congrArg v (e.symm_apply_apply i)
  have eq (x) : Holds M (Comparison.Hull.rename (Option.map e) φ) (bindVar x w) ↔
      Holds M φ (bindVar x v) := by
    unfold Holds
    rw [Comparison.Hull.sat_rename,Comparison.Hull.bind_comp,he]
  have h := m.sep _ (Comparison.Hull.rename (Option.map e) φ) w (fun i => hv (e.symm i)) P hP
  simpa only [eq] using h

def args (P R : Z) : Fin 2 → Z := ![P,R]

def setCode : Code (Fin 2) :=
  ⟨.link none (some none) (some (some 1)),
    (eq_code (α := Three (Fin 2)) (some (some (some 0))) (some (some (some 1)))
      none (some none) (some (some none))).choose,
    (reply_code (α := Three (Fin 2)) (some (some (some 0))) (some (some (some 1)))
      none (some none) (some (some none))).choose⟩

namespace Base
variable (b : Base M P R)
include b

theorem params : InModel M (args P R) := by
  intro i
  fin_cases i
  · exact b.order.conditions
  · exact b.order.order

theorem set_le : setCode.below M (args P R) p q ↔ relates R p q :=
  Form.sat_link b.model.trans _ (bindVar p (bindVar q (args P R)))
    none (some none) (some (some 1)) b.order.order

theorem set_eq (hx : x ∈ M) (hy : y ∈ M) (hp : p ∈ P) :
    Code.test setCode.equal M (args P R) x y p ↔ EqAt M P R x y p :=
  (eq_code (α := Three (Fin 2)) (some (some (some 0))) (some (some (some 1)))
      none (some none) (some (some none))).choose_spec M b.model.trans (fun _ => False)
        _ (((b.params.cons (b.point hp)).cons hy).cons hx)

theorem set_mem (hx : x ∈ M) (hy : y ∈ M) (hp : p ∈ P) :
    Code.test setCode.member M (args P R) x y p ↔ Reply M P R x y p :=
  (reply_code (α := Three (Fin 2)) (some (some (some 0))) (some (some (some 1)))
      none (some none) (some (some none))).choose_spec M b.model.trans (fun _ => False)
        _ (((b.params.cons (b.point hp)).cons hy).cons hx)

theorem decisions (gen : Generic M P R g) : Decisions M g (relates R) := by
  intro α inst φ v hv
  rcases b.decide gen (subset_mem b.model b.order.conditions φ v hv) with
    ⟨p,hp,h⟩ | ⟨p,hp,h⟩
  · exact .inl ⟨p,hp,(mem_sep.mp h).2⟩
  · exact .inr ⟨p,hp,fun q _ l k => h ⟨q,mem_sep.mpr ⟨b.left l,k⟩,l⟩⟩

theorem context (gen : Generic M P R g) : Context setCode M g (args P R) := by
  have eq : setCode.below M (args P R) = relates R :=
    funext fun _ => funext fun _ => propext b.set_le
  refine ⟨b.params,fun _ hp => b.point (gen.cond _ hp),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eq]
    exact fun _ hp => b.reflexive (gen.cond _ hp)
  · rw [eq]
    exact fun _ _ _ _ _ _ => b.chain
  · rw [eq]
    exact fun _ hp _ _ l => gen.upward _ hp _ (b.right l) l
  · rw [eq]
    exact gen.directed
  · rw [eq]
    exact b.decisions gen
  · intro x hx y hy
    exact (b.equality gen hx hy).trans (exists_congr fun _ =>
      and_congr_right fun hp => (b.set_eq hx hy (gen.cond _ hp)).symm)
  · intro x hx y hy
    exact (b.mem_truth gen hx hy).trans (exists_congr fun _ =>
      and_congr_right fun hp => (b.set_mem hx hy (gen.cond _ hp)).symm)

theorem set_truth (gen : Generic M P R g) (ext : Evaluates M V g)
    [Fintype α] (φ : Form α) (v : Env α) (hv : InModel M v) :
    Holds V φ (val g ∘ v) ↔ ∃ p ∈ g, setCode.forces M (args P R) φ v p :=
  (b.context gen).truth ext φ v hv

theorem strong_mem [Fintype α] (φ : Form α) (v : Env α) (hv : InModel M v) :
    P.sep (setCode.forces M (args P R) φ v) ∈ M := by
  have env : InModel M (Sum.elim (args P R) v) := by
    rintro (i|j)
    · exact b.params i
    · exact hv j
  have h := subset_mem b.model b.order.conditions (setCode.query φ) _ env
  simpa only [query_spec] using h
end Base
end
end UniversalDet.Forcing
