import UniversalDet.TopSyntax

/-! A subset of a ground set definable in a homogeneous extension using
arbitrary ground parameters belongs to the ground. The defining formula
is allowed to be different for every application. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration
variable {M V P R t G B A : Z} {α : Type}

theorem select [Fintype α] {T : Z → Env (Option α) → Prop}
    (h : Expressible T) (m : ModelsZF M) (hb : B ∈ M) (v : Env α) (hv : InModel M v) :
    B.sep (fun x => T M (bindVar x v)) ∈ M := by
  obtain ⟨φ,hφ⟩ := h
  have e : B.sep (fun x => T M (bindVar x v)) =
      B.sep (fun x => Holds M φ (bindVar x v)) := by
    ext x
    rw [mem_sep,mem_sep]
    apply and_congr_right
    intro hx
    exact (hφ _ m.trans _ _ (hv.cons (m.trans _ hb hx))).symm
  rw [e]
  exact subset_mem m hb φ v hv

def queryParam (φ : Form (Option α)) (M : Z) (w : Env (Option (Three α))) :=
  ∃ y ∈ M, Trace Collects M (w (some (some (some none)))) (w none) y ∧
    ∃ q ∈ w (some none), forces M (w (some none)) (w (some (some none))) q φ
      (bindVar y (fun i => w (some (some (some (some i))))))

theorem queryParam_code (φ : Form (Option α)) : Expressible (queryParam φ) := by
  unfold queryParam
  apply Expressible.bound
  apply Expressible.conj
  · apply trace_code collects_code
  apply Expressible.bounded
  let f := fun i : α => some (some (some (some (some (some i)))))
  have h := forces_code φ (some (some (some none))) (some (some (some (some none))))
    none (put (some none) f)
  simp only [compose_put] at h
  exact h

theorem ground_capture [Fintype α] (b : Base M P R) (ht : IsTop P R t)
    (hom : RelativeHomogeneous M P R {t}) (gen : Generic M P R G)
    (ext : Evaluates M V G)
    (hb : B ∈ M) (sub : A ⊆ B)
    (φ : Form (Option α)) (v : Env α) (hv : InModel M v)
    (defn : ∀ x ∈ B, x ∈ A ↔ Holds V φ (bindVar x v)) : A ∈ M := by
  have kt := b.point ht.1
  have names : InModel M (check t ∘ v) := fun i => check_mem b.model kt (hv i)
  let w := bindVar P (bindVar R (bindVar t (check t ∘ v)))
  have hw : InModel M w := ((names.cons kt).cons b.order.order).cons b.order.conditions
  have e : A = B.sep (fun x => queryParam φ M (bindVar x w)) := by
    ext x
    rw [mem_sep]
    have test (hx : x ∈ B) : x ∈ A ↔ queryParam φ M (bindVar x w) := by
      have k := b.model.trans _ hb hx
      apply (defn x hx).trans
      apply (top_iff b ht hom gen ext φ _ (hv.cons k)).symm.trans
      have eq : check t ∘ bindVar x v = bindVar (check t x) (check t ∘ v) := by
        funext i; cases i <;> rfl
      unfold top
      rw [eq]
      constructor
      · intro h
        have a := check_mem b.model kt k
        exact ⟨_,a,(check_iff b.model kt k a).mpr rfl,h⟩
      · rintro ⟨y,hy,j,h⟩
        rw [← (check_iff b.model kt k hy).mp j]
        exact h
    exact ⟨fun h => ⟨sub h,(test (sub h)).mp h⟩,fun h => (test h.1).mpr h.2⟩
  rw [e]
  exact select (queryParam_code φ) b.model hb w hw
end
end UniversalDet.Forcing
