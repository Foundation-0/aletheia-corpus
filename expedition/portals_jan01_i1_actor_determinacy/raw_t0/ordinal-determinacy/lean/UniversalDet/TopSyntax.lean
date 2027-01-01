import UniversalDet.Homogeneous
import UniversalDet.BoundedSyntax

/-! Expressible checked-parameter tests inside set forcing. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration

variable {M P R t x y : Z} {α β : Type}

theorem forces_code (φ : Form α) (p r q : β) (f : α → β) :
    Expressible (fun W v => forces W (v p) (v r) (v q) φ (v ∘ f)) := by
  obtain ⟨a,h⟩ := pure_expr (forcesForm φ) (put q (put p (put r f)))
  refine ⟨a,fun W m S v hv => (h W m S v hv).trans ?_⟩
  change Holds W (forcesForm φ) (v ∘ put q (put p (put r f))) ↔ _
  rw [compose_put,compose_put,compose_put]
  exact holds_forces _ _

def topTwo (M P R t : Z) (φ : Form (Fin 2)) (x y : Z) :=
  ∃ a ∈ M, ∃ b ∈ M, Trace Collects M t x a ∧ Trace Collects M t y b ∧
    ∃ q ∈ P, forces M P R q φ ![a,b]

theorem topTwo_code (φ : Form (Fin 2)) (p r t x y : α) :
    Expressible (fun W v => topTwo W (v p) (v r) (v t) φ (v x) (v y)) := by
  unfold topTwo
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply trace_code collects_code
  apply Expressible.conj
  · apply trace_code collects_code
  apply Expressible.bounded
  have h := forces_code φ (some (some (some p))) (some (some (some r)))
    none ![some (some none),some none]
  have eq (v : Env (Three α)) :
      v ∘ ![some (some none),some none] = ![v (some (some none)),v (some none)] := by
    funext i
    fin_cases i <;> rfl
  simp only [eq] at h
  exact h

theorem topTwo_iff (m : ModelsZF M) (ht : t ∈ M) (hx : x ∈ M) (hy : y ∈ M)
    (φ : Form (Fin 2)) :
    topTwo M P R t φ x y ↔ top M P R t φ ![x,y] := by
  have eq : check t ∘ ![x,y] = ![check t x,check t y] := by
    funext i; fin_cases i <;> rfl
  unfold top
  rw [eq]
  constructor
  · rintro ⟨a,ha,b,hb,k,l,f⟩
    rwa [← (check_iff m ht hx ha).mp k,← (check_iff m ht hy hb).mp l]
  · intro h
    have a := check_mem m ht hx
    have b := check_mem m ht hy
    exact ⟨_,a,_,b,(check_iff m ht hx a).mpr rfl,(check_iff m ht hy b).mpr rfl,h⟩
end
end UniversalDet.Forcing
