import Foundations.FilterRecovery

/-! One fixed formula for membership in all named sets, interpreted
in the expanded structure. The two free variables are the test
element and the single ordinal-set parameter. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Names Join
variable {J : Z} {P : Z → Prop} {ι : Type}

def flaggedPair (i a : ι) : Form ι :=
  .ex (.conj (.ordered (some i) (some a) none) (.pred none))

theorem sat_pair (j : ModelsZF J) (P : Z → Prop) (v : ι → Z) (hv : InModel J v) (i a : ι) :
    (flaggedPair i a).sat J P v ↔ P (pair (v i) (v a)) := by
  have k (x : Z) (hx : x ∈ J) :
      (Form.ordered (some i) (some a) none).sat J P (bindVar x v) ↔ x = pair (v i) (v a) :=
    Form.sat_ordered j.trans P (bindVar x v) _ _ _ hx
  constructor
  · rintro ⟨x,hx,t,l⟩
    obtain rfl := (k x hx).mp t
    exact l
  intro l
  have h := j.ordered (hv i) (hv a)
  exact ⟨_,h,(k _ h).mpr rfl,l⟩

def traceAt (i f : ι) : Form ι :=
  let p : Form (Option ι) := .mem none (some f)
  let q := flaggedPair (some i) none
  .all (.conj (.imp p q) (.imp q p))

theorem sat_trace (j : ModelsZF J) (P : Z → Prop) (v : ι → Z) (hv : InModel J v) (i f : ι) :
    (traceAt i f).sat J P v ↔ ∀ A ∈ J, A ∈ v f ↔ P (pair (v i) A) := by
  unfold traceAt
  rw [Form.sat_all]
  apply forall_congr'
  intro A
  apply forall_congr'
  intro h
  rw [Form.sat,Form.sat_imp,Form.sat_imp,sat_pair j P _ (hv.cons h)]
  exact iff_iff_implies_and_implies.symm

def Lookup (J d F T z : Z) :=
  ∃ U ∈ J, Split J T d U ∧ ∃ C ∈ J, Recovers J F C ∧ ∃ x ∈ J, Eval J C F U x ∧ z ∈ x

theorem lookup_code (d f t z : ι) :
    Expressible (fun W v => Lookup W (v d) (v f) (v t) (v z)) := by
  unfold Lookup
  apply Expressible.bound
  apply Expressible.conj (split_code _ _ _)
  apply Expressible.bound
  apply Expressible.conj (recovers_code _ _)
  apply Expressible.bound
  apply Expressible.conj (eval_code _ _ _ _)
  firstOrder

def Reads (J : Z) (P : Z → Prop) (T z : Z) :=
  ∃ d ∈ J, ∃ F ∈ J, (∀ A ∈ J, A ∈ F ↔ P (pair d A)) ∧ Lookup J d F T z

theorem lookup_formula : ∃ ψ : Form (Fin 2), ∀ J : Z, ModelsZF J → ∀ P : Z → Prop,
    ∀ T ∈ J, ∀ z ∈ J, ψ.sat J P (twoVars z T) ↔ Reads J P T z := by
  obtain ⟨p,k⟩ := lookup_code (ι := Option (Option (Fin 2))) (some none) none
    (some (some 1)) (some (some 0))
  refine ⟨.ex (.ex (.conj (traceAt (some none) none) p)),?_⟩
  intro J j P T ht z hz
  have h : InModel J (twoVars z T) := by intro i; fin_cases i; exact hz; exact ht
  refine exists_congr fun d => and_congr_right fun hd =>
    exists_congr fun F => and_congr_right fun hf => ?_
  have u := (h.cons hd).cons hf
  exact and_congr (sat_trace j P _ u (some none) none) (k _ j.trans P _ u)

def formula : Form (Fin 2) := lookup_formula.choose

theorem formula_spec (j : ModelsZF J) (P : Z → Prop) {T z : Z} (ht : T ∈ J) (hz : z ∈ J) :
    formula.sat J P (twoVars z T) ↔ Reads J P T z :=
  lookup_formula.choose_spec J j P T ht z hz

end
end UniversalDet.Foundations.Berkeley
