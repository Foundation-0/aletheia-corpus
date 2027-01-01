import UniversalDet.LimitRowFormula
import UniversalDet.Homogeneous
import UniversalDet.TopSyntax

/-!
# Uniform ordinal decisions at a weakly homogeneous prefix

The decision predicate is literal first-order forcing with checked
parameters. It can be used in the recursion before any generic is
chosen. Its semantics in each actual generic extension implies
independence of the ordinal chosen. One generic suffices to obtain
existence and uniqueness in the ground.
-/
namespace UniversalDet.Rows
noncomputable section
open ZFSet Forcing Iteration
variable {M P R t S K G : Z} {σ γ : Ord} {α : Type}

def Two (φ : Form (Fin 2)) (M P R t S K : Z) : Prop :=
  ∃ q ∈ P, ∃ a ∈ M, ∃ b ∈ M, Trace Collects M t S a ∧ Trace Collects M t K b ∧
    forces M P R q φ ![a,b]

theorem two_code (φ : Form (Fin 2)) (p r t s k : α) :
    Expressible (fun W v => Two φ W (v p) (v r) (v t) (v s) (v k)) := by
  unfold Two
  apply Expressible.bounded
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply trace_code collects_code
  apply Expressible.conj
  · apply trace_code collects_code
  let f := fun i : α => some (some (some i))
  have h := forces_code φ (f p) (f r) (some (some none)) ![some none,none]
  have eq (v : Option (Option (Option α)) → Z) :
      v ∘ ![some none,none] = ![v (some none),v none] := by
    funext j
    fin_cases j <;> rfl
  simp only [eq] at h
  exact h

theorem two_iff (b : Base M P R) (ht : IsTop P R t)
    (hom : RelativeHomogeneous M P R {t}) (gen : Generic M P R G)
    (hs : S ∈ M) (hk : K ∈ M) (φ : Form (Fin 2)) :
    Two φ M P R t S K ↔ Holds (extension M G) φ ![S,K] := by
  have kt := b.point ht.1
  have hv : InModel M ![S,K] := by intro i; fin_cases i; exact hs; exact hk
  rw [← top_iff b ht hom gen (eval_extension M G) φ _ hv, top]
  have eq : check t ∘ ![S,K] = ![check t S,check t K] := by funext i; fin_cases i <;> rfl
  rw [eq]
  constructor
  · rintro ⟨q,hq,a,ha,z,hz,h,k,f⟩
    rw [(check_iff b.model kt hs ha).mp h,(check_iff b.model kt hk hz).mp k] at f
    exact ⟨q,hq,f⟩
  · rintro ⟨q,hq,f⟩
    have a := check_mem b.model kt hs
    have z := check_mem b.model kt hk
    exact ⟨q,hq,_,a,_,z,(check_iff b.model kt hs a).mpr rfl,(check_iff b.model kt hk z).mpr rfl,f⟩

def limitForm : Form (Fin 2) := (limit_code (0 : Fin 2) 1).choose

def Decision (M P R t S K : Z) : Prop := Two limitForm M P R t S K

theorem decision_code (p r t s k : α) :
    Expressible (fun W v => Decision W (v p) (v r) (v t) (v s) (v k)) :=
  two_code limitForm p r t s k

theorem decision_iff (b : Base M P R) (ht : IsTop P R t)
    (hom : RelativeHomogeneous M P R {t}) (gen : Generic M P R G)
    (hs : S ∈ M) (hk : K ∈ M) :
    Decision M P R t S K ↔ LimitTest (extension M G) S K := by
  have sub := b.ground gen
  have hv : InModel (extension M G) ![S,K] := by
    intro i; fin_cases i; exact sub hs; exact sub hk
  exact (two_iff b ht hom gen hs hk limitForm).trans
    ((limit_code (0 : Fin 2) 1).choose_spec _ (b.zf gen).trans _ _ hv)

theorem decision_ordinal (b : Base M P R) (ht : IsTop P R t)
    (hom : RelativeHomogeneous M P R {t}) (gen : Generic M P R G)
    (hs : σ.toZFSet ∈ M) (hk : K ∈ M)
    (h : Decision M P R t σ.toZFSet K) : K.IsOrdinal := by
  rcases (decision_iff b ht hom gen hs hk).mp h with h|h
  · rw [h.2]
    exact isOrdinal_toZFSet _
  · exact Search.Code.Listing.ordinal_iff.mp h.2.1

theorem old_ordinal (m : ModelsZF M) (h : γ.toZFSet ∈ extension M G) : γ.toZFSet ∈ M := by
  obtain ⟨x,hx,e⟩ := (eval_extension _ _ _).mp h
  have k := val_rank G x
  rw [e,Ordinal.rank_toZFSet] at k
  have hi := m.rankOrdinal hx
  rcases k.eq_or_lt with rfl | lt
  · exact hi
  · exact m.trans _ hi (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)

theorem decision_exists (b : Base M P R) (ht : IsTop P R t)
    (hom : RelativeHomogeneous M P R {t}) (gen : Generic M P R G)
    (hs : σ.toZFSet ∈ M) (big : Ordinal.omega0 < σ) (lim : Order.IsSuccLimit σ)
    (dc : ∀ a < σ, HistoryDC (extension M G) a) :
    ∃! K, K ∈ M ∧ Decision M P R t σ.toZFSet K := by
  obtain ⟨γ,h,_,level⟩ := limit (b.zf gen) (b.ground gen hs) big lim dc
  have hk := old_ordinal b.model level.cardinal.1
  refine ⟨_,⟨hk,(decision_iff b ht hom gen hs hk).mpr ((limit_iff level.cardinal.1).mpr h)⟩,?_⟩
  rintro K ⟨k,d⟩
  have o := decision_ordinal b ht hom gen hs k d
  have z := (decision_iff b ht hom gen hs k).mp d
  rw [← o.toZFSet_rank_eq] at z ⊢
  have km : K.rank.toZFSet ∈ M := o.toZFSet_rank_eq.symm ▸ k
  have l := (limit_iff (b.ground gen km)).mp z
  exact congrArg Ordinal.toZFSet (l.unique h)

theorem decision_level (b : Base M P R) (ht : IsTop P R t)
    (hom : RelativeHomogeneous M P R {t}) (gen : Generic M P R G)
    (hs : σ.toZFSet ∈ M) (hg : γ.toZFSet ∈ M)
    (d : Decision M P R t σ.toZFSet γ.toZFSet)
    (big : Ordinal.omega0 < σ) (lim : Order.IsSuccLimit σ)
    (dc : ∀ a < σ, HistoryDC (extension M G) a) :
    σ ≤ γ ∧ Level (extension M G) γ := by
  have h := (limit_iff (b.ground gen hg)).mp ((decision_iff b ht hom gen hs hg).mp d)
  exact ⟨h.upper (b.zf gen) (b.ground gen hs),h.level (b.zf gen) (b.ground gen hs) big lim dc⟩

end
end UniversalDet.Rows
