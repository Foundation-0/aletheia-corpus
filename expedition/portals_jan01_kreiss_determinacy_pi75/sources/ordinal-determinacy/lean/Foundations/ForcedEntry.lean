import Foundations.MasterForward

/-! A ground set coding exactly which conditions force membership of
which checked arguments in a named set. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
variable {T a : Z} {ι : Type}

def Entry (M P R t A q a : Z) :=
  ∃ z ∈ M, Trace Collects M t a z ∧
    forces M P R q (.mem (0 : Fin 2) 1) ![z,A]

theorem entry_code (p r t a q x : ι) :
    Expressible (fun W v => Entry W (v p) (v r) (v t) (v a) (v q) (v x)) := by
  unfold Entry
  apply Expressible.bound
  apply Expressible.conj (trace_code collects_code _ _ _)
  have h := forces_code (.mem (0 : Fin 2) 1) (some p) (some r) (some q) ![none,some a]
  have eq (v : Env (Option ι)) : v ∘ ![none,some a] = ![v none,v (some a)] := by
    funext i; fin_cases i <;> rfl
  simp only [eq] at h
  exact h

def TruthTable (M P R t A X T : Z) :=
  ∀ q ∈ P, ∀ a ∈ X, pair q a ∈ T ↔ Entry M P R t A q a

theorem table_code (p r t a x y : ι) :
    Expressible (fun W v => TruthTable W (v p) (v r) (v t) (v a) (v x) (v y)) := by
  unfold TruthTable
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.iff
  · firstOrder
  apply entry_code

theorem table_exists (b : Base M P R) (ht : IsTop P R t) (ha : A ∈ M) (hx : X ∈ M) :
    ∃ T ∈ M, TruthTable M P R t A X T := by
  let T := (prod P X).sep fun z =>
    ∃ q ∈ P, ∃ a ∈ X, z = pair q a ∧ Entry M P R t A q a
  have e : Expressible (fun W (v : Option (Fin 5) → Z) =>
      ∃ q ∈ v (some 0), ∃ a ∈ v (some 4), v none = pair q a ∧
        Entry W (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) q a) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply entry_code
  have h : T ∈ M := e.sep b.model (b.model.product b.order.conditions hx) ![P,R,t,A,X] (by
    intro i; fin_cases i; exact b.order.conditions; exact b.order.order; exact b.point ht.1; exact ha; exact hx)
  refine ⟨T,h,?_⟩
  intro q hq a w
  constructor
  · intro k
    obtain ⟨_,_,_,_,l,z⟩ := (mem_sep.mp k).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp l
    exact z
  exact fun z => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hq,w⟩,_,hq,_,w,rfl,z⟩

theorem TruthTable.transfer (b : Base M P R) (j : Image M) (ht : IsTop P R t)
    (ha : A ∈ M) (hx : X ∈ M) (hT : T ∈ M) (table : TruthTable M P R t A X T) :
    TruthTable j.target (j.map P) (j.map R) (j.map t) (j.map A) (j.map X) (j.map T) :=
  ((table_code (0 : Fin 6) 1 2 3 4 5).transfer j.elem b.model.trans j.trans ![P,R,t,A,X,T] (by
    intro i; fin_cases i; exact b.order.conditions; exact b.order.order; exact b.point ht.1
    exact ha; exact hx; exact hT)).mp table

theorem entry_iff (m : ModelsZF M) (ht : t ∈ M) (hx : a ∈ M) :
    Entry M P R t A q a ↔ forces M P R q (.mem (0 : Fin 2) 1) ![check t a,A] := by
  constructor
  · rintro ⟨z,hz,l,f⟩
    rwa [← (check_iff m ht hx hz).mp l]
  have hc := check_mem m ht hx
  exact fun h => ⟨_,hc,(check_iff m ht hx hc).mpr rfl,h⟩

theorem TruthTable.sound (b : Base M P R) (ht : IsTop P R t) (ha : A ∈ M)
    (hx : X ∈ M) (table : TruthTable M P R t A X T) (gen : Generic M P R g)
    (hq : q ∈ g) (w : a ∈ X) (k : pair q a ∈ T) : a ∈ val g A := by
  have u := b.model.trans _ hx w
  have y := b.point ht.1
  have e := (entry_iff b.model y u).mp ((table q (gen.cond q hq) a w).mp k)
  have h := b.sound gen hq _ _ (by intro i; fin_cases i; exact check_mem b.model y u; exact ha) e
  change val g (check t a) ∈ val g A at h
  rwa [val_check (ht.member gen)] at h

theorem TruthTable.complete (b : Base M P R) (cnt : (M : Set Z).Countable)
    (ht : IsTop P R t) (ha : A ∈ M) (hx : X ∈ M) (table : TruthTable M P R t A X T)
    (hq : q ∈ P) (w : a ∈ X)
    (all : ∀ g, Generic M P R g → q ∈ g → a ∈ val g A) : pair q a ∈ T := by
  have u := b.model.trans _ hx w
  have y := b.point ht.1
  apply (table q hq a w).mpr
  apply (entry_iff b.model y u).mpr
  apply (b.semantics cnt hq _ _ (by intro i; fin_cases i; exact check_mem b.model y u; exact ha)).mpr
  intro g gen h
  change val g (check t a) ∈ val g A
  rw [val_check (ht.member gen)]
  exact all g gen h

end
end UniversalDet.Foundations.Persist
