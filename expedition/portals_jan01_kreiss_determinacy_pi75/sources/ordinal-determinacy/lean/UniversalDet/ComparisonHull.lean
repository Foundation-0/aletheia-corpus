import UniversalDet.ComparisonClubs
import UniversalDet.World
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

/-!
# Countable elementary substructures in the set-coded semantics

The witnesses for every finite tuple are chosen in the ambient universe.
The named parameters may comprise any countable subset of the given world.
A further unary predicate need not be a set in the world. A family of such
predicates can be handled simultaneously for the individual expansions.
-/

namespace UniversalDet.Comparison.Hull

noncomputable section
open Set

variable {α β : Type}

/-- Formula levels are increasing, including when the quantifier changes
the type of variable labels. -/
def level : ℕ → (α : Type) → Set (Form α)
  | 0, _ => ∅
  | n+1, α =>
    level n α ∪
    (Set.range (fun i : α × α => Form.eq i.1 i.2) ∪
    (Set.range (fun i : α × α => Form.mem i.1 i.2) ∪
    (Set.range (@Form.pred α) ∪
    (Form.neg '' level n α ∪
    ((fun pq : Form α × Form α => Form.conj pq.1 pq.2) '' (level n α ×ˢ level n α) ∪
      Form.ex '' level n (Option α))))))

theorem level_mono (α : Type) : Monotone (fun n => level n α) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

theorem level_countable (n : ℕ) (α : Type) [Countable α] :
    (level n α).Countable := by
  induction n generalizing α with
  | zero => exact Set.countable_empty
  | succ _ ih =>
    rw [level]
    exact (ih α).union ((Set.countable_range _).union ((Set.countable_range _).union
      ((Set.countable_range _).union (((ih α).image _).union
        ((((ih α).prod (ih α)).image _).union ((ih (Option α)).image _))))))

theorem covered (p : Form α) : ∃ n, p ∈ level n α := by
  induction p with
  | eq i j => exact ⟨1, Or.inr (Or.inl ⟨(i,j), rfl⟩)⟩
  | mem i j => exact ⟨1, Or.inr (Or.inr (Or.inl ⟨(i,j), rfl⟩))⟩
  | pred i => exact ⟨1, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))⟩
  | neg p hp =>
    obtain ⟨n, hn⟩ := hp
    exact ⟨n+1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hn, rfl⟩))))⟩
  | conj p q hp hq =>
    obtain ⟨n, hn⟩ := hp
    obtain ⟨m, hm⟩ := hq
    have hp' := level_mono _ (le_max_left n m) hn
    have hq' := level_mono _ (le_max_right n m) hm
    exact ⟨max n m + 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨(p,q), ⟨hp', hq'⟩, rfl⟩)))))⟩
  | ex p hp =>
    obtain ⟨n, hn⟩ := hp
    exact ⟨n+1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hn, rfl⟩)))))⟩

theorem formula_countable (α : Type) [Countable α] : Countable (Form α) := by
  apply Set.countable_univ_iff.mp
  apply Set.Countable.mono _ (Set.countable_iUnion (fun n => level_countable n α))
  exact fun p _ => Set.mem_iUnion.mpr (covered p)

def rename {α β : Type} (f : α → β) : Form α → Form β
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .pred i => .pred (f i)
  | .neg p => .neg (rename f p)
  | .conj p q => .conj (rename f p) (rename f q)
  | .ex p => .ex (rename (Option.map f) p)

theorem bind_comp (x : Z) (v : β → Z) (f : α → β) :
    bindVar x v ∘ Option.map f = bindVar x (v ∘ f) := by
  funext i
  cases i <;> rfl

theorem sat_rename (W : Z) (S : Z → Prop) (p : Form α) (v : β → Z) (f : α → β) :
    (rename f p).sat W S v ↔ p.sat W S (v ∘ f) := by
  induction p generalizing β with
  | eq | mem | pred => rfl
  | neg p ih => exact not_congr (ih v f)
  | conj p q ih ih' => exact and_congr (ih v f) (ih' v f)
  | ex p ih =>
    simp only [rename, Form.sat, ih, bind_comp]

/-- Existence of a witness is tested in W, including after selection. -/
def Witnesses (H W : Z) (S : Z → Prop) : Prop :=
  ∀ (n : ℕ) (p : Form (Option (Fin n))) (v : Fin n → Z), InModel H v →
    (∃ x ∈ W, p.sat W S (bindVar x v)) → ∃ x ∈ H, p.sat W S (bindVar x v)

variable {H W : Z} {S : Z → Prop}

/-- Tarski–Vaught on finite variable types, including the nested Option types. -/
theorem witnesses_finite (h : Witnesses H W S) [Fintype α] {v : α → Z}
    (hv : InModel H v) (p : Form (Option α))
    (he : ∃ x ∈ W, p.sat W S (bindVar x v)) :
    ∃ x ∈ H, p.sat W S (bindVar x v) := by
  let e := Fintype.equivFin α
  let v' := v ∘ e.symm
  have hid : v' ∘ e = v := funext fun i => congrArg v (e.symm_apply_apply i)
  have eq (x : Z) :
      (rename (Option.map e) p).sat W S (bindVar x v') ↔ p.sat W S (bindVar x v) := by
    rw [sat_rename, bind_comp, hid]
  obtain ⟨x, hx, hp⟩ := he
  obtain ⟨y, hy, hq⟩ := h _ _ v' (fun i => hv (e.symm i)) ⟨x, hx, (eq x).mpr hp⟩
  exact ⟨y, hy, (eq y).mp hq⟩

theorem tv_sat (sub : H ⊆ W) (h : Witnesses H W S) (p : Form α) :
    ∀ [Fintype α] (v : α → Z), InModel H v → (p.sat H S v ↔ p.sat W S v) := by
  induction p with
  | eq | mem | pred => intros; rfl
  | neg p ih => intro _ v hv; exact not_congr (ih v hv)
  | conj p q ih ih' => intro _ v hv; exact and_congr (ih v hv) (ih' v hv)
  | ex p ih =>
    intro _ v hv
    have hb (x : Z) (hx : x ∈ H) : InModel H (bindVar x v) := by
      intro i
      cases i with
      | none => exact hx
      | some j => exact hv j
    constructor
    · rintro ⟨x, hx, hp⟩
      exact ⟨x, sub hx, (ih _ (hb x hx)).mp hp⟩
    · intro he
      obtain ⟨x, hx, hp⟩ := witnesses_finite h hv p he
      exact ⟨x, hx, (ih _ (hb x hx)).mpr hp⟩

theorem tv_elementary (sub : H ⊆ W) (h : Witnesses H W S) :
    Elementary S H W id :=
  ⟨fun _ hx => sub hx, fun _ p v hv => tv_sat sub h p v hv⟩

def pick (W : Z) (S : Z → Prop) (p : Form (Option α)) (v : α → Z) : Z := by
  classical
  exact if h : ∃ x ∈ W, p.sat W S (bindVar x v) then h.choose else ∅

theorem pick_spec {p : Form (Option α)} {v : α → Z}
    (h : ∃ x ∈ W, p.sat W S (bindVar x v)) :
    pick W S p v ∈ W ∧ p.sat W S (bindVar (pick W S p v) v) := by
  unfold pick
  rw [dite_eq_left h]
  exact h.choose_spec

def output (W : Z) (S : Z → Prop) (a : Set Z) : Set Z :=
  ⋃ (n : ℕ) (p : Form (Option (Fin n))),
    Set.range (fun v : Fin n → a => pick W S p (fun i => (v i).val))

theorem output_countable (W : Z) (S : Z → Prop) {a : Set Z} (ha : a.Finite) :
    (output W S a).Countable := by
  have := ha.countable.to_subtype
  apply Set.countable_iUnion
  intro n
  have := formula_countable (Option (Fin n))
  exact Set.countable_iUnion fun _ => Set.countable_range _

def system (W : Z) (P : ℕ → Z → Prop) : Ops Z where
  val a := ⋃ n, output W (P n) a
  cnt _ ha := Set.countable_iUnion fun n => output_countable W (P n) ha

theorem closed_witness {P : ℕ → Z → Prop}
    (h : (system W P).Closed (W : Set Z) (H : Set Z)) (k : ℕ) : Witnesses H W (P k) := by
  intro n p v hv he
  have hout : pick W (P k) p v ∈ output W (P k) (Set.range v) := by
    refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨p, ?_⟩⟩
    exact ⟨fun i => ⟨v i, Set.mem_range_self i⟩, rfl⟩
  have hs : Set.range v ⊆ (H : Set Z) := by
    rintro _ ⟨i, rfl⟩
    exact hv i
  have hpk := pick_spec he
  exact ⟨_, h _ (Set.finite_range v) hs ⟨Set.mem_iUnion.mpr ⟨k, hout⟩, hpk.1⟩, hpk.2⟩

/-- A countable substructure simultaneously elementary in the individual
one-predicate expansions indexed by the natural numbers. -/
theorem countable_many (W : Z) (P : ℕ → Z → Prop) {a : Set Z}
    (ha : a ⊆ (W : Set Z)) (hc : a.Countable) :
    ∃ H : Z, H ⊆ W ∧ a ⊆ (H : Set Z) ∧ (H : Set Z).Countable ∧
      ∀ k, Witnesses H W (P k) ∧ Elementary (P k) H W id := by
  let y := (system W P).hull (W : Set Z) a
  have hy : y ⊆ (W : Set Z) := (system W P).hull_subset _ ha
  let H := ZFSet.sep (· ∈ y) W
  have eq : (H : Set Z) = y := by
    ext x
    exact ZFSet.mem_sep.trans ⟨And.right, fun hx => ⟨hy hx, hx⟩⟩
  have sub : H ⊆ W := fun _ hx => (ZFSet.mem_sep.mp hx).1
  have hs : a ⊆ (H : Set Z) := eq.symm ▸ (system W P).subset_hull _ a
  have hc' : (H : Set Z).Countable := eq.symm ▸ (system W P).hull_countable _ hc
  have hcl : (system W P).Closed (W : Set Z) (H : Set Z) := by
    rw [eq]
    exact (system W P).hull_closed _ _
  exact ⟨H, sub, hs, hc', fun k => ⟨closed_witness hcl k, tv_elementary sub (closed_witness hcl k)⟩⟩

theorem countable_hull (W : Z) (S : Z → Prop) {a : Set Z}
    (ha : a ⊆ (W : Set Z)) (hc : a.Countable) :
    ∃ H : Z, H ⊆ W ∧ a ⊆ (H : Set Z) ∧ (H : Set Z).Countable ∧ Elementary S H W id := by
  obtain ⟨H, hs, hm, hc', hall⟩ := countable_many W (fun _ => S) ha hc
  exact ⟨H, hs, hm, hc', (hall 0).2⟩

end
end UniversalDet.Comparison.Hull
