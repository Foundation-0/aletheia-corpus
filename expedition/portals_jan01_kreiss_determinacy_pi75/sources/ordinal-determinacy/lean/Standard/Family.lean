import UniversalDet.LimitInaccessible

/-! The standard language has equality, one binary relation and one unary relation.
The same finite syntax is used throughout. Interpretation of the binary relation
is arbitrary, even when the domain is transitive. -/
namespace UniversalDet.Standard
noncomputable section
open ZFSet

structure Model where
  domain : Z
  rel : Z
  mark : Z

def Model.code (M : Model) := pair M.domain (pair M.rel M.mark)

def Model.Valid (M : Model) :=
  M.domain.Nonempty ∧ M.rel ⊆ prod M.domain M.domain ∧ M.mark ⊆ M.domain

def Model.truth (M : Model) : {α : Type} → Form α → (α → Z) → Prop
  | _, .eq i j, v => v i = v j
  | _, .mem i j, v => pair (v i) (v j) ∈ M.rel
  | _, .pred i, v => v i ∈ M.mark
  | _, .neg p, v => ¬ M.truth p v
  | _, .conj p q, v => M.truth p v ∧ M.truth q v
  | _, .ex p, v => ∃ x ∈ M.domain, M.truth p (bindVar x v)

def Embeds (M N : Model) (j : Z → Z) :=
  (∀ x ∈ M.domain, j x ∈ N.domain) ∧
  (∀ x ∈ M.domain, ∀ y ∈ M.domain, j x = j y → x = y) ∧
  ∀ (n : ℕ) (p : Form (Fin n)) (v : Fin n → Z), InModel M.domain v →
    (M.truth p v ↔ N.truth p (j ∘ v))

def Family (Ω : Cardinal.{0}) (A : Z) :=
  A ⊆ vonNeumann Ω.ord ∧ A.card = Ω ∧ ∀ x ∈ A, ∃ M : Model, M.Valid ∧ M.code = x

def StructureVopenka (Ω : Cardinal.{0}) :=
  Ω.IsInaccessible ∧ ∀ A : Z, Family Ω A →
    ∃ M N : Model, M.code ∈ A ∧ N.code ∈ A ∧ M ≠ N ∧ ∃ j, Embeds M N j

theorem Model.code_injective : Function.Injective Model.code := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  change pair a (pair b c) = pair x (pair y z) at h
  obtain ⟨rfl,hpair⟩ := pair_inj.mp h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp hpair
  rfl

theorem Model.parts {M : Model} {W : Z} (t : W.IsTransitive) (h : M.code ∈ W) :
    M.domain ∈ W ∧ M.rel ∈ W ∧ M.mark ∈ W :=
  ⟨fst_in t h, fst_in t (snd_in t h), snd_in t (snd_in t h)⟩

theorem Model.in_rank {M : Model} {Ω : Cardinal.{0}} (h : Ω.IsInaccessible)
    (v : M.Valid) (d : M.domain ∈ vonNeumann Ω.ord) : M.code ∈ vonNeumann Ω.ord := by
  have m := Limit.base_zf h
  exact m.ordered d (m.ordered (mem_vonNeumann_of_subset v.2.1 (m.product d d))
    (mem_vonNeumann_of_subset v.2.2 d))

theorem size_iff {A : Z} {Ω : Cardinal.{0}} :
    A.card = Ω ↔ Nonempty (Ω.ord.toZFSet ≃ A) := by
  rw [← Cardinal.eq,cardinalMk_coe_sort,cardinalMk_coe_sort,Ordinal.card_toZFSet,
      Cardinal.card_ord,Cardinal.lift_inj,eq_comm]

theorem range_size {Ω : Cardinal.{0}} {f : Ω.ord.toZFSet → Z} (inj : Function.Injective f) :
    (ZFSet.range f).card = Ω := by
  let e (i : Ω.ord.toZFSet) : ZFSet.range f := ⟨f i,mem_range.mpr ⟨i,rfl⟩⟩
  refine size_iff.mpr ⟨Equiv.ofBijective e ⟨fun _ _ h => inj (congrArg Subtype.val h),?_⟩⟩
  rintro ⟨y,hy⟩
  obtain ⟨i,rfl⟩ := mem_range.mp hy
  exact ⟨i,rfl⟩

end
end UniversalDet.Standard
