import UniversalDet.LimitInputs

/-!
# Bounds on partial ordinal answers

An answer is a triple (x,i,p), coded as nested pairs in a set F.
Different answers at the same x must come from incompatible conditions.
The exterior chain condition bounds the possible answers, uniformly
on a small set of inputs. This first-order boundedness test descends to
the collapsed order even though the countable ordinal is singular in V.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Cardinal
open scoped Cardinal

def Answers (F X I P R : Z) : Prop :=
  ∀ x ∈ X, ∀ i ∈ I, ∀ p ∈ P, pair (pair x i) p ∈ F →
    ∀ j ∈ I, ∀ q ∈ P, pair (pair x j) q ∈ F → OrderTest.Common P R p q → i = j

def Bounded (F X I P : Z) : Prop :=
  ∃ a ∈ I, ∀ x ∈ X, ∀ i ∈ I, ∀ p ∈ P, pair (pair x i) p ∈ F → i ∈ a

variable {F X P R : Z} {κ : Ord}

theorem pair_link {α : Type} (x i p f : α) : Expressible
    (fun _ v => pair (pair (v x) (v i)) (v p) ∈ v f) := by
  have h : Expressible (fun W (v : α → Z) =>
      ∃ y ∈ W, y = pair (v x) (v i) ∧ pair y (v p) ∈ v f) := by firstOrder
  obtain ⟨φ,hφ⟩ := h
  refine ⟨φ,fun W m S v hv => (hφ W m S v hv).trans ?_⟩
  constructor
  · rintro ⟨_,_,rfl,hp⟩
    exact hp
  · exact fun hp => ⟨_,fst_in m (m _ (hv f) hp),rfl,hp⟩

theorem answers_code : Expressible (fun _ (v : Fin 5 → Z) =>
    Answers (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  unfold Answers OrderTest.Common
  repeat' first
    | apply pair_link
    | apply Expressible.link
    | apply Expressible.boundedAll
    | apply Expressible.bounded
    | apply Expressible.conj
    | apply Expressible.impl
    | apply Expressible.eq

theorem bounded_code : Expressible (fun _ (v : Fin 4 → Z) =>
    Bounded (v 0) (v 1) (v 2) (v 3)) := by
  unfold Bounded
  repeat' first
    | apply pair_link
    | apply Expressible.member
    | apply Expressible.boundedAll
    | apply Expressible.bounded
    | apply Expressible.impl

/-- Exterior assumptions at a chosen cut. -/
structure RegularOrder (κ : Ord) (P R : Z) : Prop where
  initial : κ.cof.ord = κ
  inaccessible : κ.cof.IsInaccessible
  chain : OrderTest.Chain κ P R

namespace RegularOrder
variable (c : RegularOrder κ P R)
include c

theorem small (hx : X.rank < κ) : #X < Cardinal.lift.{1} κ.cof :=
  base_small c.inaccessible (mem_vonNeumann.mpr (hx.trans_eq c.initial.symm))

theorem one (a : Answers F X κ.toZFSet P R) {x : Z} (hx : x ∈ X) :
    ∃ j < κ, ∀ i < κ, ∀ p ∈ P, pair (pair x i.toZFSet) p ∈ F → i < j := by
  let I := {i : Set.Iio κ // ∃ p ∈ P, pair (pair x i.val.toZFSet) p ∈ F}
  have lt : #I < Cardinal.lift.{1} κ.cof := by
    by_contra! bad
    have le : #(Set.Iio κ) ≤ #I := by
      rw [Ordinal.cardinalMk_Iio]
      have eq : κ.card = κ.cof := by
        exact (congrArg Ordinal.card c.initial.symm).trans (card_ord κ.cof)
      rwa [eq]
    obtain ⟨u⟩ := le
    classical
    let f (i : Ord) := if hi : i < κ then (u ⟨i,hi⟩).property.choose else ∅
    have spec (i : Ord) (hi : i < κ) :
        f i ∈ P ∧ pair (pair x (u ⟨i,hi⟩).val.val.toZFSet) (f i) ∈ F := by
      unfold f
      rw [dite_eq_left hi]
      exact (u ⟨i,hi⟩).property.choose_spec
    obtain ⟨i,hi,j,hj,ne,compatible⟩ := c.chain f (fun i h => (spec i h).1)
    have e := a x hx _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (u ⟨i,hi⟩).val.property)
      _ (spec i hi).1 (spec i hi).2
      _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (u ⟨j,hj⟩).val.property)
      _ (spec j hj).1 (spec j hj).2 compatible
    have eq : u ⟨i,hi⟩ = u ⟨j,hj⟩ := Subtype.ext (Subtype.ext (Ordinal.toZFSet_injective e))
    exact ne (congrArg Subtype.val (u.injective eq))
  let g (i : I) := i.val.val
  have h : (⨆ i, g i + 1) < κ := by
    apply Ordinal.lift_iSup_add_one_lt_of_lt_cof _ (fun i => i.val.property)
    rwa [lift_uzero,← Ordinal.lift_cof]
  exact ⟨_,h,fun i hi p hp e => Ordinal.lt_iSup_add_one g ⟨⟨i,hi⟩,p,hp,e⟩⟩

theorem bounded (hx : X.rank < κ) (a : Answers F X κ.toZFSet P R) :
    Bounded F X κ.toZFSet P := by
  let f (x : X) := (c.one a x.property).choose
  have h : (⨆ x, f x + 1) < κ := by
    apply Ordinal.lift_iSup_add_one_lt_of_lt_cof _ (fun x => (c.one a x.property).choose_spec.1)
    rw [lift_uzero,← Ordinal.lift_cof]
    exact c.small hx
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr h,?_⟩
  intro x xh i ih p hp e
  obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ih
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (((c.one a xh).choose_spec.2 j hj p hp e).trans
    (Ordinal.lt_iSup_add_one f ⟨x,xh⟩))

end RegularOrder

theorem Map.bound_answers {M N : Z} {π : Z → Z} (e : Map M N π)
    (hf : F ∈ M) (hx : X ∈ M) (hk : κ.toZFSet ∈ M) (hp : P ∈ M) (hr : R ∈ M)
    (ord : RegularOrder (up π κ) (π P) (π R)) (small : (π X).rank < up π κ)
    (a : Answers F X κ.toZFSet P R) : Bounded F X κ.toZFSet P := by
  let v := ![F,X,κ.toZFSet,P,R]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact hf
    · exact hx
    · exact hk
    · exact hp
    · exact hr
  have h : Answers (π F) (π X) (π κ.toZFSet) (π P) (π R) :=
    (answers_code.transfer e.elem e.left e.right v hv).mp a
  rw [e.ord hk] at h
  have b := ord.bounded small h
  let w := ![F,X,κ.toZFSet,P]
  have hw : InModel M w := by
    intro i
    fin_cases i
    · exact hf
    · exact hx
    · exact hk
    · exact hp
  apply (bounded_code.transfer e.elem e.left e.right w hw).mpr
  change Bounded (π F) (π X) (π κ.toZFSet) (π P)
  rwa [e.ord hk]

end
end UniversalDet.Limit
