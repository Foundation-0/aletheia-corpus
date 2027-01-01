import Continuum.Heredity
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}
open CanonicalContinuum.Coding UniversalDet.Search.Code
variable {D J H : Z}

open CanonicalContinuum.Tag
variable {β₀ κ : UniversalDet.Ord}
variable {F H : Z}
local notation "M₁" => extension B F
local notation "V₁" => extension M₁ G
local notation "I₁" => vertices B β₀
local notation "R₁" => relation B β₀
local notation "K₁" => κ.toZFSet
local notation "P₁" => poset M₁ I₁ R₁ K₁ I₁
local notation "S₁" => inclusion P₁

open UniversalDet.Companion
variable {Ω : Cardinal.{0}} {ν : UniversalDet.Ord}

/-- The downward part of the comparison has no geology hypothesis. -/
structure Transfer (B C : Z) : Prop where
  model : ModelsZFC B
  shared : Shared B C
  trace : ∀ T : Z → Prop, (∀ y : Z, y.IsOrdinal → T y) →
    (∀ x ∈ C, T x → x ∈ B) → Descent B C T T

def With (z x : Z) := x.IsOrdinal ∨ x = z

theorem First.transfer (u : First B P R t F) (k : Omega.Big M₁ κ) (l : PowerBound M₁ κ)
    (h : β₀ + Ordinal.omega0 < κ) (g : Generic M₁ P₁ S₁ G) :
    Transfer B V₁ := by
  have a := (u.shared.ordinals _).mp k.card.1
  have b : β₀.toZFSet ∈ B := u.ground.1.trans _ a (Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (lt_trans (lt_add_of_pos_right _ Ordinal.omega0_pos) h))
  have s := (Tag.prepared u.shared.model k l u.ground.1 u.shared.ground b h).toArena
  exact ⟨u.ground,coding_second u.ground u.count u.order u.greatest u.closed u.generic s g,
    fun _ o => u.descend o s h g⟩

namespace Transfer
variable (d : Transfer B C)
include d

theorem old_ord (a : x ∈ C) (b : x.IsOrdinal) : x ∈ B := by
  rw [← b.toZFSet_rank_eq] at a ⊢
  exact (d.shared.ordinals _).mp a

theorem down : Descent B C ZFSet.IsOrdinal ZFSet.IsOrdinal :=
  d.trace _ (fun _ i => i) (fun _ a b => d.old_ord a b)

theorem with_old (k : z ∈ B) : Descent B C (With z) (With z) :=
  d.trace _ (fun _ i => .inl i) fun _ a b => b.elim (d.old_ord a) fun e => e.symm ▸ k

theorem old_list (s : ℕ → Z) (h : seqZ s ∈ C) (o : ∀ i, (s i).IsOrdinal) :
    seqZ s ∈ B ∧ ∀ i, s i ∈ B ∧ (s i).IsOrdinal := by
  have w (i) := d.old_ord (snd_in d.shared.model.1.trans
    (d.shared.model.1.trans _ h ((seqZ_apply s i _).mpr rfl))) (o i)
  exact ⟨(d.shared.lists d.model.1 s w).mp h,fun i => ⟨w i,o i⟩⟩

theorem determined (u : UniversalOD B) : UniversalOD C := by
  intro ν h l A a o
  have v := (d.shared.ordinals _).mp h
  obtain ⟨p,k⟩ := pay_down d.model.1 d.shared d.down v a (od_iff.mp o)
  exact (d.shared.games d.model.1 v p).2.2.1.mpr (u _ v l A p (od_iff.mpr k))

theorem paper (w : Integration.Joint Ω D K B) (hv : ν.toZFSet ∈ C) (p : 0 < ν)
    (a : IsPayoff C ν.toZFSet A) (s : ℕ → Z) (hs : seqZ s ∈ C)
    (o : ∀ j, (s j).IsOrdinal) (e : Def C (With (seqZ s)) A) :
    seqZ s ∈ D ∧ A ∈ D ∧ WinnerIn B ν.toZFSet A ∧ WinnerIn C ν.toZFSet A ∧
      (∀ i, Wins C ν.toZFSet A i ↔ Wins B ν.toZFSet A i) := by
  obtain ⟨b,c⟩ := d.old_list s hs o
  have v := (d.shared.ordinals _).mp hv
  obtain ⟨l,u⟩ := pay_down d.model.1 d.shared (d.with_old b) v a e
  obtain ⟨_,_,φ,f,r,j,k⟩ := def_iff.mp u
  exact paper_sequences w d.shared _ v p l s b c φ f r j k

theorem equal (h : Class C ZFSet.IsOrdinal B) :
    HOD C = HOD B ∧
    (∀ X ∈ B, ∀ A, (IsPayoff C X A ∧ OD C A) ↔ (IsPayoff B X A ∧ OD B A)) ∧
    (∀ X ∈ B, ∀ z ∈ B, ∀ A, (IsPayoff C X A ∧ Def C (With z) A) ↔
      (IsPayoff B X A ∧ Def B (With z) A)) ∧
    (UniversalOD C ↔ UniversalOD B) := by
  have e (X) (v : X ∈ B) (A) : (IsPayoff C X A ∧ OD C A) ↔ (IsPayoff B X A ∧ OD B A) := by
    rw [od_iff,od_iff]
    exact pay_equal d.model.1 d.shared d.down h v
  refine ⟨hod_equal d.model.1 d.shared d.down h,e,?_,?_,d.determined⟩
  · exact fun _ v _ k _ => pay_equal d.model.1 d.shared (d.with_old k)
      (h.enlarge fun _ i => .inl i) v
  intro u ν v l A a o
  obtain ⟨b,c⟩ := (e _ v _).mpr ⟨a,o⟩
  exact (d.shared.games d.model.1 v a).2.2.1.mp (u ν (d.shared.ground v) l A b c)

end Transfer
end
end CanonicalContinuum.Definition
