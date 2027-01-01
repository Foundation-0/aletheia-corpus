import UniversalDet.DenseList
import UniversalDet.CheckedNames
/-! The ground positive decision table for a single arbitrary raw name.
We use a check based at one filter member. No top element is required. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration Search.Code

def table (M P R t τ B : Z) :=
  (prod B P).sep fun z => ∃ x ∈ B, ∃ p ∈ P, z = pair x p ∧
    ∃ y ∈ M, Trace Collects M t x y ∧ Reply M P R y τ p

variable {M P R t τ B p q g x : Z}

theorem table_mem (b : Base M P R) (ht : t ∈ M) (hn : τ ∈ M) (hb : B ∈ M) :
    table M P R t τ B ∈ M := by
  let v := ![B,P,t,R,τ]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact hb
    · exact b.order.conditions
    · exact ht
    · exact b.order.order
    · exact hn
  have e : Expressible (fun W (w : Option (Fin 5) → Z) =>
      ∃ x ∈ w (some 0), ∃ p ∈ w (some 1), w none = pair x p ∧
      ∃ y ∈ W, Trace Collects W (w (some 2)) x y ∧
        Reply W (w (some 1)) (w (some 3)) y (w (some 4)) p) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj
    · apply Expressible.ordered
    apply Expressible.bound
    apply Expressible.conj
    · apply trace_code collects_code
    · apply reply_code
  exact e.sep b.model (b.model.product hb b.order.conditions) _ hv

theorem table_iff (m : ModelsZF M) (ht : t ∈ M) (hb : B ∈ M) :
    pair x p ∈ table M P R t τ B ↔
      x ∈ B ∧ p ∈ P ∧ Reply M P R (check t x) τ p := by
  rw [table,mem_sep]
  constructor
  · rintro ⟨_,z,hz,q,hq,k,y,hy,v,w⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    rw [(check_iff m ht (m.trans _ hb hz) hy).mp v] at w
    exact ⟨hz,hq,w⟩
  · rintro ⟨hx,hp,h⟩
    obtain ⟨hy,k⟩ := (check_recursive m ht).total (m.trans _ hb hx)
    exact ⟨pair_mem_prod.mpr ⟨hx,hp⟩,x,hx,p,hp,rfl,_,hy,k,h⟩

structure TableFor (P R g B τ T : Z) : Prop where
  decreasing : ∀ x ∈ B, ∀ p ∈ P, ∀ q ∈ P, relates R q p → pair x p ∈ T → pair x q ∈ T
  truth : ∀ x ∈ B, x ∈ val g τ ↔ ∃ p ∈ g, pair x p ∈ T

theorem reads (b : Base M P R) (gen : Generic M P R g) (ht : t ∈ g)
    (hn : τ ∈ M) (hb : B ∈ M) :
    TableFor P R g B τ (table M P R t τ B) := by
  have tk := b.point (gen.cond _ ht)
  constructor
  · intro x hx p _ q hq l h
    exact (table_iff b.model tk hb).mpr ⟨hx,hq,
      b.reply_mono (check_mem b.model tk (b.model.trans _ hb hx))
        ((table_iff b.model tk hb).mp h).2.2 l⟩
  · intro x hx
    have e := b.mem_truth gen (check_mem b.model tk (b.model.trans _ hb hx)) hn
    rw [val_check ht] at e
    apply e.trans
    apply exists_congr
    intro p
    apply and_congr_right
    intro hp
    rw [table_iff b.model tk hb,and_iff_right hx,and_iff_right (gen.cond _ hp)]
end
end UniversalDet.Forcing
