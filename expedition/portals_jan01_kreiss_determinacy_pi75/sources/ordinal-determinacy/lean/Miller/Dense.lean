import Miller.Basic
import Foundations.TowerChoose

/-! The dense witness lemma in ZF, before any maximality or choice. -/
namespace UniversalDet.Miller
noncomputable section
open ZFSet Forcing Iteration Search.Code
variable {M P R p q : Z} {α : Type} {n : ℕ}

theorem raw_mono (b : Base M P R) (φ : Form α) (v : Env α) (l : relates R q p) :
    setCode.forces M (args P R) φ v p → setCode.forces M (args P R) φ v q := by
  induction φ with
  | eq | mem =>
    rintro ⟨r,hr,w,k⟩
    exact ⟨r,hr,b.set_le.mpr (b.chain l (b.set_le.mp w)),k⟩
  | pred => exact id
  | neg => exact fun h _ hr k => h _ hr (b.set_le.mpr (b.chain (b.set_le.mp k) l))
  | conj _ _ ih jh => exact fun h => ⟨ih v h.1,jh v h.2⟩
  | ex _ ih => exact fun ⟨x,hx,h⟩ => ⟨x,hx,ih _ h⟩

theorem raw_regular (b : Base M P R) {φ : Form α} {v : Env α}
    (h : setCode.forces M (args P R) φ v p) : forces M P R p φ v := by
  intro q hq l k
  have t := b.set_le.mp l
  exact k _ hq (b.set_le.mpr (b.reflexive (b.left t))) (raw_mono b _ _ t h)

theorem decided (b : Base M P R) (φ : Form (Option α)) (v : Env α)
    (h : forces M P R p (.ex φ) v) (l : relates R q p) :
    ∃ s ∈ P, relates R s q ∧ setCode.forces M (args P R) (.ex φ) v s := by
  by_contra no
  apply h _ (b.point (b.left l)) (b.set_le.mpr l)
  intro s _ k w
  have u := b.set_le.mp k
  exact no ⟨s,b.left u,u,w⟩

theorem dense_witness (b : Base M P R) (φ : Form (Option α)) (v : Env α)
    (h : forces M P R p (.ex φ) v) (l : relates R q p) :
    ∃ s ∈ P, relates R s q ∧ ∃ t ∈ M, forces M P R s φ (bindVar t v) := by
  obtain ⟨s,hs,k,t,ht,j⟩ := decided b φ v h l
  exact ⟨s,hs,k,t,ht,raw_regular b j⟩

def Decides (φ : Form (Option α)) : Forcing.Binary (Two α) :=
  fun W v x y => forces W (v none) (v (some none)) x φ (bindVar y (v ∘ some ∘ some))

theorem decides_code (φ : Form (Option α)) : Definable (Decides φ) := by
  intro β f x y
  have h := forces_code φ (f none) (f (some none)) x (put y (f ∘ some ∘ some))
  simp only [compose_put] at h
  exact h

end
end UniversalDet.Miller
