import Continuum.TwoGrounds

/- Bound the actual decision table in a countable ground via a higher elementary map. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

open UniversalDet.Search.Code
variable {L : Language} {E : Expanded} {K : Z} {high : Bool}

variable {τ : Ord}

variable {F x p q r i I : Z}
local notation "Δ" => δ.toZFSet
local notation "src" => rankIn K b

def Contact (F I P R x r : Z) := ∃ i ∈ I, ∃ p ∈ P, pair (pair x i) p ∈ F ∧ OrderTest.Common P R p r

theorem contact : Expressible (fun _ (v : Fin 6 → Z) =>
    Contact (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  unfold Contact OrderTest.Common
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj
  · apply Limit.pair_link
  firstOrder

theorem bound_by_link (l : Seed.Link K src (rankIn K d) δ jmp j)
    (k : b.toZFSet ∈ K) (p : b < jmp) (u : Ordinal.omega0 < δ)
    (hp : P ∈ src) (hr : R ∈ src) (hf : F ∈ src) (hx : X ∈ rankIn K δ)
    (low : P ⊆ rankIn K δ) (refl : ∀ p ∈ P, relates R p p)
    (proj : OrderTest.Projects P R (j P) (j R))
    (a : Answers F X Δ P R) : Bounded F X Δ P := by
  have e := tagged l k p u
  have w := combined l
  have m := l.critical.source
  have n := l.outer
  have h := l.critical.high
  have fix (y) (v : y ∈ rankIn K δ) : j y = y :=
    e.fixed (rankIn_iff.mp v).1 (rankIn_iff.mp v).2
  have x := rankIn_iff.mpr ⟨(rankIn_iff.mp hx).1,(rankIn_iff.mp hx).2.trans e.src⟩
  have a' : Answers (j F) (j X) (j Δ) (j P) (j R) :=
    (answers_code.transfer w m.trans n.trans ![F,X,Δ,P,R] (by
      intro i; fin_cases i; exact hf; exact x; exact h; exact hp; exact hr)).mp a
  by_contra bad
  have t : ¬ Bounded (j F) (j X) (j Δ) (j P) :=
    mt (bounded_code.transfer w m.trans n.trans ![F,X,Δ,P] (by
      intro i; fin_cases i; exact hf; exact x; exact h; exact hp)).mpr bad
  rw [fix _ hx] at a' t
  have z : ¬ ∀ x ∈ X, ∀ i ∈ j Δ, ∀ p ∈ j P, pair (pair x i) p ∈ j F → i ∈ Δ :=
    fun v => t ⟨_,l.critical.moved,v⟩
  push Not at z
  obtain ⟨y,yx,i,hi,q,hq,edge,large⟩ := z
  obtain ⟨r,g,compat⟩ := proj q hq
  obtain ⟨t,ht,tr,tq⟩ := compat _ g ⟨r,g,refl _ g,refl _ g⟩
  have hit : Contact (j F) (j Δ) (j P) (j R) (j y) (j r) := by
    rw [fix _ (rankIn_trans n.trans _ _ hx yx),fix _ (low g)]
    exact ⟨i,hi,q,hq,edge,t,ht,tq,tr⟩
  have ys := m.trans _ x yx
  have z' : Contact F Δ P R y r :=
    (contact.transfer w m.trans n.trans ![F,Δ,P,R,y,r] (by
      intro i; fin_cases i; exact hf; exact h; exact hp; exact hr; exact ys; exact m.trans _ hp g)).mpr hit
  obtain ⟨o,ho,v,hv,s,c⟩ := z'
  have ent := w.entry m.trans n.trans hf s
  have big := (w.mem (m.trans _ h ho) h).mp ho
  have good := (w.mem (m.trans _ hp hv) hp).mp hv
  have ord : j o = o := by
    obtain ⟨β,b,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ho
    exact l.critical.fixed _ b
  rw [ord] at big
  rw [fix _ (low hv)] at good
  have a₁ := m.trans _ hf s
  rw [w.ordered m.trans n.trans ys (m.trans _ h ho) (fst_in m.trans a₁),
    fix _ (rankIn_trans n.trans _ _ hx yx),ord,fix _ (low hv)] at ent
  have eq := a' _ yx _ big _ good ent _ hi _ hq edge (compat _ hv c)
  exact large (eq ▸ ho)

end
end CanonicalContinuum.Reuse
