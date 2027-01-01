import Erdos1183.Menu

/-! Reconstruct fine phases at the unshifted digit from matches with
three possibly different reference trajectories. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

variable {α ι : Type*} {s : Finset α} {M : ℕ} {r : Chart ι M}
    {U V : α → ℤ} {b : Choice p} {q L B C : ℤ} {k l R : ℕ}

variable {D : ℤ} {X Y : α → ℤ}

def seen (b : Choice p) (L B D : ℤ) (X Y : α → ℤ) (x : α) (t : ℤ) :=
  joint b L B ((X x+t*Y x)/D)

def phaseCost (M m : ℕ) := carryCost 3 M * tripleCost 3 M m

theorem Tame.three_to_origin (H : Tame b M q L B C)
    (hD : 0 < D) {a u v : ℤ}
    (ha : 0 ≤ a) (hu : a < u) (hv : u < v) (hl : v ≤ M)
    (h1 : Fixed s (fun x => seen b L B D X Y x a))
    (h2 : Fixed s (fun x => seen b L B D X Y x u))
    (h3 : Fixed s (fun x => seen b L B D X Y x v)) :
    Few s (fun x => joint b L B (X x/D)) (phaseCost M m) := by
  let Z := fun x => X x + a*Y x
  let t : Fin 3 → ℤ := ![u-a,v-a,-a]
  have ht : ∀ i, |t i| ≤ M := by
    intro i; fin_cases i <;> simp [t,abs_le] <;> omega
  have he1 (x : α) : Z x+t 0*Y x = X x+u*Y x := by change X x+a*Y x+(u-a)*Y x = _; ring
  have he2 (x : α) : Z x+t 1*Y x = X x+v*Y x := by change X x+a*Y x+(v-a)*Y x = _; ring
  have he3 (x : α) : Z x+t 2*Y x = X x := by change X x+a*Y x + -a*Y x = _; ring
  have h2' : Fixed s (fun x => observed (joint b L B) D t Z Y x 0) := by
    intro x hx y hy
    dsimp only [observed]
    rw [he1,he1]; exact h2 x hx y hy
  have h3' : Fixed s (fun x => observed (joint b L B) D t Z Y x 1) := by
    intro x hx y hy
    dsimp only [observed]
    rw [he2,he2]; exact h3 x hx y hy
  have hj := H.triple_floor (X := Z) (Y := Y) hD ht h1 (i := 0) (j := 1)
    (by change u-a ≠ 0; omega) (by change v-a ≠ 0; omega)
    (by change u-a ≠ v-a; omega) h2' h3'
  rw [Fintype.card_fin] at hj
  refine hj.of_fibers ?_
  intro x _ y _ he
  have e := congrFun he 2
  unfold observed at e
  rw [he3,he3] at e
  exact e


def ThreeIn (M : ℕ) (T : Finset (MainKey m)) (f : ℤ → MainKey m) : Prop :=
  ∃ a u v : ℤ, 0 ≤ a ∧ a < u ∧ u < v ∧ v ≤ M ∧ f a ∈ T ∧ f u ∈ T ∧ f v ∈ T

def paletteCost (M m r : ℕ) := ((M+1)*r)^3 * phaseCost M m

theorem Tame.origin_palette (H : Tame b M q L B C)
    (hD : 0 < D) (T : Finset (MainKey m))
    (ht : ∀ x ∈ s, ThreeIn M T (seen b L B D X Y x)) :
    Few s (fun x => joint b L B (X x/D)) (paletteCost M m T.card) := by
  let A := Icc (0:ℤ) (M:ℤ) ×ˢ T
  let R := A ×ˢ A ×ˢ A
  have hc : R.card = ((M+1)*T.card)^3 := by
    have hh : (Icc (0:ℤ) (M:ℤ)).card = M+1 := by rw [Int.card_Icc]; omega
    simp only [R,A,card_product,hh]; ring
  let test := fun x (z : ℤ × MainKey m) => seen b L B D X Y x z.1 = z.2
  let p := fun x (v : (ℤ × MainKey m) × (ℤ × MainKey m) × (ℤ × MainKey m)) =>
    v.1.1 < v.2.1.1 ∧ v.2.1.1 < v.2.2.1 ∧ test x v.1 ∧ test x v.2.1 ∧ test x v.2.2
  unfold paletteCost
  rw [← hc]
  apply few_cases R p
  · intro x hx
    obtain ⟨a,u,v,ha,hu,hv,hm,h1,h2,h3⟩ := ht x hx
    let tag := fun z => (z,seen b L B D X Y x z)
    refine ⟨(tag a,tag u,tag v),?_,hu,hv,rfl,rfl,rfl⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr (by dsimp [tag]; omega),h1⟩,mem_product.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr (by dsimp [tag]; omega),h2⟩,mem_product.mpr ⟨mem_Icc.mpr (by dsimp [tag]; omega),h3⟩⟩⟩
  · intro z hz u _ he
    rcases u.eq_empty_or_nonempty with e|⟨x,hx⟩
    · exact ⟨∅,by simp,by simp [e]⟩
    have ha := (mem_Icc.mp (mem_product.mp (mem_product.mp hz).1).1).1
    have hv := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_product.mp hz).2).2).1).2
    obtain ⟨h1,h2,_⟩ := he x hx
    apply H.three_to_origin (Y := Y) hD ha h1 h2 hv
    · exact fun i hi j hj => (he i hi).2.2.1.trans (he j hj).2.2.1.symm
    · exact fun i hi j hj => (he i hi).2.2.2.1.trans (he j hj).2.2.2.1.symm
    · exact fun i hi j hj => (he i hi).2.2.2.2.trans (he j hj).2.2.2.2.symm

end
end Erdos1183.Slot
