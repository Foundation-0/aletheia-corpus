import Erdos1183.WordStill
import Erdos1183.WordLoad

/-! Ordinary digits along arbitrary signed progressions. A repeated
digit or a second prescribed digit removes the radix cost. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

variable {α ι : Type*} [Fintype ι] {s : Finset α} {M : ℕ} {t : ι → ℤ} {X Y : α → ℤ}


def stream {β : Type*} (F : ℤ → β) (t : ι → ℤ) (X Y : α → ℤ) (x : α) (i : ι) :=
  F (X x+t i*Y x)

def digitCost (n M : ℕ) := carryCost n M * linCost n M

variable {D P k l : ℕ}
open Row.Chart

theorem digit_few (hd : 0 < D) (hp : 0 < P) (hm : 0 < M) (ht : ∀ i, |t i| ≤ M)
    (hu : Few s (fun x => Digits.read D P (X x)) k)
    (hv : Few s (fun x => Digits.read D P (Y x)) l) :
    Few s (stream (Digits.read D P) t X Y) (k*l*digitCost (Fintype.card ι) M) := by
  refine (hu.pair hv).after ?_
  intro z hz hf
  unfold digitCost
  apply few_by_chart (F := fun u : ℤ => u%(P:ℤ)) (X := X) (Y := Y)
    (D := D) (by exact_mod_cast hd) hm ht
  intro w hw r _ _
  have hu : Fixed w (fun x => modBin P 1 (1*(X x/(D:ℤ)))) := by
    intro x hx y hy
    simp only [modBin,one_mul,Int.ediv_one]
    exact (Prod.mk.inj (hf _ (hw hx) _ (hw hy))).1
  have hv : Fixed w (fun x => modBin P 1 (1*(Y x/(D:ℤ)))) := by
    intro x hx y hy
    simp only [modBin,one_mul,Int.ediv_one]
    exact (Prod.mk.inj (hf _ (hw hx) _ (hw hy))).2
  have hh := r.linear (U := fun x => X x/(D:ℤ)) (V := fun x => Y x/(D:ℤ))
    (J := 1) (by decide : (0:ℤ)<1) (by omega) hu hv
  unfold Chart.lin at hh
  simpa only [modBin,one_mul,Int.ediv_one] using hh

theorem digit_any (P : ℕ) (hp : 0 < P) (D : ℕ) (X : α → ℤ) :
    Few s (fun x => Digits.read D P (X x)) P :=
  Layout.few_residue (fun x => X x/(D:ℤ)) hp

def againCost (n M : ℕ) := carryCost n M * (slopeCost M * linCost n M)

theorem digit_again (hd : 0 < D) (hp : 0 < P) (hm : 0 < M) (ht : ∀ i, |t i| ≤ M)
    (hu : Fixed s (fun x => Digits.read D P (X x))) {i j : ι} (hij : t i ≠ t j)
    (he : ∀ x ∈ s, stream (Digits.read D P) t X Y x i = stream (Digits.read D P) t X Y x j) :
    Few s (stream (Digits.read D P) t X Y) (againCost (Fintype.card ι) M) := by
  unfold againCost
  apply few_by_chart (F := fun u : ℤ => u%(P:ℤ)) (X := X) (Y := Y)
    (D := D) (by exact_mod_cast hd) hm ht
  intro w hw r ht' hr
  let A := fun x => X x/(D:ℤ)
  let V := fun x => Y x/(D:ℤ)
  have ha : Fixed w (fun x => modBin P 1 (1*A x)) := by
    simp only [modBin,one_mul,Int.ediv_one]; exact hu.restrict hw
  have hv := slope_from_pair (U := A) (V := V) (J := 1) (P := P)
    (by decide : (0:ℤ) < 1) (by omega) (r := r) (i := i) (j := j)
    (by rwa [ht']) (s := w) (by
      intro x hx
      simp only [Chart.lin,modBin,one_mul,Int.ediv_one,A,V,← hr x hx]
      exact he x (hw hx))
  have hh := r.linear_words (U := A) (V := V) (J := 1) (by decide : (0:ℤ)<1) (by omega) ha hv
  unfold Chart.lin at hh
  simpa only [modBin,one_mul,Int.ediv_one] using hh


theorem digit_next (hd : 0 < D) (hp : 0 < P) (hm : 0 < M) (ht : ∀ i, |t i| ≤ M)
    (hu : Fixed s (fun x => Digits.read D P (X x))) {i : ι} (hi : t i ≠ 0)
    (he : Fixed s (fun x => stream (Digits.read D P) t X Y x i)) :
    Few s (stream (Digits.read D P) t X Y) (againCost (Fintype.card ι) M) := by
  unfold againCost
  apply few_by_chart (F := fun u : ℤ => u%(P:ℤ)) (X := X) (Y := Y)
    (D := D) (by exact_mod_cast hd) hm ht
  intro w hw r ht' hr
  let A := fun x => X x/(D:ℤ)
  let V := fun x => Y x/(D:ℤ)
  have ha : Fixed w (fun x => modBin P 1 (1*A x)) := by
    simp only [modBin,one_mul,Int.ediv_one]; exact hu.restrict hw
  have hv := slope_from_next (U := A) (V := V) (J := 1) (P := P)
    (by decide : (0:ℤ) < 1) (by omega) ha (r := r) (i := i) (by rwa [ht']) (by
      intro x hx y hy
      simp only [Chart.lin,modBin,one_mul,Int.ediv_one,A,V,← hr x hx,← hr y hy]
      exact he x (hw hx) y (hw hy))
  have hh := r.linear_words (U := A) (V := V) (J := 1) (by decide : (0:ℤ)<1) (by omega) ha hv
  unfold Chart.lin at hh
  simpa only [modBin,one_mul,Int.ediv_one] using hh

end
end Erdos1183.Word
