import Erdos1183.WordModular
import Erdos1183.CleanChannel

/-! One slow observation and four fast observations at a fixed step.
The slow observation may be at a different offset. The slot can have
been selected against any multiple of the prefix period. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout
open Rows
variable {U : Layout} {a i j k v H : ℕ} {s t : Finset ℤ} {x y : ℤ}


variable {C : Fast.Channel} {R n d : ℕ} {N : Finset ℕ} {u : Fin 4 → Fin n}

theorem residues [NeZero R] (h : C.Valid) (hr : C.period ∣ R)
    (hu : StrictMono u) (he : C.Matches u d N) (c : ℤ) :
    ∃ T : Finset (ZMod R), (∀ x ∈ N, ((c+x:ℤ):ZMod R) ∈ T) ∧
      T.card * C.U (C.index d) ≤ (2*C.massLoss n)*R := by
  let J := N.image (· % R)
  have hh : C.Matches u d J := by
    intro x hx y hy i
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    rw [h.move ((Nat.mod_modEq x R).of_dvd hr),h.move ((Nat.mod_modEq y R).of_dvd hr)]
    exact he _ hx' _ hy' i
  have hp : 0 < R := NeZero.pos _
  have hJ := h.interval (a := 0) hu (Nat.le_of_dvd hp hr) J (by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact ⟨Nat.zero_le _,by simpa using Nat.mod_lt y hp⟩) hh
  refine ⟨J.image (fun r : ℕ => (c:ZMod R)+(r:ZMod R)),?_,?_⟩
  · intro x hx
    refine mem_image.mpr ⟨x%R,mem_image_of_mem _ hx,?_⟩
    rw [Int.cast_add,Int.cast_natCast,ZMod.natCast_mod]
  · rw [mul_comm]
    exact (Nat.mul_le_mul_left _ card_image_le).trans hJ

def footprint (c : ℤ) (N : Finset ℕ) := N.image fun x : ℕ => c+x

theorem footprint_card (c : ℤ) (N : Finset ℕ) : (footprint c N).card = N.card :=
  card_image_of_injective (f := fun x : ℕ => c+x) _ (fun _ _ he => Int.ofNat_inj.mp (add_left_cancel he))

theorem incidence [NeZero R] (hh : C.Valid) (hr : C.period ∣ R)
    (hu : StrictMono u) (he : C.Matches u d N)
    {c : ℤ} (h : U.Window a i v (footprint c N))
    (hk : k < i) (ha : a ≤ k)
    (hunit : (U.D k).Coprime R) (hm : (U.slot k).Mixes R) :
    N.card * C.U (C.index d) * factor U i v ≤
      U.invoice a i * (2*C.massLoss n*(U.slot k).q^2) * (v*U.D i) := by
  obtain ⟨T,ht,hmass⟩ := residues hh hr hu he c
  have hc := h.modular hk ha hunit hm (T := T) (by
    intro x hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    exact ht _ hx') hmass
  rwa [footprint_card] at hc

end Layout
end
end Erdos1183.Word
