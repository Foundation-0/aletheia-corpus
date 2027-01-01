import Erdos1183.HighSlot

/-! Extract both the initial digit view and the full origin menu from
the same finite family of physical reference trajectories. -/
namespace Erdos1183.Trajectory
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Terminal Erdos1183.Terminal.Correction

variable {S : Finset ℕ} {k N M D m : ℕ} {p : Fin m → ℕ} {b : Choice p} {q L B C : ℤ}


namespace Match
variable (A : Match S k M) (F : High M N m)

def menu (D : ℕ) := ((univ : Finset (Fin k)) ×ˢ Icc (0:ℤ) (M:ℤ)).image fun z =>
  joint F.b F.L F.B ((A.ref z.1 + z.2*A.d)/(D:ℤ))

theorem menu_card (D : ℕ) : (A.menu F D).card ≤ k*(M+1) := by
  apply card_image_le.trans
  have hh : (Icc (0:ℤ) (M:ℤ)).card = M+1 := by rw [Int.card_Icc]; omega
  rw [card_product,hh,card_univ,Fintype.card_fin]

def Three (D : ℕ) := ∀ x ∈ S, ThreeIn M (A.menu F D)
  (seen F.b F.L F.B (D:ℤ) (fun x : ℕ => (x:ℤ)) (fun _ => A.d) x)

theorem origin (hd : 0 < D) (ht : A.Three F D) :
    Few S (fun x => joint F.b F.L F.B (level D x)) (paletteCost M m (k*(M+1))) := by
  have hh := F.tame.origin_palette (D := (D:ℤ)) (X := fun x : ℕ => (x:ℤ))
    (Y := fun _ => A.d) (by exact_mod_cast hd) (A.menu F D) ht
  apply hh.mono
  unfold paletteCost
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left (M+1)
    (A.menu_card F D)) _)

def supportCost (M N k m : ℕ) := View.bound N (2*(M:ℤ)) (paletteCost M m (k*(M+1)))

def peak (N : ℕ) (m : ℕ) (L : ℤ) := m*(2*N*L.toNat)^2

structure Readable (D : ℕ) (A : Match S k M) (F : High M N m) where
  iso : Isolated S A.code N D (radix F.p) (A.changeAt D (radix F.p))
  hit : A.Hits D F.b F.L F.B
  triple : A.Three F D


namespace Readable

variable {A : Match S k M} {F : High M N m}
    (U : Readable D A F) (P : Correction S (k+1) N)

def projected : View S A.code D (A.changeAt D (radix F.p)) F.b F.L (2*(M:ℤ)) :=
  A.view F.tame.prime F.tame.lpos U.iso.dpos U.hit

def vec := P.apply U.projected.v
def dots := U.projected.list P

theorem result (hc : Preserves S (P.apply A.code)) :
    SlotInput P (P.apply A.code) (radix F.p) (A.changeAt D (radix F.p)) (U.vec P) (U.dots P) :=
  U.projected.slot_input P U.iso hc F.tame.inj F.small

theorem card (hn : S.Nonempty) (hc : Preserves S (P.apply A.code)) :
    (U.dots P).card ≤ supportCost M N k m :=
  U.projected.card P hn U.iso hc F.round (A.origin F U.iso.dpos U.triple)

theorem height (z : ℤ) (hz : z ∈ U.dots P) : z.natAbs ≤ peak N m F.L :=
  U.projected.height P F.tame.lpos.le hz

end Readable

end Match
end
end Erdos1183.Trajectory
