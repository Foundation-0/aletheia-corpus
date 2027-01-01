import Erdos1183.WordLoad
import Erdos1183.SlotFiber

/-! Each coarse digit reading leaves at most L choices at each prime,
with an exact integer count of the remaining offsets. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Pane

variable {A : Pane} {x y : ℤ}


def count (A : Pane) := A.L^A.m
def labels (A : Pane) := ∏ j, (A.p j/A.L+1)

structure Proper (A : Pane) : Prop where
  prime : ∀ j, (A.p j).Prime
  inj : Function.Injective A.p
  pos : 0 < A.L
  small : ∀ j, A.L ≤ A.p j

theorem proper_empty : empty.Proper :=
  ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,by decide,fun j => Fin.elim0 j⟩

theorem proper_of_valid {M : ℕ} (h : A.Valid M) : A.Proper :=
  ⟨h.prime,h.inj,by have := h.lpos; omega,fun j => by exact_mod_cast h.narrow j⟩

theorem Proper.lower (h : A.Proper) : A.P ≤ A.labels*A.count := by
  unfold P labels count
  rw [show A.L^A.m = ∏ _j : Fin A.m, A.L from by simp,← prod_mul_distrib]
  exact prod_le_prod (fun j _ =>
    ((Nat.div_lt_iff_lt_mul h.pos).mp (Nat.lt_succ_self (A.p j/A.L))).le)

theorem Proper.upper (h : A.Proper) : A.labels*A.count ≤ 2^A.m*A.P := by
  unfold P labels count radix
  rw [show A.L^A.m = ∏ _j : Fin A.m, A.L from by simp,
    show 2^A.m = ∏ _j : Fin A.m, (2:ℕ) from by simp,
    ← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod
  intro j _
  rw [add_mul,one_mul,two_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (h.small j)

def residue (A : Pane) (x : ℤ) := (x % (A.P:ℤ)).toNat

theorem cast_residue (A : Pane) (x : ℤ) : (A.residue x : ℤ) = x % (A.P:ℤ) := by
  have hp : (0:ℤ) < A.P := by exact_mod_cast A.ppos
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')

theorem residue_lt (A : Pane) (x : ℤ) : A.residue x < A.P := by
  have hp : (0:ℤ) < A.P := by exact_mod_cast A.ppos
  rw [← Int.ofNat_lt,A.cast_residue]
  exact Int.emod_lt_of_pos _ hp

theorem Proper.coarse_bin (h : A.Proper) (x : ℤ) (j : Fin A.m) :
    (coarse A.b A.L (A.residue x) j:ℤ) = modBin (A.p j) A.L (amp A.b j*x) := by
  have : NeZero (A.p j) := ⟨(h.prime j).ne_zero⟩
  have hr : (A.residue x:ZMod (A.p j)) = (x:ZMod (A.p j)) := by
    have he : ((A.residue x:ℤ):ZMod A.P) = (x:ZMod A.P) := by
      rw [A.cast_residue]
      exact emod_cast _ _
    simpa only [Int.cast_natCast] using mod_lower (p := A.p) he j
  rw [coarse,digit,Int.natCast_ediv,modBin,← ZMod.val_intCast,amp,Int.cast_mul,
    Int.cast_natCast,ZMod.natCast_zmod_val,hr]

theorem Proper.same (h : A.Proper) (he : A.rough x = A.rough y) :
    coarse A.b A.L (A.residue x) = coarse A.b A.L (A.residue y) := by
  funext j
  rw [← Int.natCast_inj]
  rw [h.coarse_bin,h.coarse_bin]
  exact congrFun (congrArg Prod.fst he) j

variable {α : Type*} {s : Finset α} {F : α → ℤ}

theorem Proper.few (h : A.Proper) (he : Fixed s (fun x => A.rough (F x))) :
    Few s (fun x => A.residue (F x)) A.count := by
  let f (x : α) := withinBin h.pos A.b (A.residue (F x))
  have hf : Few s f A.count := by
    refine ⟨univ,?_,fun _ _ => mem_univ _⟩
    simp [count]
  refine hf.of_fibers ?_
  intro x hx y hy hf
  exact offsets_inj h.prime h.inj h.pos A.b (A.residue_lt _) (A.residue_lt _)
    (h.same (he _ hx _ hy)) hf

end Pane
end
end Erdos1183.Word
