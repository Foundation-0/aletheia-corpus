import Erdos1183.TreeReverse

/-! Two applications of the reversed band estimate. The first gives
the interim polynomial-in-the-scale factor, with an identified source
for any projection payment. Concentration removes that factor. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ} {S : Finset ℕ}
    {b g h j k s Q D x y : ℕ}
    {W : Finset (Finset ↥P.carry)} {ok : ℕ → Prop}

structure Reversal (P : Node α) (wt : α → ℕ) (Q b D x : ℕ) : Prop where
  ready : Checked (P.subwt wt) (P.carrywt wt) P.base (2*b) (Q*P.length wt)
    (Fintype.card ↥P.carry * D) x (P.places wt)

theorem Reversal.price (t : Reversal P wt Q b D x)
    (H : Block (P.carrywt wt) W ok (2*b))
    (hd : ∀ e, ok e → e ≤ Q*P.length wt)
    (hv : weight H.incoming univ ≤ Fintype.card ↥P.carry * D)
    (hy : (ideals ↥P.carry).card ≤ y * H.family.card) :
    P.score ≤ y*x*P.length wt := by
  have hi := t.ready.product (P.placed wt) H hd hv
  rw [P.subwt_full] at hi
  rw [Node.score,Node.copy_count,Node.active_count,Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ hy).trans
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ hi)

structure ShortShare (P : Node α) (wt : α → ℕ) (Q h b g j s k : ℕ) : Prop
    extends Batch (P.carrywt wt) Q h b g j s k where
  many : (ideals ↥P.carry).card ≤
    4*(short (P.carrywt wt) Q h b s (P.length wt)).card

namespace ShortShare
variable (u : ShortShare P wt Q h b g j s k)
include u

theorem crude (t : Reversal P wt Q b D x) (hd : h*P.length wt ≤ D) :
    P.score ≤ 2^(bits g j+2)*x*P.length wt ∧
    ∃ z ∈ keep (P.carrywt wt) Q h b s (fun d => d ≤ Q*P.length wt),
      P.copies ≤ 2^(bits g j+2)*(members (P.carrywt wt) Q h b z).card := by
  obtain ⟨z,hz,H,_,hs,_,hv,hc⟩ := u.toBatch.dominant u.many
  refine ⟨t.price H (fun e he => he.symm ▸ hs) (hv.trans (Nat.mul_le_mul_left _ hd)) hc,
    z,hz,?_⟩
  rw [Node.copy_count,← H.count]
  exact hc

def Clustered (P : Node α) (wt : α → ℕ) (Q h b s D : ℕ) :=
  ∀ I ∈ all (P.carrywt wt) Q h b s, ∀ J ∈ all (P.carrywt wt) Q h b s,
    weight (P.carrywt wt) I ≤ weight (P.carrywt wt) J + D

theorem final_bound (t : Reversal P wt Q b D x) (hd : Q*P.length wt ≤ D)
    (hh : Clustered P wt Q h b s D) :
    P.score ≤ 8*x*P.length wt := by
  obtain ⟨_,_,H,hv,hc⟩ := u.toBatch.concentrated u.many hd hh
  exact t.price H (fun _ he => he) hv hc

end ShortShare
end
end Erdos1183.Tree.Incoming

