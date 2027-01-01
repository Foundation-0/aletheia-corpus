import Erdos1183.TerminalFund

/-! Shared support and gain conditions before choosing between
physical pruning and pruning on the successful envelope. -/

namespace Erdos1183.Terminal.Run
open Finset Growth Growth.Design Word
open scoped Classical
noncomputable section

variable {Ω β γ : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω}
variable {X : Ω → Finset ℕ} {G : ℤ → β} {W : ℤ → γ}
variable {v : RunRow} {A : Finset ℕ}
variable {M q g w s i t J L T B U d n : ℕ}

structure Offer (G : ℤ → β) (v : RunRow) (M J L q w T U d : ℕ) : Prop where
  positive : 0 < q
  fund : 256 ≤ 2^w
  pool : Bits (offsets v).card U
  room : q*(v.gaps+1+d) ≤ L
  extra : gainFits J d (T+32*w+32)
  contacts : ∀ D : Finset ℤ, Bits D.card U → ∀ j, Bits (Run.contacts G D M j).card T

namespace Offer
variable (h : Offer G v M J L q w T U d)
include h

theorem make (hs : Samples μ E X A G W J L) (ha : ∀ ω ∈ E, X ω ⊆ A)
    (hf : 0 < B)
    (hp : ∀ D : Finset ℤ, Bits D.card U →
      ∃ r, Pruned μ E X G D v M q (M+1) r ∧
        2*(q*r)*strongCost v (2^w) ≤ B) :
    Tariff μ E X A G W v M J L q (2^w) T B U d := by
  refine ⟨hs,ha,h.positive,h.fund,hf,h.pool,h.room,⟨_,h.extra,?_⟩,hp⟩
  rw [show (16:ℕ) = 2^4 by decide,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem remote (hs : Samples μ E X A G W J L) (ha : ∀ ω ∈ E, X ω ⊆ A)
    (hn : 0 < n) (hq : q ≤ 2^w) (hh : 2*(T+v.gaps+21*w+2) ≤ lg n) :
    Tariff μ E X A G W v M J L q (2^w) T n.sqrt U d := by
  apply h.make hs ha (Nat.sqrt_pos.mpr hn)
  intro D hd
  refine ⟨2^T,direct_pruned (fun x => (h.contacts D hd x).le),?_⟩
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hq))).trans ?_
  apply Nat.le_sqrt.mpr
  have he : 2*(2^w*2^T)*strongCost v (2^w) = 2^(T+v.gaps+21*w+2) := by
    unfold strongCost
    rw [← pow_mul,← pow_add,← pow_succ',← pow_add,← pow_add]
    congr 1
    omega
  rw [he,← sq,← pow_mul,mul_comm _ 2]
  exact (Nat.pow_le_pow_right (by decide) hh).trans (lg_lo hn)

theorem localRate (hs : Samples μ E X A G W J L) (ha : ∀ ω ∈ E, X ω ⊆ A)
    (hf : 0 < B) (hb : M+1 ≤ 2*B) (ht : Floors v q B i w)
    (hg : ∀ ω ∈ E, ∀ j ∈ success (X ω) M [v],
      v.gaps+1-Kit.defect i ≤ keyCount G (v.sites j))
    (hl : T+2 ≤ v.gaps+1-Kit.defect i)
    (hc : ∀ ω ∈ E, Anchor.noCrowd G v M (Anchor.quota i v) (X ω))
    (he : (Anchor.repeated G v M).card*2^(400*stretch i) ≤
      (v.gaps+1)^2*((16+56*v.gaps)*v.step)) :
    LocalTariff μ E X A G W v M J L q (2^w) T B U d := by
  have H : Tariff μ E X A G W v M J L q (2^w) T B U d := by
    apply h.make hs ha hf
    intro D hd
    have hk := hs.packet h.positive
      ((Nat.mul_le_mul_left q (show v.gaps+1-Kit.defect i ≤ v.gaps+1+d by omega)).trans h.room)
      hl (h.contacts D hd) ha hg
    refine ⟨q*Anchor.degree v (Anchor.quota i v),?_,ht.cut⟩
    have ht' := sampled_pruned (c := 0) (no_cost hc) hk
    rw [zero_add] at ht'
    exact ht'
  refine ⟨H,hb,H.single (g := v.gaps+1-Kit.defect i) (V := Anchor.repeated G v M)
    (Nat.sub_le ..) le_rfl ?_ ?_ (by unfold strongCost;positivity) le_rfl (ht.list he)⟩
  · exact fun ω hω j hj => hg ω hω j (mem_inter.mp hj).1
  exact fun _ _ => ⟨inter_subset_left,inter_subset_right⟩

end Offer
end
end Erdos1183.Terminal.Run
