import Erdos1183.WorldTrial
import Erdos1183.TerminalLists
import Erdos1183.TerminalLocalQuery
import Erdos1183.TerminalTogether

/-! A list of supported ordered pairs suffices for the extra
secondaries of a stopping query. The list is independent of the
ambient horizon. -/

namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal Terminal.Run Terminal.Giant Tree.Compare
open scoped Classical BigOperators
noncomputable section

variable {H B τ C D L N n j r q i M : ℕ} {F : Profile B} {A : Setup F} {P : World}
    {S U Y : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
    {v p u : RunRow} {R : Recipe} {γ : Type*} {W : ℤ → γ}

namespace Cross

def price (R : Recipe) (W : ℤ → γ) (M : ℕ) (v p u : RunRow) (Y : Finset ℕ) :=
  PairCount W Y M [v,p,u] p u (R.b/128) (v.gaps+R.b/64) (R.targets M v.gaps) ∧
    JointWins Y W v p u M (R.targets M v.gaps) (R.F^24) (R.b/128) (v.gaps+R.b/64)

def paid (R : Recipe) (W : ℤ → γ) (M : ℕ) (v u : RunRow) (Y : Finset ℕ) :=
  price R W M v v u Y ∧ price R W M v u v Y

structure Test (R : Recipe) (i M : ℕ) (v u : RunRow) : Prop where
  band : i ∈ R.bands
  main : (R.plan i).Main v
  low : R.floor i ≤ M
  high : M < R.limit i
  pos : 0 < u.step
  step : u.step < (R.plan i).ratio*(R.plan i).d
  side : u.gaps = 2*R.b


def menu (U : Finset ℕ) (n : ℕ) :=
  (range (n^2+1) ×ˢ range (n^2+1)) ×ˢ (listRows U n ×ˢ listRows U n)

theorem menu_bound (F : Profile B) (hn : 2 ≤ n) (hc : U.card ≤ n^(F.c+3)) :
    (menu U n).card*n^8 ≤ allowance F n := by
  let t := (F.c+3)+(F.c+3)+(3+3)
  have hm : (listRows U n).card ≤ n^t := listRows.polynomial hn hc
  have ht : (menu U n).card ≤ n^(3+3+(t+t)) := by
    simp only [menu,card_product,card_range,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (square_add hn) (square_add hn)) (Nat.mul_le_mul hm hm)
  refine (Nat.mul_le_mul_right _ ht).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by unfold t;omega)

theorem paid_empty (h : ¬ ∃ j ≤ M, v.sites j ⊆ Y ∧ u.sites j ⊆ Y) :
    paid R W M v u Y := by
  have hs : success Y M [v,v,u] = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro j hj
    have hj' := mem_success.mp hj
    exact h ⟨j,hj'.1,hj'.2 _ (by simp),hj'.2 _ (by simp)⟩
  have ht : success Y M [v,u,v] = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro j hj
    have hj' := mem_success.mp hj
    exact h ⟨j,hj'.1,hj'.2 _ (by simp),hj'.2 _ (by simp)⟩
  constructor
  · exact ⟨⟨by simp [hs],by simp [hs]⟩,Or.inl (by simp [hs])⟩
  exact ⟨⟨by simp [ht],by simp [ht]⟩,Or.inl (by simp [ht])⟩


theorem collect (hn : 32 ≤ n) (hc : U.card ≤ n^(F.c+3))
    (hx : ∀ ω ∈ E, X ω ⊆ U)
    (a : LocalQuery A n R) (hl : 0 < lead A n) (hb : Run.volume n ≤ n)
    (h : ∀ i M v u, Test R i M v u →
      Costs μ E q (n^8) (fun ω => paid R W M v u (X ω))) :
    Costs μ E q (allowance F n) (fun ω => ∀ i, ∀ hi : i ∈ R.bands,
      FullCross (R.plan i) (a.valid.scope hi) (X ω) W) := by
  let P := fun p : (ℕ × ℕ) × RunRow × RunRow => fun ω =>
    Test R p.1.1 p.1.2 p.2.1 p.2.2 → paid R W p.1.2 p.2.1 p.2.2 (X ω)
  have hh := Costs.all (menu U n) P (fun p _ => Costs.conditional (h _ _ _ _))
  apply (hh.raise (menu_bound F (by omega) hc)).imply
  intro ω hω hω' i hi v hv M hm hm' u hu hu' he
  have hd : Test R i M v u := ⟨hi,hv,hm,hm',hu,hu',he⟩
  have hp : paid R W M v u (X ω) := by
    by_cases hs : ∃ j ≤ M, v.sites j ⊆ X ω ∧ u.sites j ⊆ X ω
    · obtain ⟨j,hj,hv',hu''⟩ := hs
      have hi' := Nat.lt_two_pow_self (n := i)
      have hi'' := a.band_bound hi
      have hM := a.max_start hi hd.high
      have h₁ := a.room hv
      have h₂ := a.vmax hv
      have h₃ : u.gaps = 2*R.b := he
      have h₄ : u.gaps ≤ v.gaps := h₃.le.trans hv.2.1
      have hr := a.rate
      have h₅ : n ≤ n^2 := Nat.le_self_pow (by decide) _
      exact hω' ((i,M),v,u) (mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show i < n^2+1 by omega),
        mem_range.mpr (show M < n^2+1 by omega)⟩,mem_product.mpr
        ⟨listRows.mem (v := v) (hx ω hω) (hj.trans hM) hv' (by omega) (by omega),
         listRows.mem (v := u) (hx ω hω) (hj.trans hM) hu'' (by omega) (by omega)⟩⟩) hd
    exact paid_empty hs
  exact ⟨fun _ => hp.1,fun _ => hp.2⟩

end Cross
end
end Erdos1183.World

