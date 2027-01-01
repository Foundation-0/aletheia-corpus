import Erdos1183.TreeVoteSeed

/-! Simultaneous sparse tests. Keep every representative acquired
so far in the next support. The final step is a single W-only quote. -/

namespace Erdos1183.Tree.Compare.Clock.Labels
open Finset Filter Growth Growth.Time Growth.Design Word Terminal.Run Address Many
open Recipe.Tuning Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω γ ι : Type} [Fintype Ω] {μ : Law Ω} {w : Ω → ℕ → Bool}
    {B H L N C i j m n d e a k : ℕ} {r : Address} {F : Profile B}
    {P : World} {v : Kit H} {U : Layout} {Y Z T : Finset ℕ} {b : Bool}

theorem apart_union {f : ℕ → γ} (ha : Terminal.Run.Apart f Y Z)
    (hy : Set.InjOn f ↑Y) (hz : Set.InjOn f ↑Z) :
    Disjoint Y Z ∧ Set.InjOn f ↑(Y ∪ Z) := by
  refine ⟨disjoint_left.mpr (fun x hx hx' => ha x hx x hx' rfl),?_⟩
  intro x hx y hy' he
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy' with hu|hu
  · exact hy hx hu he
  · exact (ha _ hx _ hu he).elim
  · exact (ha _ hu _ hx he.symm).elim
  exact hz hx hu he

def key (P : World) (i x : ℕ) := P.book.W P.top (seedExact P.B i) x

theorem fixed_seed (h : Seeded P.kit P.top P.B N L μ w)
    (hn : L ≤ n) (hN : n ≤ N+1) (hi : idx n = i)
    (hy : Y ⊆ range (N+1)) (hk : Set.InjOn (key P i) ↑Y)
    (hd : parameter i*d ≤ 2*Y.card) {E : Set Ω}
    (hc : ∀ ω ∈ E, ∀ y ∈ Y, w ω y = b) : μ.P E * 2^d ≤ 1 := by
  subst i
  exact (mul_le_mul_of_nonneg_right (μ.P_mono (A := E) (B := {ω | ∀ y ∈ Y, w ω y = b}) hc) (by positivity)).trans (h _ hn hN b Y hy hk d hd)

theorem seed_list (R : ι → Address) (j₀ : ι)
    (h : Seeded P.kit P.top P.B N L μ w) (hL : F.floor (exponent B) ≤ L)
    (ht : idx (N+1) < P.top) (hl : ∀ j, Legal F N L (R j))
    (hi : ∀ j, idx (R j).n = i) (hs : ∀ n ≥ L, Scale P.kit P.B F.R n)
    (hk : ∀ j k, j ≠ k → Terminal.Run.Apart (key P i) (R j).region (R k).region)
    (J : Finset ι) (hy : Y ⊆ range (N+1)) (hz : Set.InjOn (key P i) ↑Y)
    (hd : parameter i*d ≤ 2*Y.card)
    (ha : ∀ j ∈ J, Terminal.Run.Apart (key P i) Y (R j).region) {E : Set Ω}
    (hc : ∀ ω ∈ E, ∀ y ∈ Y, w ω y = b)
    (hf : ∀ ω ∈ E, ∀ j ∈ J, ¬Setup.Thin P.kit P.top P.B (R j) (w ω) b) :
    μ.P E * 2^d ≤ ∏ j ∈ J, (1/(2:ℝ)^(2*arity F (R j).n)) := by
  induction J using Finset.induction_on generalizing Y E d with
  | empty =>
    rw [prod_empty]
    exact fixed_seed h (hl j₀).enough (hl j₀).size (hi j₀) hy hz hd hc
  | @insert j J hj ih =>
    rw [prod_insert hj]
    let r := R j
    let k := arity F r.n
    let a := uAt r.n*lg r.n
    let e := seedExact P.B i
    let D := r.requests P.book P.top e a k
    have hh := hl j
    have hw := hs _ hh.enough
    have hℓ : idx r.n < P.top := (lg_mono (lg_mono hh.size)).trans_lt ht
    have hu : idx r.n = i := hi j
    have heq : uAt r.n = parameter i := congrArg parameter hu
    apply debit (U := P.book) (m := P.top) (e := e) (a := a) (r := r) (by positivity)
    apply union_bits D (fun T => {ω | ω ∈ E ∧ r.touched T ⊆ r.sites (w ω) b})

    · intro ω hω
      have hh' := hf _ hω j (mem_insert_self ..)
      change ¬ r.Sparse P.book P.top (seedExact P.B (idx r.n)) (r.sites (w ω) b) a at hh'
      rw [hu] at hh'
      have hm := Address.room (Profile.above (hL.trans hh.enough)).1 hh.few hw.room
      obtain ⟨T,hT,hhT⟩ := request_exists (win hℓ) hm hh'
      exact ⟨T,hT,hω,hhT⟩
    intro T hT
    have hv : T ∈ r.requests P.book P.top e a k := hT
    obtain ⟨Z,hZ,hcZ,hiZ⟩ := representatives hv
    have htZ : Z ⊆ r.region := hZ.trans (request_size hv).1
    have haZ : Terminal.Run.Apart (key P i) Y Z :=
      fun _ hy _ hz => ha _ (mem_insert_self j J) _ hy _ (htZ hz)
    obtain ⟨hdZ,huZ⟩ := apart_union haZ hz hiZ
    have hcost : parameter i*(d+(lg r.n+3)*k) ≤ 2*(Y ∪ Z).card := by
      rw [← heq] at hd ⊢
      exact charge_more hw.large hd hcZ hdZ
    refine ih (union_subset hy (htZ.trans hh.support)) huZ hcost ?_ ?_ ?_
    · intro l hJ x hx y hy
      rcases mem_union.mp hx with hx|hx
      · exact ha _ (mem_insert_of_mem hJ) _ hx _ hy
      exact hk j l (fun he => hj (he ▸ hJ)) x (htZ hx) y hy
    · intro ω hω y hy
      rcases mem_union.mp hy with hy|hy
      · exact hc _ hω.1 _ hy
      exact (mem_filter.mp (hω.2 (hZ hy))).2
    exact fun ω hω l hJ => hf _ hω.1 _ (mem_insert_of_mem hJ)

end
end Erdos1183.Tree.Compare.Clock.Labels

