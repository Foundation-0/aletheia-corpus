import Erdos1183.TreeVotePrice

/-! Root and direct-list fees for the compressed catalogue. -/

namespace Erdos1183.Tree.Compare.Clock.Labels
open Finset Filter Growth Growth.Time Growth.Design Word Terminal.Run Address
open Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} {B H L N C i j m n τ : ℕ} {r u : Address} {F : Profile B}
    {A : Setup F} {P : World} {S : Finset ℕ} {w : Ω → ℕ → Bool}
    {v : Kit H} {x : Test} {t : Name}

theorem fast_one (h : Scale v τ F.R r.n) :
    (∑ t ∈ fast r, price F t) * r.n^(exponent B+4) ≤ 1 := by
  have hc : ∀ t ∈ fast r, price F t = 1/(r.n:ℝ)^rate F := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    rfl
  have hn : 0 < r.n := lt_of_lt_of_le (by decide : 0 < (8:ℕ)) h.eight
  have hh : (fast r).card ≤ r.n := card_image_le.trans h.types_le
  have hr : exponent B+4+1 ≤ rate F := by have := F.exponent_le; unfold rate; omega
  have hp : (fast r).card*r.n^(exponent B+4) ≤ r.n^rate F :=
    (Nat.mul_le_mul_right _ hh).trans (by
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right hn hr)
  rw [sum_congr rfl hc,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hp

theorem no_tests (F : Profile B) (P : World) (C N : ℕ) (hh : ¬L ≤ r.n) :
    tests F P C N L r = ∅ :=
  eq_empty_of_forall_notMem fun _ ht => hh (mem_tests.mp ht).2.2.1.enough

theorem roots (v : Kit H) (P : World) (N C τ : ℕ) (hL : F.floor (exponent B) ≤ L)
    (h : ∀ n ≥ L, Scale v τ F.R n) (x n : ℕ) :
    (∑ y ∈ (tests F P C N L (root x n)).image name, price F y) * n^(exponent B+4) ≤ 2 := by
  let r := root x n
  by_cases hh : L ≤ r.n
  · have hs : (tests F P C N L r).image name ⊆ sparse r ∪ fast r := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact listed hz
    have hu := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => price_nn F _)).trans
      (Words.sum_union_bound (price_nn F) _ _)
    refine le_trans (mul_le_mul_of_nonneg_right hu (by positivity)) ?_
    rw [add_mul]
    have ha := (Profile.above (hL.trans hh)).1
    have hs := (full ha).trans (half_le_self (reserve_nn F r))
    have ht := (mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ n^(exponent B+4))).trans
      (root_bill F x n F.exponent_le)
    have hv := fast_one (r := r) (h _ hh)
    change (∑ y ∈ fast r, price F y) * n^(exponent B+4) ≤ 1 at hv
    exact (add_le_add ht hv).trans_eq (by norm_num)
  change ¬ L ≤ (root x n).n at hh
  simp [no_tests F P C N hh]

theorem funded (hL : F.floor (exponent B) ≤ L)
    (h : ∀ n ≥ L, Scale P.kit P.B F.R n) :
    ((votes A P S C N L w).short name).Funded F (price F) (cheap F L) := by
  refine ⟨price_nn _, fun r _ => short_bill h r,?_⟩
  intro r _ u hu
  change (∑ t ∈ (tests F P C N L u).image name \ cheap F L r, price F t) ≤ reserve F u / 2
  by_cases hn : L ≤ u.n
  · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => price_nn _ _))
      (full (Profile.above (hL.trans hn)).1)
    intro t ht
    obtain ⟨hm,hc⟩ := mem_sdiff.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact (mem_union.mp (listed hx)).resolve_right (fun he => hc (available hn hu he))
  rw [no_tests F P C N hn,image_empty,empty_sdiff,sum_empty]
  exact div_nonneg (reserve_nn _ _) (by norm_num)

end
end Erdos1183.Tree.Compare.Clock.Labels

