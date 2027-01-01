import Erdos1183.TreeVoteProject

/-! Prescribed representatives for one sparse failure. They are
extracted from each deterministic list before the signs are drawn. -/

namespace Erdos1183.Tree.Compare.Clock.Labels
open Finset Filter Growth Growth.Time Growth.Design Word Terminal.Run Address Many
open Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} {B H L N C i j m n d e a k : ℕ} {r : Address} {F : Profile B}
    {P : World} {v : Kit H} {U : Layout} {X Y Z T : Finset ℕ} {b : Bool}

theorem win (ht : idx r.n < P.top) :
    r.WindowLoad P.book P.top e (load P.kit (idx r.n)) := by
  intro a _ z
  by_cases hh : ((interval (r.x+a) r.n).filter
      (fun y : ℕ => P.book.W P.top e y = z)).Nonempty
  · obtain ⟨x,hx⟩ := hh
    have hh : Loads (fun y : ℕ => P.book.plus P.top (back (idx r.n+3)) (idx r.n+3) y)
        (interval (r.x+a) r.n) (load P.kit (idx r.n)) := by
      have hp := Layout.sign_load ht (Profile.fits_interval (x := r.x+a) (bits P.kit r.n))
        (back (idx r.n+3)) (idx r.n+3) 0
      rw [show (fun y : ℕ => P.book.plus P.top (back (idx r.n+3)) (idx r.n+3) y) =
          (fun y : ℕ => P.book.plus P.top (back (idx r.n+3)) (idx r.n+3) (0+(y:ℤ)))
          by funext y;rw [zero_add]]
      exact hp
    refine le_trans (card_le_card ?_) (hh (P.book.plus P.top (back (idx r.n+3)) (idx r.n+3) x))
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,
      Layout.w_plus ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm) _ _⟩
  rw [not_nonempty_iff_eq_empty.mp hh]
  simp

theorem representatives (h : T ∈ r.requests U m e a k) :
    ∃ Z ⊆ r.touched T, Z.card = a*k ∧ Set.InjOn (fun y : ℕ => U.W m e y) ↑Z := by
  obtain ⟨_,hc⟩ := request_size h
  let key := fun y : ℕ => U.W m e y
  obtain ⟨Y,hy,hi,he⟩ := ((r.touched T : Set ℕ).surjOn_image key).exists_subset_injOn_image_eq
  lift Y to Finset ℕ using (r.touched T).finite_toSet.subset hy
  have hy' : Y ⊆ r.touched T := mod_cast hy
  have hh : Y.image key = (r.touched T).image key := coe_injective (by simpa using he)
  change a*k ≤ ((r.touched T).image key).card at hc
  rw [← hh,card_image_of_injOn hi] at hc
  obtain ⟨Z,hz,hZ⟩ := exists_subset_card_eq hc
  exact ⟨Z,hz.trans hy',hZ,hi.mono hz⟩

theorem charge_more (h : 3 ≤ lg n) (hd : uAt n*d ≤ 2*Y.card)
    (hc : Z.card = uAt n*lg n*k) (ha : Disjoint Y Z) :
    uAt n*(d+(lg n+3)*k) ≤ 2*(Y ∪ Z).card := by
  rw [card_union_of_disjoint ha,hc,mul_add,mul_add]
  refine Nat.add_le_add hd ?_
  calc
    _ ≤ uAt n*((2*lg n)*k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 2*(uAt n*lg n*k) := by ring

theorem debit {p q : ℝ} (hq : 0 ≤ q)
    (h : p * 2^(d+(lg r.n+3)*k) ≤ (r.requests U m e a k).card*q) :
    p * 2^d ≤ (1/2^(2*k))*q := by
  have hh : (r.requests U m e a k).card ≤ 2^((lg r.n+1)*k) :=
    (requests_count ..).trans ((Nat.pow_le_pow_left (lg_hi _).le _).trans_eq (pow_mul ..).symm)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^((lg r.n+1)*k))
  rw [mul_assoc,mul_assoc,← pow_add,← pow_add,show d+(2*k+(lg r.n+1)*k) =
    d+(lg r.n+3)*k by ring]
  exact h.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hh :
    ((r.requests U m e a k).card:ℝ) ≤ 2^((lg r.n+1)*k)) hq).trans_eq (mul_comm ..))

end
end Erdos1183.Tree.Compare.Clock.Labels

