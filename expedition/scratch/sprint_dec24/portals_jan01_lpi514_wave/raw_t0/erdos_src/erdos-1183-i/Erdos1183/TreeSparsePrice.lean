import Erdos1183.TreeSparse

/-! Full per-address price for Sparse. Only fixed representatives
with distinct W labels are submitted to the word estimate, and the
number of representatives in every call is the same. -/

namespace Erdos1183.Tree.Address
open Finset Word Growth Growth.Design Erdos1183.Tree.Dyadic Many
open scoped Classical BigOperators
noncomputable section

variable {r : Address} {U : Layout} {m e A D k i t B : ℕ} {F : Profile B}
  {S I P : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {X : Ω → Finset ℕ}

theorem room (hl : F.Large r.n) (hh : r.shifts.card^F.c ≤ r.n)
    (hd : D ≤ 2^units (lg r.n) F.R) :
    (arity F r.n*r.shifts.card*(r.shifts.card*D))^12 < r.n := by
  let u := units (lg r.n) 144
  have h₀ := F.chain
  have ha : arity F r.n ≤ 2^u :=
    two_mono ((Nat.div_le_self _ _).trans (units_mono (by decide) (by omega) _))
  have hb : r.shifts.card ≤ 2^u :=
    (small_card hh).trans (two_mono (units_mono (by decide) (by omega) _))
  have hc : D ≤ 2^u := hd.trans (two_mono (units_mono (by decide) (by omega) _))
  have ht : 144*u ≤ 2*lg r.n := by simpa only [Nat.add_zero,u,lg] using units_high hl.enough.1 0
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hb hc)) _).trans_lt ?_
  rw [← pow_add,← pow_add,← pow_mul]
  have hm : 0 < lg r.n := hl.log_pos
  exact (Nat.pow_lt_pow_right (by decide) (by omega : (u+u+(u+u))*12 < lg r.n)).trans_le (lg_lo hl.1)

theorem window (hf : F.LayoutFits U m i t r.n) :
    r.WindowLoad U m e (2 * ∏ j ∈ range i, U.P j) := by
  intro a _
  have hh := (hf.geometry e 0 (r.x+a)).loads
  rw [show U.shifted m e 0 = fun j : ℕ => U.W m e j from by funext j;simp [Layout.shifted]] at hh
  exact hh

def Supports (μ : Law Ω) (r : Address) (U : Layout) (m e A k : ℕ)
    (X : Ω → Finset ℕ) : Prop :=
  ∀ Y ⊆ r.region, Y.card = A*k → Set.InjOn (fun y : ℕ => U.W m e y) ↑Y →
    μ.P {ω | Y ⊆ X ω} * 2^((lg r.n+3)*k) ≤ 1

theorem Supports.request (h : Supports μ r U m e A k X) (hp : P ∈ r.requests U m e A k) :
    μ.P {ω | r.touched P ⊆ X ω} * 2^((lg r.n+3)*k) ≤ 1 := by
  obtain ⟨hs,hc⟩ := request_size hp
  let key := fun y : ℕ => U.W m e y
  obtain ⟨Y,hy,hi,he⟩ := ((r.touched P : Set ℕ).surjOn_image key).exists_subset_injOn_image_eq
  lift Y to Finset ℕ using (r.touched P).finite_toSet.subset hy
  have hy' : Y ⊆ r.touched P := mod_cast hy
  have hh : Y.image key = (r.touched P).image key := coe_injective (by simpa using he)
  change A*k ≤ ((r.touched P).image key).card at hc
  rw [← hh,card_image_of_injOn hi] at hc
  obtain ⟨Z,hz,hZ⟩ := exists_subset_card_eq hc
  refine le_trans ?_ (h Z (hz.trans (hy'.trans hs)) hZ (hi.mono hz))
  exact mul_le_mul_of_nonneg_right (μ.P_mono fun _ hx => hz.trans (hy'.trans hx)) (by positivity)

theorem Supports.sparse (h : Supports μ r U m e A k X)
    (hl : r.WindowLoad U m e D) (hk : (k*r.shifts.card*(r.shifts.card*D))^12 < r.n) :
    μ.P {ω | ¬r.Sparse U m e (X ω) A} * 2^(2*k) ≤ 1 := by
  let E := {ω | ¬r.Sparse U m e (X ω) A}
  have hu : μ.P E * 2^((lg r.n+3)*k) ≤ ((r.requests U m e A k).card:ℝ)*1 :=
    union_bits (r.requests U m e A k) (fun P => {ω | r.touched P ⊆ X ω})
      (fun _ he => request_exists hl hk he) (fun _ hp => h.request hp)
  have hh : (r.requests U m e A k).card ≤ 2^((lg r.n+1)*k) :=
    (requests_count ..).trans ((Nat.pow_le_pow_left (lg_hi _).le _).trans_eq (pow_mul ..).symm)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^((lg r.n+1)*k))
  rw [mul_assoc,← pow_add,show 2*k+(lg r.n+1)*k = (lg r.n+3)*k by ring,one_mul]
  rw [mul_one] at hu
  exact hu.trans (by exact_mod_cast hh)

theorem Supports.funded (h : Supports μ r U m e A (arity F r.n) X)
    (hl : F.Large r.n) (hh : r.shifts.card^F.c ≤ r.n) (hf : F.LayoutFits U m i t r.n) :
    μ.P {ω | ¬r.Sparse U m e (X ω) A} * 2^(2*arity F r.n) ≤ 1 :=
  h.sparse (window hf) (room hl hh hf.loads)

end
end Erdos1183.Tree.Address

