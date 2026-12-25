import Conjectures.SylverCoinage16.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# A fixed reply function forces a pairing of the large gaps
-/

namespace SylverCoinage16

open Filter

theorem mem_adj2 {S : AddSubmonoid ℕ} {x y w : ℕ} :
    w ∈ adj (adj S x) y ↔ ∃ s ∈ S, ∃ i j : ℕ, w = s + i * x + j * y := by
  rw [mem_adj]
  constructor
  · rintro ⟨u, hu, j, rfl⟩
    obtain ⟨s, hs, i, rfl⟩ := mem_adj.1 hu
    exact ⟨s, hs, i, j, rfl⟩
  · rintro ⟨s, hs, i, j, rfl⟩
    exact ⟨s + i * x, mem_adj.2 ⟨s, hs, i, rfl⟩, j, rfl⟩

theorem eq_of_mem_adj {M : AddSubmonoid ℕ} {x z : ℕ} (hx : x ∉ M) (hz : z ∉ M)
    (h1 : x ∈ adj M z) (h2 : z ∈ adj M x) : x = z := by
  obtain ⟨a, ha, k, hk⟩ := mem_adj.1 h1
  obtain ⟨b, hb, l, hl⟩ := mem_adj.1 h2
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hx (by rw [hk]; simpa using ha)
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact hz (by rw [hl]; simpa using hb)
  have hk1 : z ≤ k * z := Nat.le_mul_of_pos_left z (by omega)
  have hl1 : x ≤ l * x := Nat.le_mul_of_pos_left x (by omega)
  omega

/-- The pairing of large gaps forced by a two-round fixed reply function. -/
structure Pairing (S : AddSubmonoid ℕ) where
  π : ℕ → ℕ
  Dom : ℕ → Prop
  large : ∀ᶠ x in atTop, x ∉ S → Dom x
  notMem : ∀ x, Dom x → x ∉ S
  dom : ∀ x, Dom x → Dom (π x)
  invol : ∀ x, Dom x → π (π x) = x
  isP : ∀ x, Dom x → IsP (adj (adj S x) (π x))
  indep : ∀ x, Dom x → π x ∉ adj S x
  whole : ∀ x u, Dom x → Dom u → u ∈ adj (adj S x) (π x) → π u ∈ adj (adj S x) (π x)

/-- Completing two pairs also removes further pairs only in their entirety. -/
def Pairing.Whole₂ {S : AddSubmonoid ℕ} (P : Pairing S) : Prop :=
  ∀ x y u, P.Dom x → P.Dom y → P.Dom u →
    u ∈ adj (adj (adj (adj S x) (P.π x)) y) (P.π y) →
    P.π u ∈ adj (adj (adj (adj S x) (P.π x)) y) (P.π y)

theorem exists_pairing {S : AddSubmonoid ℕ} {f : ℕ → ℕ} {N : ℕ}
    (h : FixedReply f N 2 S) (hS : ∃ s ∈ S, 0 < s) :
    ∃ P : Pairing S, ∀ k, FixedReply f N k S → 3 ≤ k → P.Whole₂ := by
  obtain ⟨m, hm, hm0⟩ := hS
  have hP : IsP S := h.isP
  have round : ∀ x, N < x → Safe S x →
      Safe (adj S x) (f x) ∧ IsP (adj (adj S x) (f x)) := fun x hx hs =>
    ⟨(h.2 x hx hs).1, (h.2 x hx hs).2.isP⟩
  -- a fixed reply answers only boundedly many moves
  have reply : ∀ y, ∀ᶠ x in atTop, x ∉ S → f x ≠ y := by
    intro y
    have one : ∀ r, ∀ᶠ x in atTop, x % m = r → x ∉ S → f x ≠ y := by
      intro r
      by_cases hex : ∃ x, N + 2 ≤ x ∧ x % m = r ∧ x ∉ S ∧ f x = y
      · obtain ⟨x, hx, hxr, hxS, hxy⟩ := hex
        filter_upwards [eventually_gt_atTop x] with x' hx' hr hx'S hx'y
        have rx := round x (by omega) ⟨by omega, hxS⟩
        have rx' := round x' (by omega) ⟨by omega, hx'S⟩
        rw [hxy] at rx
        rw [hx'y] at rx'
        have hmod : x ≡ x' [MOD m] := by unfold Nat.ModEq; rw [hr, hxr]
        obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hx'.le).1 hmod
        have hx'mem : x' ∈ adj S x := by
          have hmt : m * t ∈ S := by simpa [mul_comm] using S.nsmul_mem hm t
          have : x' = m * t + x := by omega
          rw [this]; exact (adj S x).add_mem (mem_adj_of_mem hmt) (self_mem_adj S x)
        have hsafe : Safe (adj (adj S x') y) x := by
          refine ⟨by omega, fun c => ?_⟩
          obtain ⟨u, hu, k, hk⟩ := mem_adj.1 (show x ∈ adj (adj S y) x' by rwa [adj_comm])
          have hk0 : k = 0 := by
            by_contra hk0
            have : x' ≤ k * x' := Nat.le_mul_of_pos_left x' (by omega)
            omega
          subst hk0
          have hxy' : x ∈ adj S y := by rw [hk]; simpa using hu
          have hy := rx.1
          have hyS : Safe S y := ⟨hy.1, fun c => hy.2 (mem_adj_of_mem c)⟩
          have e : adj (adj S x) y = adj S y := by rw [adj_comm, adj_eq_self hxy']
          exact not_isP_adj hP hyS (e ▸ rx.2)
        have e : adj (adj (adj S x') y) x = adj (adj S x) y := by
          rw [adj_comm (adj S x') y x, adj_comm S x' x, adj_comm (adj S x) x' y]
          exact adj_eq_self (mem_adj_of_mem hx'mem)
        exact not_isP_adj rx'.2 hsafe (e.symm ▸ rx.2)
      · filter_upwards [eventually_ge_atTop (N + 2)] with x hx hr hxS hxy
        exact hex ⟨x, hx, hr, hxS, hxy⟩
    have : ∀ᶠ x in atTop, ∀ r ∈ Finset.range m, x % m = r → x ∉ S → f x ≠ y :=
      (eventually_all_finset _).2 fun r _ => one r
    filter_upwards [this] with x hx
    exact hx _ (Finset.mem_range.2 (Nat.mod_lt _ hm0)) rfl
  have replyLarge : ∀ C, ∀ᶠ x in atTop, x ∉ S → C < f x := by
    intro C
    have : ∀ᶠ x in atTop, ∀ y ∈ Finset.range (C + 1), x ∉ S → f x ≠ y :=
      (eventually_all_finset _).2 fun y _ => reply y
    filter_upwards [this] with x hx hxS
    by_contra hc
    exact hx (f x) (Finset.mem_range.2 (by omega)) hxS rfl
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (replyLarge (N + 2))
  set M := max N1 (N + 2) with hM
  have inv : ∀ x, x ∉ S → M ≤ x → f (f x) = x := by
    intro x hxS hx
    have hxN : N < x := by omega
    have rx := round x hxN ⟨by omega, hxS⟩
    have hy : N + 2 < f x := hN1 x (by omega) hxS
    have hyS : Safe S (f x) := ⟨rx.1.1, fun c => rx.1.2 (mem_adj_of_mem c)⟩
    have ry := h.2 (f x) (by omega) hyS
    have hxy : x ∉ adj S (f x) := by
      intro c
      have e : adj (adj S x) (f x) = adj S (f x) := by rw [adj_comm, adj_eq_self c]
      exact not_isP_adj hP hyS (e ▸ rx.2)
    have hz := ry.1
    have hx' : x ∈ adj (adj S (f x)) (f (f x)) := by
      by_contra c
      have r2 := (ry.2.2 x hxN ⟨by omega, c⟩).1
      exact r2.2 (mem_adj_of_mem (mem_adj_of_mem (self_mem_adj S (f x))))
    have hz' : f (f x) ∈ adj (adj S (f x)) x := by
      rw [adj_comm]
      by_contra c
      have e : adj (adj (adj S x) (f x)) (f (f x)) = adj (adj S (f x)) (f (f x)) := by
        rw [adj_comm S x (f x), adj_comm (adj S (f x)) x]
        exact adj_eq_self hx'
      exact not_isP_adj rx.2 ⟨hz.1, c⟩ (e.symm ▸ ry.2.isP)
    exact (eq_of_mem_adj hxy hz.2 hx' hz').symm
  have dom_of : ∀ x, x ∉ S → M ≤ x → M ≤ f x → f x ∉ S ∧ f (f x) = x := by
    intro x hxS hx _
    have rx := round x (by omega) ⟨by omega, hxS⟩
    exact ⟨fun c => rx.1.2 (mem_adj_of_mem c), inv x hxS hx⟩
  let P : Pairing S :=
    { π := f
      Dom := fun x => x ∉ S ∧ M ≤ x ∧ M ≤ f x
      large := by
        filter_upwards [eventually_ge_atTop M, replyLarge M] with x hx h1 hxS
        exact ⟨hxS, hx, (h1 hxS).le⟩
      notMem := fun x hx => hx.1
      dom := fun x hx => by
        obtain ⟨h1, h2⟩ := dom_of x hx.1 hx.2.1 hx.2.2
        exact ⟨h1, hx.2.2, by rw [h2]; exact hx.2.1⟩
      invol := fun x hx => inv x hx.1 hx.2.1
      isP := fun x hx => by
        have := hx.2.1
        exact (round x (by omega) ⟨by omega, hx.1⟩).2
      indep := fun x hx => by
        have := hx.2.1
        exact (round x (by omega) ⟨by omega, hx.1⟩).1.2
      whole := fun x u hx hu huM => by
        by_contra c
        have := hx.2.1
        have := hu.2.1
        have := hu.2.2
        have h1 := (h.2 x (by omega) ⟨by omega, hx.1⟩).2
        have h2 := (h1.2 (f u) (by omega) ⟨by omega, c⟩).1
        rw [inv u hu.1 hu.2.1] at h2
        exact h2.2 (mem_adj_of_mem huM) }
  refine ⟨P, fun k hk h3 x y u hx hy hu huM => ?_⟩
  have h3' : ∀ j, FixedReply f N (j + 3) S → FixedReply f N 3 S := by
    intro j
    induction j with
    | zero => exact id
    | succ j ih => exact fun h => ih h.anti
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have F3 := h3' j hk
  change f u ∈ adj (adj (adj (adj S x) (f x)) y) (f y)
  change u ∈ adj (adj (adj (adj S x) (f x)) y) (f y) at huM
  have := hx.2.1
  have := hy.2.1
  have := hu.2.1
  have := hu.2.2
  by_cases hy1 : y ∈ adj (adj S x) (f x)
  · have hfy : f y ∈ adj (adj S x) (f x) := P.whole x y hx hy hy1
    rw [adj_eq_self hy1, adj_eq_self hfy] at huM ⊢
    exact P.whole x u hx hu huM
  · by_contra c
    have h1 := (F3.2 x (by omega) ⟨by omega, hx.1⟩).2
    have h2 := (h1.2 y (by omega) ⟨by omega, hy1⟩).2
    have h4 := (h2.2 (f u) (by omega) ⟨by omega, c⟩).1
    rw [inv u hu.1 hu.2.1] at h4
    exact h4.2 (mem_adj_of_mem huM)

end SylverCoinage16
