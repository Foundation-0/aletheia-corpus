import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Statements
import ZilberPink.ModularCurves.LocalBranches.Germs
import ZilberPink.ModularCurves.LocalBranches.ImplicitFunction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P
namespace SplitRootGerms

open Polynomial Filter Topology

noncomputable section

theorem ev_ne_zero_of_isUnit {u : O} (hu : IsUnit u) : ev u ≠ 0 := (hu.map ev).ne_zero

theorem natCast_ne_zero_O (n : ℕ) (hn : n ≠ 0) : (n : O) ≠ 0 := by
  intro h
  have h2 := congrArg ev h
  rw [map_natCast, map_zero] at h2
  exact hn (by exact_mod_cast h2)

theorem ram_one_apply (f : O) : ram 1 f = f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ ((1 : ℕ+) : ℕ)) : ℂ → ℂ) : G0) = ((g : ℂ → ℂ) : G0)
  congr 1
  funext t
  simp

theorem ram_comp (h0 : P0) (e e' : ℕ+) : (ram e').comp (ram e) = ram (e' * e) :=
  RingHom.ext fun f => h0.1 e' e f

theorem rootMult_iterate (p : ℂ[X]) (t : ℂ) :
    ∀ k, k ≤ p.rootMultiplicity t →
      (derivative^[k] p).rootMultiplicity t = p.rootMultiplicity t - k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hroot : (derivative^[k] p).IsRoot t :=
      (rootMultiplicity_pos'.mp (by omega)).2
    rw [Function.iterate_succ_apply', derivative_rootMultiplicity_of_root hroot, h1]
    omega

theorem exists_ram_isRoot_of_rootMultiplicity (h0 : P0) (h1 : P1) (ν : ℕ) :
    ∀ (F : O[X]) (y0 : ℂ), F.map ev ≠ 0 → (F.map ev).rootMultiplicity y0 = ν → 0 < ν →
      ∃ (e : ℕ+) (y : O), ev y = y0 ∧ (F.map (ram e)).IsRoot y := by
  classical
  have : IsDomain O := h0.2.2.2
  refine Nat.strong_induction_on ν ?_
  intro ν ih F y0 hF hν hpos
  have hd : ((derivative^[ν-1] F).map ev).rootMultiplicity y0 = 1 := by
    rw [← iterate_derivative_map, rootMult_iterate _ _ _ (by omega), hν]
    omega
  obtain ⟨y1, hy1, hr1⟩ := h1 _ y0 hd
  obtain ⟨G, hG⟩ : ∃ G : O[X], G = taylor y1 F := ⟨_, rfl⟩
  have hGev : G.map ev = taylor y0 (F.map ev) := by
    rw [hG, map_taylor, hy1]
  have hG0 : taylor y0 (F.map ev) ≠ 0 := by rwa [Ne, taylor_eq_zero]
  have htr : (taylor y0 (F.map ev)).natTrailingDegree = ν := by
    rw [← hν, rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have hev_lt : ∀ l, l < ν → ev (G.coeff l) = 0 := by
    intro l hl
    have h2 : (G.map ev).coeff l = 0 := by
      rw [hGev]; exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rwa [coeff_map] at h2
  have hev_nu : ev (G.coeff ν) ≠ 0 := by
    have h2 : (G.map ev).coeff ν ≠ 0 := by
      rw [hGev, ← htr]; exact trailingCoeff_nonzero_iff_nonzero.mpr hG0
    rwa [coeff_map] at h2
  have ha1 : G.coeff (ν - 1) = 0 := by
    have h2 : (derivative^[ν-1] F).eval y1 = 0 := hr1
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul,
      ← taylor_coeff, ← hG] at h2
    exact (mul_eq_zero.mp h2).resolve_left (natCast_ne_zero_O _ (Nat.factorial_ne_zero _))
  by_cases h00 : G.coeff 0 = 0
  · refine ⟨1, y1, hy1, ?_⟩
    have hm : F.map (ram 1) = F := by
      conv_rhs => rw [← Polynomial.map_id (p := F)]
      congr 1
      exact RingHom.ext ram_one_apply
    rw [hm, IsRoot.def, ← taylor_coeff_zero, ← hG]
    exact h00
  choose! k u hu hku using h0.2.1
  have h0S : 0 ∈ (Finset.range ν).filter (fun l => G.coeff l ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, h00⟩
  obtain ⟨l0, hl0S, hmin⟩ := ((Finset.range ν).filter (fun l => G.coeff l ≠ 0)).exists_min_image
    (fun l => (k (G.coeff l) : ℚ) / ((ν - l : ℕ) : ℚ)) ⟨0, h0S⟩
  have hl0 : l0 < ν := Finset.mem_range.mp (Finset.mem_filter.mp hl0S).1
  have hal0 : G.coeff l0 ≠ 0 := (Finset.mem_filter.mp hl0S).2
  obtain ⟨p, u0, hu0, hal0e, hpmin⟩ : ∃ (p : ℕ) (u0 : O), IsUnit u0 ∧ G.coeff l0 = tG ^ p * u0 ∧
      ∀ l, l < ν → G.coeff l ≠ 0 → p * (ν - l) ≤ k (G.coeff l) * (ν - l0) := by
    refine ⟨k (G.coeff l0), u (G.coeff l0), hu _ hal0, hku _ hal0, ?_⟩
    intro l hl hal
    have h := hmin l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, hal⟩)
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < ν - l0))
      (by exact_mod_cast (by omega : 0 < ν - l))] at h
    exact_mod_cast h
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · exfalso
      have h3 := hev_lt l0 hl0
      rw [hal0e, h, pow_zero, one_mul] at h3
      exact ev_ne_zero_of_isUnit hu0 h3
    · exact h
  obtain ⟨e, he⟩ : ∃ e : ℕ+, (e : ℕ) = ν - l0 := ⟨⟨ν - l0, by omega⟩, rfl⟩
  have hcex : ∀ l, ∃ c : O, tG ^ (p * ν) * c = ram e (G.coeff l) * tG ^ (p * l) := by
    intro l
    by_cases hal : G.coeff l = 0
    · exact ⟨0, by rw [hal, map_zero, mul_zero, zero_mul]⟩
    by_cases hlν : ν ≤ l
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlν
      exact ⟨ram e (G.coeff (ν + d)) * tG ^ (p * d), by rw [mul_add, pow_add]; ring⟩
    · have hl : l < ν := by omega
      have hm := hpmin l hl hal
      have hle : p * ν ≤ (e : ℕ) * k (G.coeff l) + p * l := by
        have h5 : p * (ν - l) + p * l = p * ν := by rw [← mul_add, Nat.sub_add_cancel hl.le]
        rw [he]
        calc p * ν = p * (ν - l) + p * l := h5.symm
          _ ≤ k (G.coeff l) * (ν - l0) + p * l := Nat.add_le_add_right hm _
          _ = (ν - l0) * k (G.coeff l) + p * l := by rw [mul_comm]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      refine ⟨tG ^ d * ram e (u (G.coeff l)), ?_⟩
      have hgl := hku _ hal
      conv_rhs => rw [hgl]
      rw [map_mul, map_pow, ramify_coordinateGerm, ← pow_mul]
      calc tG ^ (p * ν) * (tG ^ d * ram e (u (G.coeff l)))
          = tG ^ (p * ν + d) * ram e (u (G.coeff l)) := by ring
        _ = tG ^ ((e : ℕ) * k (G.coeff l) + p * l) * ram e (u (G.coeff l)) := by rw [← hd]
        _ = tG ^ ((e : ℕ) * k (G.coeff l)) * ram e (u (G.coeff l)) * tG ^ (p * l) := by ring
  choose c hc using hcex
  have htne : ∀ n : ℕ, tG ^ n ≠ 0 := fun n => pow_ne_zero n localParameter_ne_zero
  have hc_nu : c ν = ram e (G.coeff ν) := by
    have h2 := hc ν
    rw [mul_comm (ram e _)] at h2
    exact mul_left_cancel₀ (htne _) h2
  have hc_pred : c (ν - 1) = 0 := by
    have h2 := hc (ν - 1)
    rw [ha1, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  have hc_l0 : c l0 = ram e u0 := by
    have h2 := hc l0
    rw [hal0e, map_mul, map_pow, ramify_coordinateGerm, ← pow_mul] at h2
    have h3 : (e : ℕ) * p + p * l0 = p * ν := by
      rw [he, mul_comm, ← mul_add, Nat.sub_add_cancel hl0.le]
    have h4 : tG ^ (p * ν) * c l0 = tG ^ (p * ν) * ram e u0 := by
      rw [h2, ← h3]; ring
    exact mul_left_cancel₀ (htne _) h4
  have hc_gt : ∀ l, ν < l → ev (c l) = 0 := by
    intro l hl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
    have h2 := hc (ν + d + 1)
    have h4 : tG ^ (p * ν) * c (ν + d + 1) =
        tG ^ (p * ν) * (ram e (G.coeff (ν + d + 1)) * tG ^ (p * (d + 1))) := by
      rw [h2, show p * (ν + d + 1) = p * ν + p * (d + 1) by ring, pow_add]; ring
    rw [mul_left_cancel₀ (htne _) h4, map_mul, map_pow, ev_coordinateGerm,
      zero_pow (Nat.mul_pos hp (Nat.succ_pos d)).ne', mul_zero]
  have hc_big : ∀ l, G.natDegree < l → c l = 0 := by
    intro l hl
    have h2 := hc l
    rw [coeff_eq_zero_of_natDegree_lt hl, map_zero, zero_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (htne _)
  obtain ⟨N, hN⟩ : ∃ N, N = G.natDegree + 1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : O[X], H = ∑ l ∈ Finset.range N, C (c l) * X ^ l := ⟨_, rfl⟩
  have hHc : ∀ l, H.coeff l = c l := by
    intro l
    rw [hH, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (hc_big l (by omega)).symm
  have hHm : ∀ l, (H.map ev).coeff l = ev (c l) := fun l => by rw [coeff_map, hHc]
  have hHm_nu : (H.map ev).coeff ν ≠ 0 := by rw [hHm, hc_nu, ev_ram]; exact hev_nu
  have hHm0 : H.map ev ≠ 0 := fun h => hHm_nu (by rw [h, coeff_zero])
  have hdeg : (H.map ev).natDegree = ν := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [hHm]
      exact hc_gt l hl
    · exact le_natDegree_of_ne_zero hHm_nu
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (H.map ev) (by
    rw [degree_eq_natDegree hHm0, hdeg]; exact_mod_cast hpos.ne')
  have hmpos : 0 < (H.map ev).rootMultiplicity z := (rootMultiplicity_pos hHm0).mpr hz
  have hmlt : (H.map ev).rootMultiplicity z < ν := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨q, hq⟩ := (le_rootMultiplicity_iff hHm0).mp hcon
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hHm0 hq
    have hqd : q.natDegree = 0 := by
      have h2 := congrArg natDegree hq
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero z)) hq0, natDegree_pow,
        natDegree_X_sub_C, hdeg] at h2
      omega
    have hq00 : q.coeff 0 ≠ 0 := fun h => hq0 (by rw [eq_C_of_natDegree_eq_zero hqd, h, C_0])
    rw [eq_C_of_natDegree_eq_zero hqd, sub_eq_add_neg, ← C_neg] at hq
    have hc1 := congrArg (fun P => P.coeff (ν - 1)) hq
    have hc2 := congrArg (fun P => P.coeff l0) hq
    simp only [coeff_mul_C, coeff_X_add_C_pow] at hc1 hc2
    rw [hHm, hc_pred, map_zero, show ν - (ν - 1) = 1 by omega, pow_one,
      Nat.choose_symm (by omega : 1 ≤ ν), Nat.choose_one_right] at hc1
    have hz0 : z = 0 := by
      rcases mul_eq_zero.mp hc1.symm with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact neg_eq_zero.mp h
        · exact absurd (by exact_mod_cast h) hpos.ne'
      · exact absurd h hq00
    rw [hHm, hc_l0, ev_ram, hz0, neg_zero, zero_pow (by omega : ν - l0 ≠ 0), zero_mul,
      zero_mul] at hc2
    exact ev_ne_zero_of_isUnit hu0 hc2
  obtain ⟨e', y2, hy2, hr2⟩ := ih _ hmlt H z hHm0 rfl hmpos
  refine ⟨e' * e, ram e' (ram e y1) + tG ^ (p * e') * y2, ?_, ?_⟩
  · rw [map_add, map_mul, map_pow, ev_coordinateGerm, zero_pow (Nat.mul_pos hp e'.pos).ne', zero_mul,
      add_zero, ev_ram, ev_ram, hy1]
  have hNG : (G.map ((ram e').comp (ram e))).natDegree < N := by
    have h2 := natDegree_map_le (f := (ram e').comp (ram e)) (p := G)
    omega
  have hNH : (H.map (ram e')).natDegree < N := by
    have h2 := natDegree_map_le (f := ram e') (p := H)
    have h3 : H.natDegree ≤ G.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro l hl
      rw [hHc]
      exact hc_big l hl
    omega
  have key : (G.map ((ram e').comp (ram e))).eval (tG ^ (p * e') * y2) = 0 := by
    have hr2' := hr2
    rw [IsRoot.def, eval_eq_sum_range' hNH] at hr2'
    rw [eval_eq_sum_range' hNG]
    calc ∑ i ∈ Finset.range N, (G.map ((ram e').comp (ram e))).coeff i * (tG ^ (p * e') * y2) ^ i
        = ∑ i ∈ Finset.range N, ram e' (tG ^ (p * ν)) * ((H.map (ram e')).coeff i * y2 ^ i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [coeff_map, coeff_map, hHc, RingHom.comp_apply]
          have hci := congrArg (ram e') (hc i)
          simp only [map_mul, map_pow] at hci ⊢
          rw [ramify_coordinateGerm] at hci ⊢
          linear_combination (-(y2 ^ i)) * hci
      _ = ram e' (tG ^ (p * ν)) * ∑ i ∈ Finset.range N, (H.map (ram e')).coeff i * y2 ^ i := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hr2', mul_zero]
  rw [← ram_comp h0, IsRoot.def, add_comm]
  rw [hG, map_taylor, taylor_eval, RingHom.comp_apply] at key
  exact key

theorem root_lifts_after_ramification_of (h0 : P0) (h1 : P1) : P2a := by
  intro F y0 hF hr
  exact exists_ram_isRoot_of_rootMultiplicity h0 h1 _ F y0 hF rfl ((Polynomial.rootMultiplicity_pos hF).mpr hr)

end

end SplitRootGerms

theorem root_lifts_after_ramification : P2a := SplitRootGerms.root_lifts_after_ramification_of P0_holds P1_holds

end ZilberPinkModularCurves.P
