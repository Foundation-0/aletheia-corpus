import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P

open Filter Topology

noncomputable section

namespace JInvariantLift

def mkO (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : O := ⟨((g : ℂ → ℂ) : G0), g, hg, rfl⟩

theorem fn_mkO_eventuallyEq (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : fn (mkO g hg) =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (fn_germ (mkO g hg))

theorem ev_mkO_eq_apply_zero (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : ev (mkO g hg) = g 0 := rfl

theorem ev_eq_fn (f : O) : ev f = fn f 0 := by
  show Germ.valueRingHom (f : G0) = fn f 0
  rw [← fn_germ f]
  rfl

theorem exists_rep (f : O) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ fn f =ᶠ[𝓝 0] g ∧ g 0 = ev f := by
  obtain ⟨g, hg, h⟩ := fn_spec f
  exact ⟨g, hg, h, by rw [ev_eq_fn]; exact h.eq_of_nhds.symm⟩

theorem eq_zero_of_fn (f : O) (h : fn f =ᶠ[𝓝 0] 0) : f = 0 := by
  apply Subtype.ext
  rw [← fn_germ f]
  exact Germ.coe_eq.mpr h

theorem not_eventually_zero (f : O) (hf : f ≠ 0) (g : ℂ → ℂ) (hg : fn f =ᶠ[𝓝 0] g) :
    ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
  intro hz
  apply hf
  apply eq_zero_of_fn
  filter_upwards [hg, hz] with s a b
  rw [Pi.zero_apply, a, b]

theorem fn_ram (e : ℕ+) (y : O) : fn (ram e y) =ᶠ[𝓝 0] fun s => fn y (s ^ (e : ℕ)) := by
  apply Germ.coe_eq.mp
  rw [fn_germ]
  show ramG e (y : G0) = _
  rw [← fn_germ y]
  rfl

theorem tendsto_pow_nhds_zero_complex (N : ℕ) (hN : N ≠ 0) : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 ((0 : ℂ) ^ N)) := (continuous_pow N).tendsto 0
  rwa [zero_pow hN] at h

theorem analyticAt_pow_comp (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (k : ℕ) (hk : k ≠ 0) :
    AnalyticAt ℂ (fun s => w (s ^ k)) 0 :=
  hw.comp_of_eq (analyticAt_id.pow k) (by simp [hk])

theorem exists_root (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧ ∀ s, w s ^ k = g s := by
  have key : ∀ s, (g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹)) ^ k = g s := by
    intro s
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hk, Complex.cpow_nat_inv_pow _ hk]
    field_simp
  refine ⟨fun s => g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹), ?_, ?_, key⟩
  · apply analyticAt_const.mul
    apply AnalyticAt.cpow (hg.div analyticAt_const h0) analyticAt_const
    show g 0 / g 0 ∈ Complex.slitPlane
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  · intro hz
    apply h0
    rw [← key 0]
    simp only at hz
    rw [hz, zero_pow hk]

theorem exists_root_comp (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) (k : ℕ)
    (hk : k ≠ 0) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧ ∀ᶠ s in 𝓝 0, y s ^ k = g (s ^ k) := by
  have hT := tendsto_pow_nhds_zero_complex k hk
  by_cases hz : ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0
  · refine ⟨fun _ => 0, analyticAt_const, rfl, ?_⟩
    filter_upwards [hT.eventually hz] with s hs
    rw [hs, zero_pow hk]
  · obtain ⟨j, w, hw, hw0, hgw⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have hj : j ≠ 0 := by
      rintro rfl
      have h1 := hgw.self_of_nhds
      rw [h0, sub_zero, pow_zero, one_smul] at h1
      exact hw0 h1.symm
    obtain ⟨r, hr, -, hrk⟩ := exists_root _ (analyticAt_pow_comp w hw k hk)
      (by simpa [zero_pow hk] using hw0) k hk
    refine ⟨fun s => s ^ j * r s, (analyticAt_id.pow j).mul hr, by simp [hj], ?_⟩
    filter_upwards [hT.eventually hgw] with s hs
    rw [hs, mul_pow, hrk s]
    simp only [sub_zero, smul_eq_mul]
    ring

theorem exists_pow_form (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (hne : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧ deriv H 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, h s = H s ^ n := by
  obtain ⟨n, u, hu, hu0, hhu⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := hhu.self_of_nhds
    rw [h0, sub_zero, pow_zero, one_smul] at h1
    exact hu0 h1.symm
  obtain ⟨v, hv, hv0, hvn⟩ := exists_root u hu hu0 n hn
  refine ⟨n, hn, fun s => s * v s, analyticAt_id.mul hv, by simp, ?_, ?_⟩
  · have hd : HasDerivAt (fun s => s * v s) (1 * v 0 + 0 * deriv v 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).mul hv.differentiableAt.hasDerivAt
    rw [hd.deriv]
    simpa using hv0
  · filter_upwards [hhu] with s hs
    rw [hs, mul_pow, hvn s]
    simp only [sub_zero, smul_eq_mul]

theorem exists_inv (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) (h0 : H 0 = 0) (hd : deriv H 0 ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ ∀ᶠ s in 𝓝 0, H (G s) = s := by
  have hA := hH.analyticAt_localInverse hd
  have hI : hH.hasStrictDerivAt.localInverse H (deriv H 0) 0 hd (H 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hR := hH.hasStrictDerivAt.eventually_right_inverse hd
  rw [h0] at hA hI hR
  exact ⟨_, hA, hI, hR⟩

theorem inv_fun (h g : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (hg : AnalyticAt ℂ g 0) (h0 : h 0 = 0)
    (g0 : g 0 = 0) (hne : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ m : ℕ+, ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ s in 𝓝 0, h (ψ s) = g (s ^ (m : ℕ)) := by
  obtain ⟨n, hn, H, hH, hH0, hHd, hhH⟩ := exists_pow_form h hh h0 hne
  obtain ⟨G, hG, hG0, hHG⟩ := exists_inv H hH hH0 hHd
  obtain ⟨y, hy, hy0, hyn⟩ := exists_root_comp g hg g0 n hn
  have hGy : AnalyticAt ℂ (fun s => G (y s)) 0 := hG.comp_of_eq hy hy0
  have hGy0 : G (y 0) = 0 := by rw [hy0, hG0]
  refine ⟨⟨n, Nat.pos_of_ne_zero hn⟩, fun s => G (y s), hGy, hGy0, ?_⟩
  have hyT : Tendsto y (𝓝 0) (𝓝 0) := by
    have h1 := hy.continuousAt.tendsto
    rwa [hy0] at h1
  have hGT : Tendsto (fun s => G (y s)) (𝓝 0) (𝓝 0) := by
    have h1 := hGy.continuousAt.tendsto
    rwa [hGy0] at h1
  filter_upwards [hGT.eventually hhH, hyT.eventually hHG, hyn] with s h1 h2 h3
  show h (G (y s)) = g (s ^ n)
  rw [h1, h2, h3]

end JInvariantLift

theorem germ_local_inverse : P3a := by
  intro h y hne hev yev
  obtain ⟨h', hh', hfh, hh0⟩ := JInvariantLift.exists_rep h
  obtain ⟨y', hy', hfy, hy0⟩ := JInvariantLift.exists_rep y
  obtain ⟨m, ψ, hψ, hψ0, hcomp⟩ := JInvariantLift.inv_fun h' y' hh' hy' (hh0.trans hev)
    (hy0.trans yev) (JInvariantLift.not_eventually_zero h hne h' hfh)
  refine ⟨m, JInvariantLift.mkO ψ hψ, (JInvariantLift.ev_mkO_eq_apply_zero ψ hψ).trans hψ0, ?_⟩
  have hfψ := JInvariantLift.fn_mkO_eventuallyEq ψ hψ
  have hT : Tendsto (fn (JInvariantLift.mkO ψ hψ)) (𝓝 0) (𝓝 0) := by
    have h1 := Tendsto.congr' hfψ.symm hψ.continuousAt.tendsto
    rwa [hψ0] at h1
  filter_upwards [hT.eventually hfh, hfψ, hcomp, JInvariantLift.fn_ram m y,
    (JInvariantLift.tendsto_pow_nhds_zero_complex (m : ℕ) (PNat.ne_zero m)).eventually hfy] with s a b c d e
  rw [a, b, c, d, e]

end

end ZilberPinkModularCurves.P
