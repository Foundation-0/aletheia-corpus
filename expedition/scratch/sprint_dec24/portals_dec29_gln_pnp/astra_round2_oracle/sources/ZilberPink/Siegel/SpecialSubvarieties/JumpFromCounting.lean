import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace WeaklySpecialDomains

private theorem act_mul_apply (hL2 : L2) (γ δ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act (γ * δ).1 τ = act γ.1 (act δ.1 τ) ∧ act δ.1 τ ∈ siegel g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : toQ (γ * δ).1 = toQ γ.1 * toQ δ.1 := by
    ext i j
    simp [toQ, Matrix.mul_apply]
  obtain ⟨hδs, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact hδs⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

private theorem act_one_apply (hL2 : L2) (τ : Pt g) : act (1 : Sp g).1 τ = τ := by
  have hone : toQ (1 : Sp g).1 = 1 := by
    ext i j
    simp [toQ, Matrix.one_apply]
  rw [(hL2 g).1, hone, ((hL2 g).2.2.1 τ).1]

private theorem act_inv_act (hL2 : L2) (γ : Sp g) {τ : Pt g} (hτ : τ ∈ siegel g) :
    act γ⁻¹.1 (act γ.1 τ) = τ := by
  rw [← (act_mul_apply hL2 _ _ hτ).1, inv_mul_cancel, act_one_apply hL2]

private theorem image_act_mul_of_mem_stab (hL2 : L2) {M : ℕ} {V : Set (Pt g)} (hV : Closed (thForms M) V)
    (hinv : orb (stab g M) V = V) (γ h : Sp g) (hh : h ∈ stab g M) :
    act (γ * h).1 '' V = act γ.1 '' V := by
  have hVs : V ⊆ siegel g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ stab g M, ∀ τ ∈ V, act k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨act h.1 τ, hmem h hh τ hτ, ((act_mul_apply hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨act h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (act_mul_apply hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

private theorem exists_adm_act (hL2 : L2) (lieTransportOfStructure₃ : LieTransportOfStructure) (γ : Sp g) {p : Pt g} (hp : p ∈ siegel g)
    {𝔥 : Lie g} {N : ℕ} (hA : Adm 𝔥 p) (hmd : md 𝔥 p = sd p) (hD : Den (𝔥 : Set (Mat g ℚ)) N) :
    ∃ 𝔥' : Lie g, Adm 𝔥' (act γ.1 p) ∧ md 𝔥' (act γ.1 p) = sd (act γ.1 p) ∧ Den (𝔥' : Set (Mat g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, hpt, hrest⟩ := lieTransportOfStructure₃ g _ hα
  obtain ⟨𝔥', h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := hrest 𝔥 𝔥' h'
  obtain ⟨-, -, hadm, -, hmd'⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨𝔥', hadm hA, by rw [hmd', hmd, (hpt p hp).2.1], hden γ rfl N hD⟩

private theorem sd_act (hL2 : L2) (lieTransportOfStructure₃ : LieTransportOfStructure) (γ : Sp g) {p : Pt g} (hp : p ∈ siegel g) :
    sd (act γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((lieTransportOfStructure₃ g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

private theorem adm_of_keeps (hL9 : L9) (specialDomainsAdmissible₃ : SpecialDomainsAdmissible) (hL13 : FiltrationPreservingCriterion) {𝔥 : Lie g} {N : ℕ} {v : MatrixTensorSquare₂ g ℤ}
    {p q : Pt g} (hA : Adm 𝔥 p) (hmd : md 𝔥 p = sd p) (hv : IsProj 𝔥 N v) (hq : q ∈ siegel g)
    (hk : Keeps (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : Adm 𝔥 q ∧ md 𝔥 q = sd q := by
  obtain ⟨hnor, hdom, hdn, hda, -⟩ := (specialDomainsAdmissible₃ g p).2.1 𝔥 hA
  have hnq : Nor 𝔥 q := (hL13 g 𝔥 N v p hnor hv q hq).1 hk
  have hdq : q ∈ domain 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 hdq, ?_⟩
  rw [((hL9 g 𝔥 p hnor).2.1 q (hdom ▸ hdq)).2.2, hmd, hs]

private theorem exists_proj (specialDomainsAdmissible₃ : SpecialDomainsAdmissible) (hL13 : FiltrationPreservingCriterion) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, Reduced c τ → Nor 𝔩 τ →
      Den (𝔩 : Set (Mat g ℚ)) N → ∃ v : MatrixTensorSquare₂ g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : Mat g ℤ, toQ (app v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • toQ A - toQ (app v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : Pt g} (hτ : Reduced c τ) {𝔥 : Lie g} {N : ℕ} (hNT : N ≤ T)
    (hA : Adm 𝔥 τ) (hD : Den (𝔥 : Set (Mat g ℚ)) N) :
    ∃ v : MatrixTensorSquare₂ g ℤ, IsProj 𝔥 N v ∧ Keeps (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have hnor : Nor 𝔥 τ := ((specialDomainsAdmissible₃ g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, hv⟩ := hC 𝔥 τ N hτ hnor hD
  have hp : IsProj 𝔥 N v := ⟨hD.1, hv⟩
  refine ⟨v, hp, (hL13 g 𝔥 N v τ hnor hp τ hA.1).2 hnor, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast hNT
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

end WeaklySpecialDomains

end SiegelZilberPink

theorem SiegelZilberPink.WeaklySpecialDomains.T4_of : SiegelZilberPink.L2 → SiegelZilberPink.L9 → SiegelZilberPink.SpecialDomainsAdmissible → SiegelZilberPink.LieTransportOfStructure → SiegelZilberPink.FiltrationPreservingCriterion → SiegelZilberPink.ReducedIntegralTensorBound → SiegelZilberPink.A2 → SiegelZilberPink.T0s → SiegelZilberPink.T2 → SiegelZilberPink.T3 → SiegelZilberPink.T4 := by
  intro hL2 hL9 specialDomainsAdmissible₃ lieTransportOfStructure₃ hL13 hLemS hA2 hT0s hT2 hT3 g M 𝒯 c hl hAS hc hred hcount V hV ε hε
  classical
  obtain ⟨hstab, -, hfin, -, hclosed, horb, -, -⟩ := hA2 g M 𝒯 hl
  have hVs : V ⊆ siegel g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := Sp g ⧸ stab g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have hε2 : 0 < ε / 2 := half_pos hε
  choose Cx hCx using fun x : Q => hcount (act (Quotient.out x).1 '' V) (ε / 2) (hclosed _ V hV) hε2
  obtain ⟨CS, hCS⟩ := hLemS g c hc
  set K : ℝ := max CS 1 with hKdef
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  set B : ℝ := ∑ x, max (Cx x) 0 with hBdef
  refine ⟨(Fintype.card Q : ℝ) * B * K ^ (ε / 2), ?_⟩
  intro r T S hT hS hpar hcard
  have hγ : ∀ τ, ∃ γ : Sp g, τ ∈ siegel g → Reduced c (act γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ siegel g
    · obtain ⟨γ, hγ⟩ := hred τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose γf hγf using hγ
  let cls : Pt g → Q := fun p => (γf p : Q)
  have hout : ∀ p, act (Quotient.out (cls p)).1 '' V = act (γf p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (stab g M) (γf p)
    change act (Quotient.out (QuotientGroup.mk (γf p) : Q)).1 '' V = _
    rw [hh]
    exact WeaklySpecialDomains.image_act_mul_of_mem_stab hL2 hV (horb V hV) _ _ h.2
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hpow : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set Sx := S.filter fun p => cls p = x with hSx
  have hSxS : ∀ p ∈ Sx, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have hdat : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, Adm 𝔥 (act (γf p).1 p) ∧
      md 𝔥 (act (γf p).1 p) = sd (act (γf p).1 p) ∧ Den (𝔥 : Set (Mat g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, hNT, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (hT0s g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, hmd, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨𝔥', h'⟩ := WeaklySpecialDomains.exists_adm_act hL2 lieTransportOfStructure₃ (γf p) hps hA hmd hD
    exact ⟨𝔥', N, hNT, h'⟩
  have hv : ∀ τ : Pt g, ∃ v : MatrixTensorSquare₂ g ℤ, (∃ p ∈ S, τ = act (γf p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      Adm 𝔥 τ ∧ md 𝔥 τ = sd τ ∧ IsProj 𝔥 N v ∧ Keeps (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = act (γf p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, hNT, hA, hmd, hD⟩ := hdat p hp
      obtain ⟨v, hv1, hv2, hv3⟩ := WeaklySpecialDomains.exists_proj specialDomainsAdmissible₃ hL13 hCS (le_max_left _ _) hK0
        (hγf p (hVs (hS p hp).1)) hNT hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, hmd, hv1, hv2, hv3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose vf hvf using hv
  set S' := Sx.image fun p => act (γf p).1 p with hS'
  have hinj : Set.InjOn (fun p => act (γf p).1 p) Sx := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := hSxS p hp
    obtain ⟨hqS, hqx⟩ := hSxS q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q hqS).1
    have hcl : ((γf p)⁻¹ * γf q) ∈ stab g M := QuotientGroup.eq.1 (hpx.trans hqx.symm)
    have hpq' : p = act ((γf p)⁻¹ * γf q).1 q := by
      rw [(WeaklySpecialDomains.act_mul_apply hL2 _ _ hqs).1, ← show act (γf p).1 p = act (γf q).1 q from hpq,
        WeaklySpecialDomains.act_inv_act hL2 _ hps]
    have := (hstab _).1 hcl q hqs
    rw [← hpq'] at this
    exact (hpar q hqS p hpS this).symm
  have hcardS' : S'.card = Sx.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, hArc, hHol, hτ0, hw0, hrk, hτV⟩ := hCx x (K * (T : ℝ) ^ 2) S' vf
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := hSxS p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, hγf p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [hcardS']
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← hpow]
      have h1 : Cx x ≤ B := (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun y => max (Cx y) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ x))
      have h2 : 0 ≤ K ^ (ε / 2) * (T : ℝ) ^ ε := by positivity
      nlinarith)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨hqS, hqx⟩ := hSxS q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨hq'S, -⟩ := hSxS q' hq'
  have hqs := hVs (hS q hqS).1
  obtain ⟨𝔥, N, hA, hmd, hproj, -, -⟩ := hvf _ ⟨q', hq'S, rfl⟩
  have hk0 : Keeps ((vf (act (γf q').1 q')).map (Int.cast : ℤ → ℂ)) (act (γf q).1 q) := by
    have := (hτV 0 (Metric.mem_ball_self one_pos)).2
    rwa [hτ0, hw0] at this
  have hsd : sd (act (γf q).1 q) = sd (act (γf q').1 q') := by
    rw [WeaklySpecialDomains.sd_act hL2 lieTransportOfStructure₃ _ hqs, WeaklySpecialDomains.sd_act hL2 lieTransportOfStructure₃ _ (hVs (hS q' hq'S).1), (hdat q hqS).1,
      (hdat q' hq'S).1]
  obtain ⟨hA₁, hmd₁⟩ := WeaklySpecialDomains.adm_of_keeps hL9 specialDomainsAdmissible₃ hL13 hA hmd hproj
    (WeaklySpecialDomains.act_mul_apply hL2 1 (γf q) hqs).2 hk0 hsd
  have hA₀ : Adm 𝔥 (τ 0) := by rw [hτ0]; exact hA₁
  have hmd₀ : md 𝔥 (τ 0) = sd (τ 0) := by rw [hτ0]; exact hmd₁
  have hJ := hT2 g M 𝒯 hl hAS (act (Quotient.out x).1 '' V) 𝔥 N (vf (act (γf q').1 q')) τ w
    (hclosed _ V hV) hArc hHol hrk hw0 hproj hA₀ hmd₀ hτV
  have hVx : act (Quotient.out x).1 '' V = act (γf q).1 '' V := by rw [← hqx]; exact hout q
  rw [hτ0, hVx] at hJ
  exact ⟨q, hqS, hT3 g M 𝒯 hl (γf q) V q hVs hqs hJ⟩
