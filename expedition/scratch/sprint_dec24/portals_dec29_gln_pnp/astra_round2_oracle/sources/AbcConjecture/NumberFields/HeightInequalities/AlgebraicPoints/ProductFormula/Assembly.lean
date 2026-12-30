import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.PolynomialModels
import AbcConjecture.NumberFields.HeightInequalities.Effective.ProductFormula.WittAssembly

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.SharpDiscriminant.Rat UniformInequality AbcNumberFields.V.Rational
open AbcVojtaHyperbolicity (ht)
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded QuotHeight)
open Fintype (card)

namespace BoundedAssemblyReduction

theorem satisfies_of_denominator {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : Satisfies I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : Satisfies I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := ProductFormulaHeightLemmas.pow_mul_eval₂_eq (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have hX0 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := ProductFormulaHeightLemmas.pow_mul_eval₂_eq (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have hsX : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i, (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [hsX, hX0, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem logNorm_le_logHouse₃ {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : logNorm x ≤ lh x := by
  have h := ((AbcNumberFields.V.Rational.houseLaws F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm
  rw [div_le_iff₀ hd]
  linarith

end BoundedAssemblyReduction

open BoundedAssemblyReduction AbcNumberFields.V.EffectiveHeightInequalities.Gate.BoundedAssemblyReduction AbcNumberFields.V.Rational.ProductFormulaHeightLemmas in
theorem boundedAssemblyReduction_holds : BoundedAssemblyReduction := by
  intro scale denominator G G' hGG' master merge system input quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C0 r hW hn
    _etale hforms hsize hcover hδ hC0 hr
  classical
  have hG := hGG'.1
  have house := AbcNumberFields.V.Rational.houseLaws
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hδ0 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, hdenB, hcofB, hnumB, hpres⟩ := system γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (coverSize_mono hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (coverSize_mono hcover (by omega)) (bounded_mono hdenB (by omega)) (bounded_mono hcofB (by omega))
    (fun l => bounded_mono (hnumB l) (by omega))
  obtain ⟨Cz, hCz⟩ : ∃ Cz : ℕ, Cz = quotBound G g := ⟨_, rfl⟩
  obtain ⟨Nm, hNmG, hNm⟩ := merge ζ φ (n * k) (Cz + g * g + g) (Cz : ℝ) (by omega)
    (by exact_mod_cast (show Cz ≤ Cz + g * g + g by omega))
  obtain ⟨km, hkm⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + Nm + (g + 1) ^ 4 := ⟨_, rfl⟩
  have hcσν : card (σ ⊕ ν) ≤ g := by omega
  have hp4 : g * g + 2 * g + 2 ≤ (g + 1) ^ 4 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), hg1]
  have hσg : card (σ ⊕ ν) * g ≤ g * g := Nat.mul_le_mul hcσν le_rfl
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have hkk : k + 1 ≤ km := by omega
  have hkm0 : 0 < km := by omega
  have hkN : (Nm : ℝ) ≤ km := by exact_mod_cast (show Nm ≤ km by omega)
  have hkσ : (card (σ ⊕ ν) : ℝ) * g + 2 ≤ km := by
    exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ km by omega)
  have hkγ : (card γ : ℝ) + 2 ≤ km := by exact_mod_cast (show card γ + 2 ≤ km by omega)
  have hk2g : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have hkmR : (0 : ℝ) < km := by exact_mod_cast hkm0
  have hinvk : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hkmR two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right hk2g hδ0.le, hδ]
  obtain ⟨gM, hgM⟩ : ∃ gM : ℕ, gM = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have hφζ : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hgsq : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨ρm, hρm, hmaster⟩ := master (Option γ) (Free (σ ⊕ ν) φ) (Dependent ζ φ) (Option σ) den num
    Free.coordinate (.inr (.inr 0)) n km e gM r hn hkm0
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (bounded_mono hdenB (by omega)) (fun l => bounded_mono (hnumB l) (by omega))
    (by
      have : (g : ℝ) ≤ gM := by exact_mod_cast (show g ≤ gM by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have hρm0 : 0 < ρm := by
    by_contra h
    have : (G gM : ℝ) * ρm ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [hρm, this]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (card γ + 3) * G gM + (4 * Nm + 1) * g + 1 := ⟨_, rfl⟩
  have hchain : G gM ≤ G' g ∧ T ≤ G' g := by
    have l0 : g ≤ G^[0] g := le_rfl
    have lG : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.add_two_le g; show g + 1 ≤ G g; omega
    have l1c : 1 ≤ G^[1] g := by have := hG.add_two_le g; show 1 ≤ G g; omega
    have l2c : 2 ≤ G^[1] g := by have := hG.add_two_le g; show 2 ≤ G g; omega
    have l4c : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have l8c : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le g)
    have lγ : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have sq := hG.pow_le l1 l2c
    have q4 := hG.pow_le l1 l4c
    have a1 := (add_mul_le hG lG sq).2
    have a2 := (add_mul_le hG l0 l1).2
    have a3 := (add_mul_le hG l1c a1).1
    have a4 := (add_mul_le hG a3 a2).1
    have a5 := (add_mul_le hG l1 a4).2
    have a6 := (le_of_eq hCz).trans (add_mul_le hG a5 a1).1
    have b1 := (add_mul_le hG l0 l0).2
    have b3 := (add_mul_le hG (add_mul_le hG a6 b1).1 l0).1
    have nm := hNmG.trans (hG.apply_le b3)
    have c2 := hG.apply_le (add_mul_le hG l0 b1).1
    have c4 := hG.apply_le (add_mul_le hG c2 l0).1
    have kmL := (le_of_eq hkm).trans (add_mul_le hG (add_mul_le hG c4 nm).1 q4).1
    have gML := (le_of_eq hgM).trans (add_mul_le hG (add_mul_le hG kmL c2).1 (add_mul_le hG l8c sq).2).1
    have f1 := hG.apply_le gML
    have t3 : card γ + 3 ≤ G^[max 0 1 + 1] g := le_trans (by omega) (add_mul_le hG lγ l4c).1
    have t4 := (add_mul_le hG t3 f1).2
    have t7 := (add_mul_le hG (add_mul_le hG l4c nm).2 l1c).1
    have t10 := (add_mul_le hG (add_mul_le hG t4 (add_mul_le hG t7 l0).2).1 l1c).1
    exact ⟨hGG'.le f1 (by decide), hGG'.le ((le_of_eq hT).trans t10) (by decide)⟩
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : ℝ, ρ0 = min 1 (min (ρm / (card γ + 3)) (δ / (4 * Nm + 1))) := ⟨_, rfl⟩
  have hρ0pos : 0 < ρ0 := by rw [hρ0]; positivity
  have hρ01 : ρ0 ≤ 1 := by rw [hρ0]; exact min_le_left _ _
  have hρ0m : ρ0 ≤ ρm / (card γ + 3) := by
    rw [hρ0]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ0δ : ρ0 ≤ δ / (4 * Nm + 1) := by
    rw [hρ0]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hApos : (0 : ℝ) < card γ + 3 := by positivity
  have hBpos : (0 : ℝ) < 4 * Nm + 1 := by positivity
  have hρm' : ((card γ : ℝ) + 2) * ρ0 ≤ ρm := by
    have := (le_div_iff₀ hApos).mp hρ0m
    linarith
  have hρδ : 4 * (Nm : ℝ) * ρ0 ≤ δ := by
    have := (le_div_iff₀ hBpos).mp hρ0δ
    linarith
  have hρ0ρm : ρ0 ≤ ρm := by
    have : (0 : ℝ) ≤ card γ + 1 := by positivity
    nlinarith only [hρm', this, hρ0pos]
  have hρG : 1 ≤ (G' g : ℝ) * ρ0 := by
    have hTR : (T : ℝ) = (card γ + 3) * G gM + (4 * Nm + 1) * g + 1 := by rw [hT]; push_cast; ring
    have hT1 : 1 ≤ (T : ℝ) * ρ0 := by
      rw [hρ0, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (card γ + 3) * G gM + (4 * Nm + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ hApos, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hρm hApos.le
        have h2 : (0 : ℝ) ≤ ((4 * Nm + 1) * g + 1) * ρm := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ hBpos, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ hBpos.le
        have h2 : (0 : ℝ) ≤ ((card γ + 3) * G gM + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact hT1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hchain.2) hρ0pos.le)
  have hG'1 : 1 ≤ G' g := by
    rcases Nat.eq_zero_or_pos (G' g) with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hρG; linarith
    · exact h
  refine ⟨ρ0, hρG, ?_⟩
  intro F _ _ J c t ϑ a b hloss hI hc htt hϑ hD hroot hβ hfin hinf horder
  have hs1 : 1 ≤ scaleLoss (G' g) F := ((scale F).2 (G' g)).1
  have hfE : fieldError F ≤ scaleLoss (G' g) F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hG'1
  have hJ0 : 0 < J := by
    by_contra h
    have : ρ0 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0pos.le (not_lt.mp h)
    linarith only [this, hloss, hs1]
  have hρJ : ρ0 * J ≤ J := mul_le_of_le_one_left hJ0.le hρ01
  have hJ1 : 1 ≤ J := by linarith only [hρJ, hloss, hs1]
  have hfEρ : fieldError F ≤ ρ0 * J := hfE.trans hloss
  have hfEJ : fieldError F ≤ J := hfEρ.trans hρJ
  have hd0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have hgJ : (0 : ℝ) ≤ g * J := by positivity
  have hCJ : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right hC0 hJ0.le
  have hJL : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [hJ0]
  have hcL : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by linarith only [hc i, hρJ, hgJ]
  have htL : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (htt l).trans (hCJ.trans hJL)
  have hϑL : ht ϑ ≤ (g + 1) * J := hϑ.trans (hCJ.trans hJL)
  have hz : ∀ f i, ht (evalRoot c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D) ≤ (Cz : ℝ) * J := fun f i => by
    rw [hCz]; exact ht_quot_le quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ hcL htL hϑL
  have hβF : ∀ f, evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D ≠ 0 ∧
      ht (evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) ≤ (Cz : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [hCz]; exact ht_quot_le quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ hcL htL hϑL⟩
  obtain ⟨mc, yc, hmc0, hmcl, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, yt, hmt0, hmtl, hyt⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ0 * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ0 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J :=
          Finset.sum_le_sum fun l _ => (htt l).trans hCJ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcB : ∑ g ∈ Finset.univ, ht (c g) + 2 * fieldError F ≤ ρm * J := by
    have := mul_le_mul_of_nonneg_right hρm' hJ0.le
    nlinarith only [hSc, hfEρ, this]
  have hcB' : ∑ g ∈ Finset.univ, ht (c g) + 2 * fieldError F ≤ km * J := by
    have h1 := mul_le_mul_of_nonneg_right hkγ hJ0.le
    have h2 : (card γ : ℝ) * (ρ0 * J) ≤ card γ * J := mul_le_mul_of_nonneg_left hρJ (Nat.cast_nonneg _)
    nlinarith only [hSc, hfEJ, h1, h2]
  have htB : ∑ l ∈ Finset.univ, ht (t l) + 2 * fieldError F ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hkσ hJ0.le
    nlinarith only [hSt, hfEJ, this]
  obtain ⟨nn, ww, yy, gg, U, M, μ, νm, νm', hnw, hyg, hνN, hν'N, hU0, hUh, hM0, hMh, hμh, hS0, hid, hnorm⟩ :=
    hNm F J (fun f i => evalRoot c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D)
      (fun f => evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b hfEJ hz hβF hfin hinf
  obtain ⟨f0, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have lh0 : ∀ x : 𝓞 F, 0 ≤ lh x := fun x => ((house F).2 x 0).2.2.2.1
  have hν0 : 0 ≤ νm := (lh0 _).trans (hnw f0 true).2.1
  let x : Free (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt yt)
    (Sum.elim (fun q => if q.2 = 2 then yy q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : Dependent ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zz : Free (σ ⊕ ν) φ ⊕ Dependent ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim mc yc
  let τ : Free (σ ⊕ ν) φ ⊕ Dependent ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then νm' / J else if q.2 = 3 then (km : ℝ) else νm / J)
        (fun j => if j = 0 then (km : ℝ) else lh M / J)))
    (fun o => o.elim (km : ℝ) fun _ => νm / J)
  have hxd : ∀ f s, x (Free.denominator f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = yy f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hyt l (Finset.mem_univ _)).1) hroot
  dsimp only at hP
  obtain ⟨hunitIff, -, hrelIff⟩ := hP
  have hWS := fun j s => weightedSum_eq (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (evalAt c t 𝒜.D)
    (fun f => evalRoot c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (Free.denominator f true)) ^ (n * k)
      / (evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) =
      ∑ f, (yy f : F) * nn f true ^ (n * k) / (evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have hS3 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (Free.denominator f false)) ^ (n * k)
      / (evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hprod : ∏ f, evalRoot c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hne : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (evalAt (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hunitIff.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hne hmc0)
    · exact isUnit_iff_ne_zero.mpr (hne hmt0)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hne (hnw f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hne hU0)
      · exact isUnit_iff_ne_zero.mpr (hne hM0)
    · rw [hWS, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hprod hS0)
  have hden : algebraMap (𝓞 F) F (evalAt c' x den) =
      evalAt (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := algebraMap_evalAt _ _ _
  have hrel := (hrelIff hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show evalAt c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalRoot c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D) := ((hnw f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hWS, hWS, hS, hS3]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalRoot c t ϑ (𝒜.β f)) * hid⟩
  have hkNJ : (Nm : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hkN hJ0.le
  have hpt : SystemPoint den num km (G gM) ρm J c' zz τ mc := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmono := ((scale F).2 (G gM)).2.2 (G' g) hchain.1
      have := mul_le_mul_of_nonneg_right hρ0ρm hJ0.le
      linarith only [hmono, hloss, this]
    · intro o
      cases o with
      | none => exact hmcl.trans hcB
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hcB
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨hmtl.trans htB, le_rfl⟩
        | some l => exact ⟨(hyt l (Finset.mem_univ _)).2.trans htB, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show lh (nn f false) ≤ νm / J * J
            rw [div_mul_cancel₀ _ hJ0.ne']; exact (hnw f false).2.1
          · show νm / J ≤ km
            rw [div_le_iff₀ hJ0]; exact hνN.trans hkNJ
        · refine ⟨?_, ?_⟩
          · show lh (nn f true) ≤ νm / J * J
            rw [div_mul_cancel₀ _ hJ0.ne']; exact (hnw f true).2.1
          · show νm / J ≤ km
            rw [div_le_iff₀ hJ0]; exact hνN.trans hkNJ
        · refine ⟨?_, ?_⟩
          · show lh (yy f) ≤ νm' / J * J
            rw [div_mul_cancel₀ _ hJ0.ne']; exact (hyg f).1
          · show νm' / J ≤ km
            rw [div_le_iff₀ hJ0]; exact hν'N.trans hkNJ
        · refine ⟨?_, le_rfl⟩
          show lh (gg f) ≤ km * J
          exact (hyg f).2.trans hkNJ
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show lh U ≤ km * J
          exact hUh.trans hkNJ
        · refine ⟨?_, ?_⟩
          · show lh M ≤ lh M / J * J
            rw [div_mul_cancel₀ _ hJ0.ne']
          · show lh M / J ≤ km
            rw [div_le_iff₀ hJ0]
            exact (hMh.trans (mul_le_mul_of_nonneg_left hfEJ (Nat.cast_nonneg Nm))).trans hkNJ
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show lh μ ≤ km * J
          exact hμh.trans hkNJ
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show lh (ww f s i) ≤ νm / J * J
            rw [div_mul_cancel₀ _ hJ0.ne']; exact ((hnw f s).2.2 i).2
          · show νm / J ≤ km
            rw [div_le_iff₀ hJ0]; exact hνN.trans hkNJ
    · intro h0
      have h0' : evalAt c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h0', map_zero])
    · intro l
      show evalAt c' x den * w' l = evalAt c' x (num l)
      apply inj
      rw [map_mul, hden, algebraMap_evalAt]
      exact hrel l
    · exact ⟨hmc0, (logNorm_le_logHouse₃ mc).trans (hmcl.trans hcB')⟩
  have hγ'0 : 0 ≤ lh M / J + νm' / J + ((n * k : ℕ) : ℝ) * (νm / J) := by
    have := lh0 M
    have := (lh0 _).trans (hyg f0).1
    positivity
  have hnormU : (lh M / J + νm' / J + ((n * k : ℕ) : ℝ) * (νm / J) + 1 / km) * J ≤
      logNorm (zz (.inl (.inr (.inr 0)))) := by
    show _ ≤ logNorm U
    have expand : (lh M / J + νm' / J + ((n * k : ℕ) : ℝ) * (νm / J) + 1 / km) * J =
        lh M + (νm' + ((n * k : ℕ) : ℝ) * νm) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have hod : δ * J ≤ orderSum (fun f => evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ hd0]; linarith only [horder]
    have h_a : (Nm : ℝ) * fieldError F ≤ Nm * (ρ0 * J) := mul_le_mul_of_nonneg_left hfEρ (Nat.cast_nonneg Nm)
    have h_c : 4 * (Nm : ℝ) * ρ0 * J ≤ δ * J := mul_le_mul_of_nonneg_right hρδ hJ0.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hinvk hJ0.le
    nlinarith only [hnorm, hod, hMh, h_a, h_c, h_e]
  have hfam : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* Witt p), km < p → IsUnit (s mc) →
      Family p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) Free.coordinate (.inr (.inr 0)) τ
        (lh M / J + νm' / J + ((n * k : ℕ) : ℝ) * (νm / J)) e km := by
    intro p _ s hp hsN
    have hu : s mc * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hsat := satisfies_of_denominator hI mc yc (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    obtain ⟨m, Q, A, R, h, hh0, hhdeg, hhsum, hQ⟩ := hforms p (by omega) _ hsat
    have hcW : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (yc g)) := fun g => by
      show s (yc g) = s mc * (↑hsN.unit⁻¹ * s (yc g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (Free.denominator f true)) ≤ νm / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ νm' / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ νm / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ hcW m Q A R h hh0 hhdeg hhsum hQ τ (νm / J) (νm' / J) (div_nonneg hν0 hJ0.le) hτ km hkk'
  have hform := hmaster F J _ c' zz τ mc hpt hγ'0 hnormU hfam
  exact hasRelation_of_hasForm house _ mt hmt0 (fun l => yt (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => (hyt (.inl l) (Finset.mem_univ _)).1) hform

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
