import AbcConjecture.NumberFields.Vojta.Effective.ProductFormula.RationalFunctions
import AbcConjecture.NumberFields.Vojta.Effective.Bound.Lemmas
import AbcConjecture.NumberFields.Vojta.RationalFunctions.Lemmas
import AbcConjecture.NumberFields.Vojta.RationalFunctions.Houses

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Gate
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V.Rational Height
open AbcNumberFields.UniformInequality (lh lD)
open Fintype (card)

namespace BoundedAssemblyReduction

def quotBound (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem add_mul_le {G : ℕ → ℕ} (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b ∧ x * y ≤ G^[max i j + 1] b :=
  ⟨hG.add_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _)),
    hG.mul_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))⟩

theorem bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem coverSize_mono {γ ι ζ φ : Type} {𝒜 : Cover γ ι ζ φ} {g g' : ℕ} (h : CoverSize g 𝒜) (hg : g ≤ g') :
    CoverSize g' 𝒜 :=
  ⟨bounded_mono h.1 hg, ⟨h.2.1.1.trans hg, fun k => bounded_mono (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => bounded_mono ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => bounded_mono ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem ht_pow_le (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, ProductFormulaHeightLemmas.ht_one, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := ProductFormulaHeightLemmas.ht_mul_le (x ^ i) x
    push_cast
    linarith

theorem ht_sum_range_le (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, ProductFormulaHeightLemmas.ht_zero, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := ProductFormulaHeightLemmas.ht_add_le (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem ht_evalAt_le {G : ℕ → ℕ} (hQ : QuotHeight G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded g P) (c : γ → F) (t : ι → F) {L : ℝ} (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (evalAt c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : QuotOfSize g (Sum.elim c t) (evalAt c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG0 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (evalAt c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hG0

theorem ht_evalRoot_le {G : ℕ → ℕ} (hQ : QuotHeight G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : BoundedPoly g P) (c : γ → F) (t : ι → F) (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (hϑ : ht ϑ ≤ L) :
    ht (evalRoot c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hG0 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold evalRoot
  rw [Polynomial.eval₂_eq_sum_range]
  have hterm : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (evalAt c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := ProductFormulaHeightLemmas.ht_mul_le (evalAt c t (P.coeff i)) (ϑ ^ i)
    have h2 := ht_pow_le ϑ i
    have h3 := ht_evalAt_le hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold AbcVojtaHyperbolicity.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have hdeg : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), evalAt c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (evalAt c t (P.coeff i) * ϑ ^ i)) :=
        ht_sum_range_le _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum hterm
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right hdeg hB0

theorem ht_quot_le {G : ℕ → ℕ} (hQ : QuotHeight G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : BoundedPoly g P) (hD : Bounded g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (hJ : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J) (hϑ : ht ϑ ≤ (g + 1) * J) :
    ht (evalRoot c t ϑ P / evalAt c t D) ≤ quotBound G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hG0 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := ht_evalRoot_le hQ hP c t ϑ hL hc ht' hϑ
  have h2 := ht_evalAt_le hQ hD c t hc ht'
  have h3 := ProductFormulaHeightLemmas.ht_div_le (evalRoot c t ϑ P) (evalAt c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) := mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 hG0
    linarith
  have h6 : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ g + 1)
  unfold quotBound
  push_cast
  nlinarith

end Height

end BoundedAssemblyReduction

open BoundedAssemblyReduction ProductFormulaHeightLemmas in
theorem boundedAssemblyReduction_effective : BoundedAssemblyReduction := by
  intro denominator G G' hGG' master merge system input _bound quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C0 r hW hn _etale hforms hsize hcover hδ hC0 hr
  classical
  have hG := hGG'.1
  have laws := houseLaws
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
  obtain ⟨Nm, hNmG, hNm⟩ := merge ζ φ d (n * k) (Cz + g * g + g) (Cz : ℝ) (by omega)
    (by exact_mod_cast (show Cz ≤ Cz + g * g + g by omega))
  obtain ⟨km, hkm⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + Nm + (g + 1) ^ 4 := ⟨_, rfl⟩
  have hdg : d ≤ g := by omega
  have hcσν : card (σ ⊕ ν) ≤ g := by omega
  have hp4 : 2 * g * g * g + g * g + 2 * g + 1 ≤ (g + 1) ^ 4 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), Nat.zero_le g]
  have hdc : 2 * d * card (σ ⊕ ν) * g ≤ 2 * g * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hdg) hcσν) le_rfl
  have hdγ : d * card γ ≤ g * g := Nat.mul_le_mul hdg (by omega)
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have hkk : k + 1 ≤ km := by omega
  have hkm0 : 0 < km := by omega
  have hkN : (Nm : ℝ) ≤ km := by exact_mod_cast (show Nm ≤ km by omega)
  have hkC : 2 * d * card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast (show 2 * d * card (σ ⊕ ν) * g ≤ km by omega)
  have hkγ : (d : ℝ) * card γ ≤ km := by exact_mod_cast (show d * card γ ≤ km by omega)
  have hk2g : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have hkmR : (0 : ℝ) < km := by exact_mod_cast hkm0
  have hinvk : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hkmR two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right hk2g hδ0.le, hδ]
  obtain ⟨gM, hgM⟩ : ∃ gM : ℕ, gM = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have hφζ : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hgsq : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨ρm, hρm, hmaster⟩ := master (Option γ) (Free (σ ⊕ ν) φ) (Dependent ζ φ) (Option σ) den num
    Free.coordinate (.inr (.inr 0)) n km d e gM r hn hkm0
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
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : ℝ,
      ρ0 = min 1 (min (ρm / (2 * d * card γ + 1)) (δ / (2 * (d + 1) * Nm + 1))) := ⟨_, rfl⟩
  have hρ0pos : 0 < ρ0 := by rw [hρ0]; positivity
  have hρ01 : ρ0 ≤ 1 := by rw [hρ0]; exact min_le_left _ _
  have hρ0m : ρ0 ≤ ρm / (2 * d * card γ + 1) := by
    rw [hρ0]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ0δ : ρ0 ≤ δ / (2 * (d + 1) * Nm + 1) := by
    rw [hρ0]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hApos : (0 : ℝ) < 2 * d * card γ + 1 := by positivity
  have hBpos : (0 : ℝ) < 2 * (d + 1) * Nm + 1 := by positivity
  have hρm' : 2 * d * card γ * ρ0 ≤ ρm := by
    have := (le_div_iff₀ hApos).mp hρ0m
    linear_combination this + hρ0pos.le
  have hρδ : ((d : ℝ) + 1) * Nm * ρ0 ≤ δ / 2 := by
    have := (le_div_iff₀ hBpos).mp hρ0δ
    linear_combination this / 2 + hρ0pos.le / 2
  have hρG : 1 ≤ (G' g : ℝ) * ρ0 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (2 * d * card γ + 1) * G gM + (2 * (d + 1) * Nm + 1) * g + 1 := ⟨_, rfl⟩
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
    have ld : d ≤ G^[0] g := hdg
    have lγ : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have ld1 : d + 1 ≤ G^[1] g := by omega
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
    have t3 := (add_mul_le hG (add_mul_le hG (add_mul_le hG l2c ld).2 lγ).2 l1c).1
    have t4 := (add_mul_le hG t3 f1).2
    have t7 := (add_mul_le hG (add_mul_le hG (add_mul_le hG l2c ld1).2 nm).2 l1c).1
    have t10 := (add_mul_le hG (add_mul_le hG t4 (add_mul_le hG t7 l0).2).1 l1c).1
    have hTG : T ≤ G' g := hGG'.le ((le_of_eq hT).trans t10) (by decide)
    have hTR : (T : ℝ) = (2 * d * card γ + 1) * G gM + (2 * (d + 1) * Nm + 1) * g + 1 := by rw [hT]; push_cast; ring
    have hGM0 : (0 : ℝ) ≤ G gM := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ Nm := Nat.cast_nonneg _
    have hT1 : 1 ≤ (T : ℝ) * ρ0 := by
      rw [hρ0, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (2 * d * card γ + 1) * G gM + (2 * (d + 1) * Nm + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ hApos, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hρm hApos.le
        have h2 : (0 : ℝ) ≤ ((2 * (d + 1) * Nm + 1) * g + 1) * ρm := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ hBpos, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ hBpos.le
        have h2 : (0 : ℝ) ≤ ((2 * d * card γ + 1) * G gM + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact hT1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hTG) hρ0pos.le)
  refine ⟨ρ0, hρG, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc htt hϑ hD hroot hβ hfin hinf horder
  have hdisc' : lD F ≤ ρ0 * J := hdisc
  have hlD1 : 1 ≤ lD F := (laws F).1
  have hJ0 : 0 < J := by
    by_contra h
    have : ρ0 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0pos.le (not_lt.mp h)
    linarith only [this, hdisc', hlD1]
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left hJ0.le hρ01
    linarith only [this, hdisc', hlD1]
  have hlDJ : lD F ≤ J := hdisc'.trans (mul_le_of_le_one_left hJ0.le hρ01)
  have lh0 : ∀ x : 𝓞 F, 0 ≤ lh x := fun x => ((laws F).2 x 0).2.2.2.1
  have lhint : ∀ m : ℤ, lh (m : 𝓞 F) = lp m := fun m => ((laws F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have hgJ : (0 : ℝ) ≤ g * J := by positivity
  have hCJ : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right hC0 hJ0.le
  have hJL : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [hJ0]
  have hcL : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by
    have := mul_le_mul_of_nonneg_right hρ01 hJ0.le
    linarith only [hc i, this, hgJ]
  have htL : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (htt l).trans (hCJ.trans hJL)
  have hϑL : ht ϑ ≤ (g + 1) * J := hϑ.trans (hCJ.trans hJL)
  have hz : ∀ f i, ht (evalRoot c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D) ≤ (Cz : ℝ) * J := fun f i => by
    rw [hCz]; exact ht_quot_le quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ hcL htL hϑL
  have hβF : ∀ f, evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D ≠ 0 ∧
      ht (evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) ≤ (Cz : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [hCz]; exact ht_quot_le quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ hcL htL hϑL⟩
  obtain ⟨Nc, yc, hNc0, hNclog, hyc⟩ := denominator F γ c
  obtain ⟨Nt, yt, hNt0, hNtlog, hyt⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (ρ0 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, ρ0 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J := Finset.sum_le_sum fun l _ => (htt l).trans hCJ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hNcl : Real.log Nc ≤ d * (Fintype.card γ * (ρ0 * J)) := by
    rw [← hdR]; exact hNclog.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have hycl : ∀ g, lh (yc g) ≤ 2 * d * (Fintype.card γ * (ρ0 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have hNtl : Real.log Nt ≤ d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by
    rw [← hdR]; exact hNtlog.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have hytl : ∀ l, lh (yt l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (hyt l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have hlhNc : lh (Nc : 𝓞 F) = Real.log Nc := by
    rw [← lp_natCast Nc hNc0, ← lhint]; norm_cast
  have hlhNt : lh (Nt : 𝓞 F) = Real.log Nt := by
    rw [← lp_natCast Nt hNt0, ← lhint]; norm_cast
  have hkmJ : 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hkC hJ0.le
    linarith only [this]
  obtain ⟨nn, ww, yy, gg, U, M, μ, νm, νm', hnw, hyg, hνN, hν'N, hU0, hUh, hM0, hMh, hμh, hS0, hid, hnorm⟩ :=
    hNm F hd J (fun f i => evalRoot c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D)
      (fun f => evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b hlDJ hz hβF hfin hinf
  obtain ⟨f0, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hν0 : 0 ≤ νm := (lh0 _).trans (hnw f0 true).2.1
  have hν'0 : 0 ≤ νm' := (lh0 _).trans (hyg f0).1
  let x : Free (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (Nt : 𝓞 F) yt)
    (Sum.elim (fun q => if q.2 = 2 then yy q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : Dependent ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zz : Free (σ ⊕ ν) φ ⊕ Dependent ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (Nc : 𝓞 F) yc
  let τ : Free (σ ⊕ ν) φ ⊕ Dependent ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then νm' / J else if q.2 = 3 then (km : ℝ) else νm / J)
        (fun j => if j = 0 then (km : ℝ) else lh M / J)))
    (fun o => o.elim (km : ℝ) fun _ => νm / J)
  have hxd : ∀ f s, x (Free.denominator f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = yy f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      show algebraMap (𝓞 F) F (yc g) = algebraMap (𝓞 F) F (Nc : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      show algebraMap (𝓞 F) F (yt l) = algebraMap (𝓞 F) F (Nt : 𝓞 F) * t l
      rw [map_natCast]; exact (hyt l).1) hroot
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
    · exact isUnit_iff_ne_zero.mpr (hne (Nat.cast_ne_zero.mpr hNc0.ne'))
    · exact isUnit_iff_ne_zero.mpr (hne (Nat.cast_ne_zero.mpr hNt0.ne'))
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
  have hcJ : 2 * ((d : ℝ) * (Fintype.card γ * (ρ0 * J))) ≤ ρm * J := by
    have := mul_le_mul_of_nonneg_right hρm' hJ0.le
    linear_combination this
  have hposc : 0 ≤ (d : ℝ) * (Fintype.card γ * (ρ0 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by positivity
  have hpt : IntegralPoint den num km ρm J c' zz τ (Nc : ℤ) := by
    refine ⟨hdisc'.trans (mul_le_mul_of_nonneg_right ?_ hJ0.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : ρ0 ≤ ρm := hρ0m.trans (div_le_self hρm0.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show lh (Nc : 𝓞 F) ≤ ρm * J
        rw [hlhNc]
        linear_combination hNcl + hposc + hcJ
      | some g =>
        show lh (yc g) ≤ ρm * J
        linear_combination hycl g + hcJ
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show lh (Nt : 𝓞 F) ≤ km * J
          rw [hlhNt]
          linear_combination hNtl + hpost + hkmJ
        | some l =>
          exact ⟨(hytl l).trans hkmJ, le_rfl⟩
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
            exact (hMh.trans (mul_le_mul_of_nonneg_left hlDJ (Nat.cast_nonneg Nm))).trans hkNJ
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
    · refine ⟨Nat.cast_ne_zero.mpr hNc0.ne', ?_⟩
      rw [lp_natCast Nc hNc0]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJ0.le hρ01)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right hkγ hJ0.le
      linear_combination hNcl + h1 + h2
  have hγ'0 : 0 ≤ lh M / J + νm' / J + ((n * k : ℕ) : ℝ) * (νm / J) := by
    have := lh0 M
    positivity
  have hnormU : ((d : ℝ) * (lh M / J + νm' / J + ((n * k : ℕ) : ℝ) * (νm / J)) + 1 / km) * J ≤
      lp (Algebra.norm ℤ (zz (.inl (.inr (.inr 0))))) := by
    show _ ≤ lp (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (lh M / J + νm' / J + ((n * k : ℕ) : ℝ) * (νm / J)) + 1 / km) * J =
        d * lh M + d * (νm' + ((n * k : ℕ) : ℝ) * νm) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * lh M ≤ d * (Nm * lD F) := mul_le_mul_of_nonneg_left hMh (Nat.cast_nonneg d)
    have h_b : ((d : ℝ) + 1) * Nm * lD F ≤ ((d : ℝ) + 1) * Nm * (ρ0 * J) :=
      mul_le_mul_of_nonneg_left hdisc' (by positivity)
    have h_c : ((d : ℝ) + 1) * Nm * ρ0 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hρδ hJ0.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hinvk hJ0.le
    linear_combination hnorm + horder + h_a + h_b + h_c + h_e
  have hfam : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (Nc : ℤ) → ∀ s : 𝓞 F →+* WittVector p (AbcFoundations.JetTheory.Kb p),
      Family p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) Free.coordinate (.inr (.inr 0)) τ
        (lh M / J + νm' / J + ((n * k : ℕ) : ℝ) * (νm / J)) e km := by
    intro p _ hp hpN s
    have hpN' : ¬ p ∣ Nc := fun h => hpN (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (Nc : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (Nc : WittVector p (AbcFoundations.JetTheory.Kb p)).coeff 0 =
          WittVector.constantCoeff (Nc : WittVector p (AbcFoundations.JetTheory.Kb p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => hpN' ((CharP.cast_eq_zero_iff (AbcFoundations.JetTheory.Kb p) p Nc).mp h0)
    have hu : s (Nc : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hsat := satisfies_of_commonDenominator hI Nc yc (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, hh0, hhdeg, hhsum, hQ⟩ := hforms p (by omega) _ hsat
    have hcW : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (yc g)) := fun g => by
      show s (yc g) = s (Nc : 𝓞 F) * (↑hsN.unit⁻¹ * s (yc g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (Free.denominator f true)) ≤ νm / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ νm' / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ νm / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ hcW m Q A R h hh0 hhdeg hhsum hQ τ (νm / J) (νm' / J) (div_nonneg hν0 hJ0.le) hτ km hkk'
  have hform := hmaster F hd J _ c' zz τ (Nc : ℤ) hpt hγ'0 hnormU hfam
  exact hasRelation_of_hasForm laws _ (Nt : 𝓞 F) (Nat.cast_ne_zero.mpr hNt0.ne') (fun l => yt (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (hyt (.inl l)).1) hform

end AbcNumberFields.V.EffectiveHeightInequalities.Gate
