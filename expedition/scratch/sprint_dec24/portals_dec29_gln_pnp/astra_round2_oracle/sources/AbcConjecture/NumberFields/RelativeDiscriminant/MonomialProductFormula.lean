import AbcConjecture.NumberFields.RelativeDiscriminant.ProductFormula
import AbcConjecture.NumberFields.Vojta.PlaceClasses.ProductFormula

noncomputable section
namespace AbcNumberFields.Relative
open AbcFoundations NumberField Module AbcVojtaHyperbolicity Height AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate AbcNumberFields.V.Four
open AbcNumberFields.DegreeFree.Vojta
open AbcNumberFields.SharpDiscriminant.Core (Model)
open Fintype (card)

private theorem mul_pow_six_le_of_polyDominating {a : ℕ} {G : ℕ → ℕ} (h : IsMonotoneDominating a G) (y : ℕ) :
    1000 * (y + 1) ^ 6 ≤ G y := by
  refine le_trans ?_ (h.2 y)
  unfold fair
  have h16 : 16 ≤ (a + 10) ^ 2 :=
    (by norm_num : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  calc 1000 * (y + 1) ^ 6 ≤ 2 ^ 10 * (y + 2) ^ 6 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 6)
    _ ≤ (y + 2) ^ 10 * (y + 2) ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 10)
    _ = (y + 2) ^ 16 := by ring
    _ ≤ (a + y + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h16

private theorem add_add_two_le_of_polyDominating {a : ℕ} {G : ℕ → ℕ} (h : IsMonotoneDominating a G) (y : ℕ) : a + y + 2 ≤ G y :=
  le_trans (Nat.le_self_pow (by positivity) _) (h.2 y)

private theorem iterate_le_iterate {a : ℕ} {G : ℕ → ℕ} (h : IsMonotoneDominating a G) {i j : ℕ} (hij : i ≤ j)
    (x : ℕ) :
    G^[i] x ≤ G^[j] x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (by omega : G^[j] x ≤ a + G^[j] x + 2) (add_add_two_le_of_polyDominating h _))

private theorem value_le_one_of_max {F Φ : Type} [Field F] (ν : F → ℝ)
    (hmul : ∀ x z, ν (x * z) = ν x * ν z) (hnn : ∀ x, 0 ≤ ν x) (hone : ν 1 = 1) (v : Φ → F)
    (inv : Φ → Φ) (hinv : ∀ f, v f * v (inv f) = 1) (y : Φ)
    (hy : ∀ f, ν (v f) ≤ ν (v y)) (o : Option Φ) : ν (o.elim 1 v * v (inv y)) ≤ 1 := by
  have h1 : ν (v y) * ν (v (inv y)) = 1 := by rw [← hmul, hinv, hone]
  have h2 := hy (inv y)
  have h0 := hnn (v (inv y))
  have hy1 : 1 ≤ ν (v y) := by nlinarith [hnn (v y)]
  cases o with
  | none =>
    rw [Option.elim_none, one_mul]
    nlinarith
  | some o =>
    rw [Option.elim_some, hmul]
    calc ν (v o) * ν (v (inv y)) ≤ ν (v y) * ν (v (inv y)) := mul_le_mul_of_nonneg_right (hy o) h0
      _ = 1 := h1

private theorem le_mul_of_scaled {X Y ρ z J : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 1 ≤ X * ρ)
    (hz : 0 ≤ z) (hJ : Y * z ≤ J) : z ≤ ρ * J := by
  have hρ0 : 0 ≤ ρ := (pos_of_mul_pos_right (by linarith) hX.le).le
  calc z = 1 * z := (one_mul z).symm
    _ ≤ (X * ρ) * z := mul_le_mul_of_nonneg_right hρ hz
    _ ≤ (Y * ρ) * z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY hρ0) hz
    _ = ρ * (Y * z) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left hJ hρ0

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcVojtaHyperbolicity.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_sub_le {F : Type} [Field F] [NumberField F] (x y : F) :
    AbcVojtaHyperbolicity.ht (x - y) ≤ Real.log 2 + AbcVojtaHyperbolicity.ht x + AbcVojtaHyperbolicity.ht y := by
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at h
  unfold AbcVojtaHyperbolicity.ht
  rw [show Real.log 2 + logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F =
      (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F by field_simp]
  gcongr

private theorem modelBounded_mono {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : Model γ s Φ B} {g g₁ : ℕ} (h : ModelBounded g 𝓜) (hg : g ≤ g₁) : ModelBounded g₁ 𝓜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded g P → Bounded g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, BoundedPoly g q → BoundedPoly g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨h.1.trans hg, hb h.2.1, hp h.2.2.1, fun f => hp (h.2.2.2.1 f), fun β => hb (h.2.2.2.2 β)⟩

private theorem coverSize_mono {γ ι ζ φ : Type} {𝒜 : AbcNumberFields.V.Cover γ ι ζ φ} {g g₁ : ℕ}
    (h : CoverSize g 𝒜) (hg : g ≤ g₁) : CoverSize g₁ 𝒜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded g P → Bounded g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, BoundedPoly g q → BoundedPoly g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨hb h.1, hp h.2.1, fun f i => hp (h.2.2.1 f i), fun f => hp (h.2.2.2 f)⟩

private theorem classes_size_mono {Φ η ψ ζ : Type} [Fintype η] [Fintype ψ] [Fintype ζ]
    {𝒞 : Classes Φ η ψ ζ} {g g₁ : ℕ} (h : 𝒞.Size g) (hg : g ≤ g₁) : 𝒞.Size g₁ :=
  ⟨h.1.trans hg, fun f j => ⟨(h.2 f j).1.trans hg, fun i μ hμ => ((h.2 f j).2 i μ hμ).trans hg⟩⟩

theorem monomialFormulaOf : AbcNumberFields.Relative.MonomialFormulaOf := by
  intro loss sizes a G G' step family cover product γ Φ η ψ ζ _ _ _ _ _ s 𝓜 I 𝒞 n g Q hvalid hsize
    hs hn hns hgen F _ _ J c t ϑ v u f₀ f₁ hJ hcJ hI hpt hv hu hinf hfin horder
  have hfair := step.1
  set d := finrank ℚ F with hd_def
  obtain ⟨D, hDG, hD⟩ := family γ Φ η ψ ζ s 𝓜 I 𝒞 n g hvalid hn hns
  set b : ℕ := g * (D * g ^ 2 + 1) with hb_def
  obtain ⟨hcardM, -⟩ := hvalid.2.2
  have hcardC := hsize.1
  set N := G g with hN
  have hgN : g ≤ N := (by omega : g ≤ a + g + 2).trans (add_add_two_le_of_polyDominating hfair g)
  have haN : a ≤ N := (by omega : a ≤ a + g + 2).trans (add_add_two_le_of_polyDominating hfair g)
  have hN6 : N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have hbN : b ≤ 2 * (N + 1) ^ 6 := by
    have hg1 : g ≤ N + 1 := by omega
    have hD1 : D ≤ N + 1 := by omega
    have h1 : b ≤ (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) := by
      rw [hb_def]
      exact Nat.mul_le_mul hg1
        (Nat.add_le_add_right (Nat.mul_le_mul hD1 (Nat.pow_le_pow_left hg1 2)) 1)
    have h4 : (N + 1) ^ 4 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) = (N + 1) ^ 4 + (N + 1) := by ring
    omega
  have hg₁ : g + b + D ≤ G N := by
    have := mul_pow_six_le_of_polyDominating hfair N
    omega
  set M := G (G N) with hM
  have hGN : G N ≤ M := (by omega : G N ≤ a + G N + 2).trans (add_add_two_le_of_polyDominating hfair _)
  set E := G (g + b) with hE
  have hEM : E ≤ M := hfair.1 (by omega)
  have hgE : g < E := (by omega : g < a + (g + b) + 2).trans_le (add_add_two_le_of_polyDominating hfair _)
  set g' := G M with hg'
  have hMg' : M + a + 2 ≤ g' := (by omega : M + a + 2 ≤ a + M + 2).trans (add_add_two_le_of_polyDominating hfair _)
  have hM6 := mul_pow_six_le_of_polyDominating hfair M
  have hMM : M * M ≤ (M + 1) ^ 6 := by
    calc M * M ≤ (M + 1) ^ 2 := by nlinarith
      _ ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpsiPhi : card ψ * card Φ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  have hsz : E + E + card γ + card η + card (ζ ⊕ Option Φ) + card (ψ × Φ) ≤ g' := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
    have : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    omega
  have hGg' : G g' ≤ G' g := by
    have h59 := iterate_le_iterate hfair (by norm_num : 5 ≤ 9) g
    exact h59.trans (step.2 g)
  have hEG' : E ≤ G' g := by
    have h39 : G^[3] g ≤ G^[9] g := iterate_le_iterate hfair (by norm_num) g
    exact hEM.trans (h39.trans (step.2 g))
  obtain ⟨𝒜, hcov, hEt, hImpl, hpts⟩ := cover γ Φ η ψ ζ s 𝓜 𝒞 b D (g + b + D)
    (modelBounded_mono hvalid.2.2 (by omega)) (classes_size_mono hsize (by omega)) (by omega)
  have hcov' : CoverSize g' 𝒜 := coverSize_mono hcov ((hfair.1 hg₁).trans (by omega))
  have hImpl' : ∀ (p : ℕ) [Fact p.Prime], E < p → ∀ c', Satisfies I c' → ImplicitAt 𝒜 p n E E c' :=
    fun p _ hp c' hc' => hImpl p n E c' (hD b p hp c' hc' (hgen p (hgE.trans hp) c' hc'))
  set C : ℝ := 2 * g + 1 with hC_def
  have hC : C ≤ (g' : ℝ) := by
    have : 2 * g + 1 ≤ g' := by omega
    rw [hC_def]; exact_mod_cast this
  have hQ1 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  obtain ⟨ρ, hρ, hconc⟩ :=
    product γ (Fin s) η (ζ ⊕ Option Φ) (ψ × Φ) 𝒜 I n E E g' Q 1 C ((Q : ℝ) + 1)⁻¹
    trivial hn (by rw [Fintype.card_fin]; omega) (hEt I hvalid.1) hImpl' hsz hcov'
    (by rw [mul_one]; exact_mod_cast (by omega : 1 ≤ g')) hC
    (le_of_eq (mul_inv_cancel₀ hQ1.ne').symm)
  obtain ⟨-, hinv, hroot, -, -⟩ := hvalid.1 F c t ϑ v hI hpt.1 hpt.2.1 hpt.2.2
  obtain ⟨a₁, a₂, _b₁, _e₁, hcomp⟩ := hvalid.2.1
  have hϑ : v a₁ - v a₂ = ϑ := (hcomp F c t ϑ v hI hpt.1 hpt.2.1 hpt.2.2).1
  have hv0 : ∀ f, v f ≠ 0 := fun f h0 => by
    have h1 := hinv f
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hgain0 : ∀ f, 𝒞.gain v u f ≠ 0 := fun f => mul_ne_zero (hv0 _) (Units.ne_zero _)
  obtain ⟨hD0, hW0, hz, hβ⟩ := hpts F c t ϑ v u hpt
  set x : Fin s ⊕ η → F := Sum.elim t fun j => (u j : F) with hx
  have hmax : ∀ ν : F → ℝ, ∃ y : Φ, ∀ f, ν (v f) ≤ ν (v y) := fun ν => by
    obtain ⟨y, -, hy⟩ :=
      Finset.exists_max_image Finset.univ (fun f => ν (v f)) ⟨a₁, Finset.mem_univ _⟩
    exact ⟨y, fun f => hy f (Finset.mem_univ _)⟩
  choose y₀ hy₀ using fun w : InfinitePlace F => hmax w
  choose y₁ hy₁ using fun w : FinitePlace F => hmax w
  let a' : InfinitePlace F → ψ × Φ := fun w => (f₀ w, y₀ w)
  let b' : FinitePlace F → ψ × Φ := fun w => (f₁ w, y₁ w)
  obtain ⟨-, hloss⟩ := loss F
  have hL1 : 1 ≤ scaleLoss (G' g) F := (hloss (G' g)).1
  have hChain_first_antitone : scaleLoss (G g') F ≤ scaleLoss (G' g) F := (hloss (G g')).2.2 _ hGg'
  have hQ2 : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have hY1 : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g := one_le_pow₀ hQ2
  have hJ1 : 1 ≤ J := by
    have := one_le_mul_of_one_le_of_one_le hY1 hL1
    linarith
  have hJ0 : 0 ≤ J := by linarith
  have hX0 : (0 : ℝ) < ((Q : ℝ) + 2) ^ G g' := by positivity
  have hXY : ((Q : ℝ) + 2) ^ G g' ≤ ((Q : ℝ) + 2) ^ G' g := pow_le_pow_right₀ hQ2 hGg'
  have hd0 : (0 : ℝ) < d := by rw [hd_def]; exact_mod_cast Module.finrank_pos
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hgJ : (g : ℝ) * J ≤ C * J := mul_le_mul_of_nonneg_right (by rw [hC_def]; linarith) hJ0
  have horder' : 1 * (d : ℝ) * J ≤
      orderSum (fun f => evalRoot c x ϑ (𝒜.β f) / evalAt c x 𝒜.D) a' b' := by
    have hfun : (fun f => evalRoot c x ϑ (𝒜.β f) / evalAt c x 𝒜.D) =
        fun f : ψ × Φ => 𝒞.gain v u f.1 ^ b * v f.2 ^ D := funext fun f => by rw [hβ f]; rfl
    rw [hfun, Types.orderSum_pow_mul_pow (fun f : ψ × Φ => 𝒞.gain v u f.1) (fun f => v f.2)
      (fun f => hgain0 _) (fun f => hv0 _) b D a' b']
    have hS : orderSum (fun f : ψ × Φ => 𝒞.gain v u f.1) a' b' = orderSum (𝒞.gain v u) f₀ f₁ := rfl
    have hT : -(∑ f, logHeight₁ (v f)) ≤ orderSum (fun f : ψ × Φ => v f.2) a' b' := by
      have := Types.sum_log_le_sum_logHeight sizes v hv0 y₀ y₁
      change -(∑ f, logHeight₁ (v f)) ≤
        -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (y₀ w))) +
          ∑ᶠ w : FinitePlace F, Real.log (w (v (y₁ w))))
      linarith
    have hH : ∑ f, logHeight₁ (v f) ≤ g * (d * (g * J)) := by
      have hf : ∀ f, logHeight₁ (v f) ≤ d * (g * J) := fun f => by
        have h1 := hv f
        rw [AbcVojtaHyperbolicity.ht, ← hd_def, div_le_iff₀ hd0] at h1
        linarith
      calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * (g * J) := Finset.sum_le_sum fun f _ => hf f
        _ = card Φ * (d * (g * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ g * (d * (g * J)) := by
          have : (card Φ : ℝ) ≤ g := by exact_mod_cast (by omega : card Φ ≤ g)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [hS]
    have hbR : (b : ℝ) = g * (D * g ^ 2 + 1) := by rw [hb_def]; push_cast; ring
    have hK : (0 : ℝ) ≤ D * g ^ 2 := by positivity
    have h1 : (D * g ^ 2 + 1) * (d * J) ≤ (b : ℝ) * orderSum (𝒞.gain v u) f₀ f₁ := by
      rw [hbR]
      calc ((D : ℝ) * g ^ 2 + 1) * (d * J)
          ≤ (D * g ^ 2 + 1) * (g * orderSum (𝒞.gain v u) f₀ f₁) :=
            mul_le_mul_of_nonneg_left horder (by linarith)
        _ = g * (D * g ^ 2 + 1) * orderSum (𝒞.gain v u) f₀ f₁ := by ring
    have h2 : -((D : ℝ) * (g * (d * (g * J)))) ≤ D * orderSum (fun f : ψ × Φ => v f.2) a' b' := by
      have := mul_le_mul_of_nonneg_left (hT.trans' (neg_le_neg hH)) (Nat.cast_nonneg D)
      linarith
    have h3 : (D : ℝ) * (g * (d * (g * J))) = D * g ^ 2 * (d * J) := by ring
    have h4 : ((D : ℝ) * g ^ 2 + 1) * (d * J) = D * g ^ 2 * (d * J) + d * J := by ring
    have h5 : 1 * (d : ℝ) * J = d * J := by ring
    linarith
  have hdisc : scaleLoss (G g') F ≤ ρ * J :=
    le_mul_of_scaled hX0 hXY hρ (by linarith [(hloss (G g')).1])
      ((mul_le_mul_of_nonneg_left hChain_first_antitone (by positivity)).trans hJ)
  have hcρ : ∀ j, AbcVojtaHyperbolicity.ht (c j) ≤ ρ * J :=
    fun j => le_mul_of_scaled hX0 hXY hρ (ht_nonneg _) (hcJ j)
  have hxC : ∀ l, AbcVojtaHyperbolicity.ht (x l) ≤ C * J := by
    rintro (i | j)
    · change AbcVojtaHyperbolicity.ht (t i) ≤ C * J
      rw [← hroot i]
      exact (hv _).trans hgJ
    · exact (hu j).trans hgJ
  have hϑC : AbcVojtaHyperbolicity.ht ϑ ≤ C * J := by
    rw [← hϑ]
    have h1 := ht_sub_le (v a₁) (v a₂)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 := hv a₁
    have h4 := hv a₂
    rw [hC_def]
    linarith
  have hβ0 : ∀ f, evalRoot c x ϑ (𝒜.β f) ≠ 0 := by
    intro f h0
    have h1 := hβ f
    rw [h0, zero_div] at h1
    exact mul_ne_zero (pow_ne_zero _ (hgain0 f.1)) (pow_ne_zero _ (hv0 f.2)) h1.symm
  have hfin' : ∀ (w : FinitePlace F) i, w (evalRoot c x ϑ (𝒜.z (b' w) i) / evalAt c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (b' w) i]
    rcases i with i | o
    · exact hfin w i
    · exact value_le_one_of_max (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₁ w) (hy₁ w) o
  have hinf' :
      ∀ (w : InfinitePlace F) i, w (evalRoot c x ϑ (𝒜.z (a' w) i) / evalAt c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (a' w) i]
    rcases i with i | o
    · exact hinf w i
    · exact value_le_one_of_max (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₀ w) (hy₀ w) o
  obtain ⟨H, hH0, hdeg, hcoef, hev⟩ :=
    hconc F J c x ϑ a' b' hdisc hI hcρ hxC hϑC hD0 hW0 hβ0 hfin' hinf' horder'
  exact ⟨H, hH0, hdeg.trans hEG', fun α => (hcoef α).trans_eq (inv_mul_eq_div _ _), hev⟩

end AbcNumberFields.Relative
