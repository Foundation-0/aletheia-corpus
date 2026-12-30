import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.ProductFormula.Stages.LiftedRelations
import AbcConjecture.NumberFields.Vojta.RationalFunctions.Houses
import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.ExtendedPoint
import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.FormOfRelation
import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.EvaluationSpecialisation
import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.DenominatorZerothComponent
import AbcConjecture.NumberFields.Vojta.Effective.Bound.Lemmas

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds.StagesAtConstants
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.SharpDiscriminant.Rat UniformInequality
open AbcNumberFields.V.Rational (specialize Killable HasForm houseLaws)
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded Good)
open AbcNumberFields.V.EffectiveHeightInequalities.Gate (SpecializeBoundWith)
open AbcNumberFields.V.EffectiveHeightInequalities.Gate.StagesWithOfParts (DegreeMonomials)
open AbcNumberFields.Extra.Vojta.Stages (formOfRelation evalSpecialize denBarNeZero)
open AbcNumberFields.Extra.Vojta.Stages.ExtendedPoint (logHouse_one_eq_zero logHouse_natCast_eq logHouse_pow_le₄ logHouse_monomial_le logHouse_det_le)
open Fintype (card)
open AbcNumberFields.DegreeFree.Homog.Balance.Pick (logNorm_mul logNorm_le_logarithmic_house)
open AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds.LiftedRelations (liftedRel specialize_liftedRel bounded_liftedRel map_specialize
  logNorm_natCast coeff_zero_ne_zero_of_isUnit)

def AlgebraAt (G : ℕ → ℕ) (N n k a a' κ E c₀ : ℕ) : Prop :=
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (Witt p)) (num : β → MvPolynomial α (Witt p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : Extended α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → Killable p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : Extended α β μ → Witt p,
      KillsAt p n 3 k' x (extendedRel den num e E mon) (stagePlace u) (stageExponent a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def CalcAt (G : ℕ → ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), scaleLoss (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, lh ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (logNorm (z (u j)) / J)) → M ≠ 0 → logNorm M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* Witt p), IsUnit (σ M) ∧ k < p ∧
      KillsAt p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

theorem last_stage_le {c a' Γ s L J r₀ ε W g ι : ℝ} (hJ : 0 < J) (hs : s = (L - r₀ * J + ε) / J)
    (hε : ε ≤ r₀ * J / 2) (hsW : s ≤ W) (ha' : 0 ≤ a') (hΓ0 : 0 ≤ Γ) (hΓ : Γ = 2 * g * (c + a' * (W + 1) + 1))
    (hr₀ : r₀ * g = 1) (hι : ι ≤ 1) : c + (a' + Γ) * s + ι ≤ Γ * (L / J) := by
  have e1 : L / J = s + (r₀ * J - ε) / J := by rw [hs]; field_simp; ring
  have e2 : r₀ / 2 ≤ (r₀ * J - ε) / J := by rw [le_div_iff₀ hJ]; linarith
  have e3 : Γ * (r₀ / 2) = c + a' * (W + 1) + 1 := by rw [hΓ]; linear_combination (c + a' * (W + 1) + 1) * hr₀
  have e4 : a' * s ≤ a' * (W + 1) := mul_le_mul_of_nonneg_left (by linarith) ha'
  have e5 := mul_le_mul_of_nonneg_left e2 hΓ0
  have e6 : (a' + Γ) * s = a' * s + Γ * s := by ring
  rw [e1, mul_add]
  linarith

set_option maxHeartbeats 1600000 in
theorem hasForm_of_constants (laws : ScaleLossLaws) (cancel : CancelPlace) {G : ℕ → ℕ} (hG : Good G)
    (bound : SpecializeBoundWith G) (short : ShortMultiplesWith G)
    {γ α β σ : Type} [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g c₀ W Γ k' B : ℕ) (r₀ ρ ρ' : ℝ)
    [DecidableEq (DegreeMonomials σ κ)] (hn : 0 < n) (hg : 1 ≤ g) (hden : Bounded g den)
    (hnum : ∀ l, Bounded g (num l)) (hE : E ≤ g) (hκ : κ ≤ g) (hc₀ : AlgebraAt G g n k a a' κ E c₀)
    (hW : W = κ * k + G (card (DegreeMonomials σ κ)) + 2) (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hk' : G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G (card (DegreeMonomials σ κ)) + k + G g * (k + 1) +
      card (DegreeMonomials σ κ) * (W + G (card (DegreeMonomials σ κ))) + (card (DegreeMonomials σ κ)).factorial +
      (g * g + g + 4)) ≤ k')
    (hρ' : CalcAt G (Extended α β (DegreeMonomials σ κ)) (β ⊕ Unit ⊕ DegreeMonomials σ κ × DegreeMonomials σ κ)
      n 3 k' ρ')
    (hB1 : 1 ≤ B) (hBig : G (card (Extended α β (DegreeMonomials σ κ)) +
      card (β ⊕ Unit ⊕ DegreeMonomials σ κ × DegreeMonomials σ κ) + n + 3 + k') ≤ B)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρcs : ρ * (2 * g * (G (card (DegreeMonomials σ κ)) + 1)) ≤ 1)
    (hρh : ρ * G (g * g + g + 4) ≤ ρ') (hρρ' : ρ ≤ ρ') (hr₀ : r₀ * g = 1) :
    ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      SystemPoint den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm (z (.inl u)) →
      (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* Witt p), k < p → IsUnit (s M) →
        denBar p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        Killable p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
      HasForm κ (r₀ * J) fun i => z (.inl (e i)) := by
  intro F _ _ J γ' c z τ M hP hγ' norms_le_uniformBound hkill
  by_contra hno
  set μ := DegreeMonomials σ κ with hμ
  set cs := G (card μ) with hcs
  set m := card μ with hm
  have hl := houseLaws F
  obtain ⟨hfE, hSL⟩ := laws F
  have hfE1 : 1 ≤ fieldError F := hfE ▸ (hSL 1).1
  have hfEρ : fieldError F ≤ ρ * J := by rw [← hfE]; exact ((hSL 1).2.2 B hB1).trans hP.loss
  have hJ0 : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have hρJJ : ρ * J ≤ J := mul_le_of_le_one_left hJ0.le hρ1
  have hρJ1 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hfEJ : fieldError F ≤ J := by linarith
  have hr₀eq : r₀ = 1 / g := (eq_div_iff (by positivity)).2 hr₀
  have hr₀0 : 0 < r₀ := by rw [hr₀eq]; positivity
  have hr₀1 : r₀ ≤ 1 := by rw [hr₀eq, div_le_one (by positivity)]; exact_mod_cast hg
  have hlh0 : ∀ x : 𝓞 F, 0 ≤ lh x := fun x => (hl.2 x 0).2.2.2.1
  have hz : ∀ l, lh (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 hJ0.le)
  have hτ0 : ∀ l, 0 ≤ τ l := fun l => (mul_nonneg_iff_of_pos_right hJ0).1 ((hlh0 _).trans (hP.size l).1)
  have hGb := hG.add_two_le (g + n + k + a + a' + κ + E + Γ)
  have hkk' : k ≤ k' := by omega
  have hak' : a ≤ k' := by omega
  have hΓk' : Γ ≤ k' := by omega
  have hhk' : g * g + g + 4 ≤ k' := by omega
  have hK1 : ((c₀ * k + 4 + E * (G g * (k + 1)) : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show _ ≤ k' by omega)
  have hK2 : ((2 * W + cs : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show _ ≤ k' by omega)
  have hK4 : ((k + G g * (k + 1) + m * (W + cs) + m.factorial : ℕ) : ℝ) ≤ k' := by
    exact_mod_cast (show _ ≤ k' by omega)
  push_cast at hK1 hK2 hK4
  have hk'1 : (1 : ℝ) ≤ k' := by exact_mod_cast (show 1 ≤ k' by omega)
  have hinv : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk'1
  have hWR : (W : ℝ) = κ * k + cs + 2 := by rw [hW]; push_cast; ring
  have hΓR : (Γ : ℝ) = 2 * g * (c₀ * k + a' * (W + 1) + 1) := by rw [hΓ]; push_cast; ring
  set y : μ → 𝓞 F := fun i => (i.1).prod fun j m => z (.inl (e j)) ^ m with hydef
  have hy : ∀ i, lh (y i) ≤ κ * k * J := fun i => by
    have h := logHouse_monomial_le houseLaws i.1 (fun j => z (.inl (e j))) (B := k * J) fun j => hz _
    rw [i.2, ← mul_assoc] at h
    exact h
  have hrel : ∀ cc : μ → 𝓞 F, (∀ i, lh (cc i) ≤ r₀ * J) → ∑ i, cc i * y i = 0 → cc = 0 := by
    intro cc hcc hsum
    by_contra hne
    exact hno (formOfRelation σ μ κ Subtype.val Subtype.val_injective (fun b => b.2) F (fun j => z (.inl (e j)))
      (r₀ * J) cc (by positivity) hcc hne hsum)
  obtain ⟨C, hCle, hC⟩ := short μ
  have hcs0 : (0 : ℝ) ≤ cs := Nat.cast_nonneg _
  have hfE0 : 0 ≤ fieldError F := by linarith
  have hCfE : C * fieldError F ≤ cs * fieldError F := mul_le_mul_of_nonneg_right hCle hfE0
  have hcsρ : (cs : ℝ) * ρ ≤ r₀ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hρcs hr₀0.le
    have h2 : r₀ * (ρ * (2 * g * ((cs : ℝ) + 1))) = 2 * ((cs : ℝ) * ρ) + 2 * ρ := by
      linear_combination (2 * ρ * (cs + 1)) * hr₀
    linarith only [h1, h2, hρ]
  have hcsfE : (cs : ℝ) * fieldError F ≤ r₀ * J / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hfEρ hcs0
    have h2 := mul_le_mul_of_nonneg_right hcsρ hJ0.le
    have h3 : (cs : ℝ) * (ρ * J) = cs * ρ * J := by ring
    have h4 : r₀ / 2 * J = r₀ * J / 2 := by ring
    linarith only [h1, h2, h3, h4]
  have hr₀J0 : 0 ≤ r₀ * J := by positivity
  set Xw : ℝ := r₀ * J + κ * k * J + cs * fieldError F with hXw
  have hXw0 : 0 ≤ Xw := by
    have : (0 : ℝ) ≤ κ * k * J := by positivity
    have : 0 ≤ (cs : ℝ) * fieldError F := mul_nonneg hcs0 hfE0
    linarith
  set w : ℕ := ⌈Real.exp Xw⌉₊ with hwdef
  have hexp1 : 1 ≤ Real.exp Xw := Real.one_le_exp hXw0
  have hwge : Real.exp Xw ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast hexp1.trans hwge
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw1
  have hlogw_ge : Xw ≤ Real.log w := (Real.log_exp Xw).symm.le.trans (Real.log_le_log (Real.exp_pos _) hwge)
  have hlogw_le : Real.log w ≤ Xw + 1 := by
    have hwlt : (w : ℝ) < Real.exp Xw + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (Xw + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos Xw).le
      linarith
    exact (Real.log_le_log hwpos h2).trans (Real.log_exp _).le
  have hcsJ : (cs : ℝ) * fieldError F ≤ cs * J := mul_le_mul_of_nonneg_left hfEJ hcs0
  have hr₀J : r₀ * J ≤ J := mul_le_of_le_one_left hJ0.le hr₀1
  have hlogW : Real.log w ≤ W * J := by
    have h : (W : ℝ) * J = κ * k * J + cs * J + 2 * J := by rw [hWR]; ring
    linarith only [hlogw_le, hXw, hr₀J, hcsJ, hJ1, h]
  have hlhw : lh (w : 𝓞 F) = Real.log w := by
    have h := logHouse_natCast_eq (F := F) houseLaws w
    rw [h]
    unfold AbcNumberFields.lp
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, hdet, hb⟩ := hC F y w (r₀ * J) (κ * k * J) hr₀J0 hy (by linarith) hrel
  set mm : μ → μ → 𝓞 F := fun b i => t b * y i + (w : 𝓞 F) * v b i with hmmdef
  have hmm : ∀ b i, lh (mm b i) ≤ Real.log w - r₀ * J + cs * fieldError F := fun b i => by
    linarith [(hb b i).1]
  have hmmW : ∀ b i, lh (mm b i) ≤ (W + cs) * J := fun b i => by
    have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
    linarith only [hmm b i, hlogW, hcsJ, hr₀J0, h]
  have htW : ∀ b, lh (t b) ≤ 2 * W * J := fun b => by linarith [(hb b b).2.1]
  have hvW : ∀ b i, lh (v b i) ≤ 2 * W * J := fun b i => by linarith [(hb b i).2.2]
  set D := evalAt c (z ∘ Sum.inl) den with hDdef
  have hkJ0 : (0 : ℝ) ≤ k * J := by positivity
  have hJk : J ≤ (k + 1) * J := by linarith only [hkJ0, show ((k : ℝ) + 1) * J = k * J + J by ring]
  have hkJ : (1 : ℝ) ≤ (k + 1) * J := hJ1.trans hJk
  have hDle : lh D ≤ G g * ((k + 1) * J) :=
    ((bound γ α den g hden).2 F c ((k + 1) * J) hkJ (fun j => (hP.small j).trans (hρJJ.trans hJk))).2
      (z ∘ Sum.inl) fun l => (hz (.inl l)).trans (by linarith only [hJ0, show ((k : ℝ) + 1) * J = k * J + J by ring])
  have hc₀kJ : (0 : ℝ) ≤ c₀ * k * J := by positivity
  have hXe : ((c₀ : ℝ) * k + 2) * J = c₀ * k * J + 2 * J := by ring
  have hE0 : 2 * fieldError F ≤ (c₀ * k + 2) * J := by linarith only [hfEJ, hc₀kJ, hXe]
  obtain ⟨a0, ha0, hU⟩ := cancel F (D ^ E) ((c₀ * k + 2) * J) (pow_ne_zero E hP.den_ne) hE0
  set U := 1 + a0 * D ^ E with hUdef
  have hUle : lh U ≤ (c₀ * k + 4 + E * (G g * (k + 1))) * J := by
    have h1 := (hl.2 1 (a0 * D ^ E)).2.1
    rw [logHouse_one_eq_zero houseLaws, max_eq_right (hlh0 _)] at h1
    have h2 := (hl.2 a0 (D ^ E)).1
    have h3 := (logHouse_pow_le₄ houseLaws D E).trans (mul_le_mul_of_nonneg_left hDle (Nat.cast_nonneg E))
    have h4 : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
        c₀ * k * J + 2 * J + E * (G g * ((k + 1) * J)) + 2 * J := by ring
    linarith only [h1, h2, h3, h4, ha0, hJ1, hXe]
  have hUnorm : (c₀ * k + 1) * J ≤ logNorm U := by
    have h : ((c₀ : ℝ) * k + 1) * J = c₀ * k * J + J := by ring
    linarith only [hU, hXe, h, hJ1]
  set x : Extended α β μ → 𝓞 F := Sum.elim z (Sum.elim ![a0, U, (w : 𝓞 F)]
    (Sum.elim t fun q => if q.2.2 then mm q.1 q.2.1 else v q.1 q.2.1)) with hxdef
  have hWJ : (W : ℝ) * J ≤ 2 * W * J := by
    have : (0 : ℝ) ≤ W * J := by positivity
    linarith
  have hK2J := mul_le_mul_of_nonneg_right hK2 hJ0.le
  have hxle : ∀ l, lh (x (.inr l)) ≤ k' * J := by
    have hK1J := mul_le_mul_of_nonneg_right hK1 hJ0.le
    have h2W : (2 * (W : ℝ) + cs) * J = 2 * W * J + cs * J := by ring
    have hcsJ0 : (0 : ℝ) ≤ cs * J := by positivity
    rintro (i | b | ⟨b, i, _ | _⟩)
    · fin_cases i
      · show lh a0 ≤ k' * J
        have h : ((c₀ : ℝ) * k + 4 + E * (G g * (k + 1))) * J =
            c₀ * k * J + 2 * J + (2 * J + E * (G g * (k + 1)) * J) := by ring
        have : (0 : ℝ) ≤ E * (G g * (k + 1)) * J := by positivity
        linarith only [ha0, hXe, h, hK1J, hJ1, this]
      · exact hUle.trans hK1J
      · show lh (w : 𝓞 F) ≤ k' * J
        rw [hlhw]
        linarith only [hlogW, hWJ, hK2J, h2W, hcsJ0]
    · show lh (t b) ≤ k' * J
      linarith only [htW b, hK2J, h2W, hcsJ0]
    · show lh (v b i) ≤ k' * J
      linarith only [hvW b i, hK2J, h2W, hcsJ0]
    · show lh (mm b i) ≤ k' * J
      have h : ((W : ℝ) + cs) * J = W * J + cs * J := by ring
      linarith only [hmmW b i, hK2J, h2W, h, hWJ]
  set τx : Extended α β μ → ℝ := Sum.elim τ fun l => lh (x (.inr l)) / J with hτxdef
  have hsizes : ∀ l, lh (x l) ≤ τx l * J ∧ τx l ≤ k' := by
    rintro (l | l)
    · exact ⟨(hP.size l).1, (hP.size l).2.trans (by exact_mod_cast hkk')⟩
    · exact ⟨(div_mul_cancel₀ _ hJ0.ne').symm.le, (div_le_iff₀ hJ0).2 (hxle l)⟩
  set rels : β ⊕ Unit ⊕ μ × μ → MvPolynomial (Extended α β μ) (𝓞 F) :=
    fun q => specialize c (liftedRel den num e E (Subtype.val : μ → σ →₀ ℕ) q) with hrelsdef
  have hev : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = evalAt c (z ∘ Sum.inl) f := fun f =>
    evalSpecialize γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have hrelsP : ∀ q, (rels q).totalDegree ≤ k' ∧ (∀ a, lh ((rels q).coeff a) ≤ ρ' * J) ∧ eval x (rels q) = 0 := by
    intro q
    have hbq := bound γ (Extended α β μ) (liftedRel den num e E Subtype.val q) (g * g + g + 4)
      (bounded_liftedRel den num e E Subtype.val hg hden hnum hE (fun i => i.2.trans_le hκ) q)
    refine ⟨(hbq.1 _ c).trans hhk', fun a => ((hbq.2 F c (ρ * J) hρJ1 hP.small).1 a).trans ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right hρh hJ0.le
      have h2 : ((G (g * g + g + 4) : ℕ) : ℝ) * (ρ * J) = ρ * G (g * g + g + 4) * J := by ring
      linarith only [h1, h2]
    · show eval x (specialize c (liftedRel den num e E Subtype.val q)) = 0
      rw [specialize_liftedRel]
      rcases q with l | _ | ⟨b, i⟩
      · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
          rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
        rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
        show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl) (specialize c (num l)) = 0
        rw [hev, hev, hP.rel l, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 1)) - (1 + X (Sum.inr (Sum.inl 0)) *
          rename (Sum.inl ∘ Sum.inl) (specialize c den) ^ E)) = 0
        rw [map_sub, map_add, map_one, map_mul, map_pow, eval_X, eval_X, eval_rename]
        show U - (1 + a0 * eval (z ∘ Sum.inl) (specialize c den) ^ E) = 0
        rw [hev]
        exact sub_self _
      · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X (Sum.inr (Sum.inr (Sum.inl b))) *
          rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (Subtype.val i) 1) + X (Sum.inr (Sum.inl 2)) *
            X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
        rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename, eval_monomial, one_mul]
        exact sub_self (mm b i)
  set sm : ℝ := (Real.log w - r₀ * J + cs * fieldError F) / J with hsmdef
  have hsm0 : 0 ≤ sm := by
    have h1 : (0 : ℝ) ≤ κ * k * J := by positivity
    have h2 : 0 ≤ (cs : ℝ) * fieldError F := mul_nonneg hcs0 hfE0
    exact div_nonneg (by linarith only [hlogw_ge, hXw, h1, h2]) hJ0.le
  have hsmW : sm ≤ W := by
    rw [hsmdef, div_le_iff₀ hJ0]
    linarith only [hlogW, hcsfE, hr₀J0]
  set γs : ℕ → ℝ := fun j => match j with
    | 0 => c₀ * k
    | 1 => γ'
    | _ => c₀ * k + (a' + Γ) * sm with hγsdef
  have hstages : ∀ j < 3, stageExponent a Γ j ≤ k' ∧ 0 ≤ γs j ∧
      γs j + 1 / k' ≤ stageExponent a Γ j * (logNorm (x (stagePlace u j)) / J) := by
    intro j hj
    interval_cases j
    · refine ⟨show 1 ≤ k' by omega, show (0 : ℝ) ≤ c₀ * k by positivity, ?_⟩
      show (c₀ * k : ℝ) + 1 / k' ≤ ((1 : ℕ) : ℝ) * (logNorm U / J)
      rw [Nat.cast_one, one_mul, le_div_iff₀ hJ0]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv ((c₀ : ℝ) * k)) hJ0.le
      linarith only [this, hUnorm]
    · refine ⟨hak', hγ', ?_⟩
      show γ' + 1 / k' ≤ (a : ℝ) * (logNorm (z (.inl u)) / J)
      rw [← mul_div_assoc, le_div_iff₀ hJ0]
      have := mul_le_mul_of_nonneg_right (add_le_add_left hinv γ') hJ0.le
      linarith only [this, norms_le_uniformBound]
    · refine ⟨hΓk', show (0 : ℝ) ≤ c₀ * k + (a' + Γ) * sm by positivity, ?_⟩
      show (c₀ * k : ℝ) + (a' + Γ) * sm + 1 / k' ≤ (Γ : ℝ) * (logNorm (w : 𝓞 F) / J)
      rw [logNorm_natCast w hw1]
      exact last_stage_le hJ0 hsmdef hcsfE hsmW (Nat.cast_nonneg _) (Nat.cast_nonneg _) hΓR hr₀ hinv
  have hM0 : M * D * (Matrix.of mm).det ≠ 0 := mul_ne_zero (mul_ne_zero hP.modulus.1 hP.den_ne) hdet
  have hMle : logNorm (M * D * (Matrix.of mm).det) ≤ k' * J := by
    rw [logNorm_mul (mul_ne_zero hP.modulus.1 hP.den_ne) hdet, logNorm_mul hP.modulus.1 hP.den_ne]
    have h1 := hP.modulus.2
    have h2 := (logNorm_le_logarithmic_house D).trans hDle
    have h3 := (logNorm_le_logarithmic_house _).trans (logHouse_det_le houseLaws (Matrix.of mm) (B := (W + cs) * J) (by positivity)
      fun b j => hmmW b j)
    have h4 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h5 := mul_le_mul_of_nonneg_right hK4 hJ0.le
    have h6 : ((k : ℝ) + G g * (k + 1) + m * (W + cs) + m.factorial) * J =
        k * J + G g * ((k + 1) * J) + m * ((W + cs) * J) + m.factorial * J := by ring
    linarith only [h1, h2, h3, h4, h5, h6]
  have hloss : scaleLoss (G (card (Extended α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k')) F ≤ ρ' * J :=
    ((hSL _).2.2 B hBig).trans (hP.loss.trans (mul_le_mul_of_nonneg_right hρρ' hJ0.le))
  obtain ⟨p, hp, σ', hunit, hkp, hkills⟩ := hρ' F J x rels (stagePlace u) (stageExponent a Γ) τx γs
    (M * D * (Matrix.of mm).det) hloss hsizes hrelsP hstages hM0 hMle
  have hDd : IsUnit (σ' (D * (Matrix.of mm).det)) := isUnit_of_dvd_unit (map_dvd σ' ⟨M, by ring⟩) hunit
  have hDu : IsUnit (σ' D) := isUnit_of_dvd_unit (map_dvd σ' (dvd_mul_right D _)) hDd
  have hMu : IsUnit (σ' M) := isUnit_of_dvd_unit (map_dvd σ' ⟨D * (Matrix.of mm).det, by ring⟩) hunit
  have hevσ : eval (σ' ∘ (z ∘ Sum.inl)) (specialize (σ' ∘ c) den) = σ' D :=
    evalSpecialize γ α _ _ σ' c (z ∘ Sum.inl) den
  have hdenbar := denBarNeZero p _ n α β (specialize (σ' ∘ c) den) (σ' ∘ (z ∘ Sum.inl)) hn
    (by rw [hevσ]; exact coeff_zero_ne_zero_of_isUnit hDu)
  have hK := hkill p σ' (lt_of_le_of_lt hkk' hkp) hMu hdenbar
  have hrelmap : (fun q => MvPolynomial.map σ' (rels q)) =
      extendedRel (specialize (σ' ∘ c) den) (fun l => specialize (σ' ∘ c) (num l)) e E Subtype.val :=
    funext fun q => by
      show MvPolynomial.map σ' (specialize c (liftedRel den num e E Subtype.val q)) = _
      rw [map_specialize, specialize_liftedRel]
  rw [hrelmap] at hkills
  have hτx0 : ∀ l, 0 ≤ τx l := by
    rintro (l | l)
    · exact hτ0 l
    · exact div_nonneg (hlh0 _) hJ0.le
  have hτm : ∀ b i, τx (.inr (.inr (.inr (b, i, true)))) ≤ sm := fun b i =>
    div_le_div_of_nonneg_right (hmm b i) hJ0.le
  have hzero := hc₀ Γ k' (by omega) p α β σ μ (specialize (σ' ∘ c) den) (fun l => specialize (σ' ∘ c) (num l))
    e u Subtype.val τx γ' k sm γs ((bound γ α den g hden).1 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) hτx0 (fun l => (hP.size l).2) hτm hK le_rfl le_rfl le_rfl (fun l => σ' (x l)) hkills
  have hdetσ : (Matrix.of fun b j => σ' (x (.inr (.inr (.inr (b, j, true)))))).det = σ' (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have hevx : eval (fun l => σ' (x (.inl (.inl l)))) (specialize (σ' ∘ c) den) = σ' D := hevσ
  rw [hevx, hdetσ, ← map_mul] at hzero
  exact coeff_zero_ne_zero_of_isUnit hDd hzero

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds.StagesAtConstants
