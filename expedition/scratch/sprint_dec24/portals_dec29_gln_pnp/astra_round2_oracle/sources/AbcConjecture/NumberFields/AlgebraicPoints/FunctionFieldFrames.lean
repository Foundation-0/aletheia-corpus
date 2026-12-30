import AbcConjecture.NumberFields.AlgebraicPoints.PairStatements
import AbcConjecture.NumberFields.Vojta.Effective.Polynomials.PolynomialSize

noncomputable section
namespace AbcNumberFields.Points.FieldFrames
open AbcVojtaHyperbolicity NumberField Height MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open AbcNumberFields.V.Charts
open Fintype (card)

private lemma bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma bounded_one {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma bounded_X {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedLaws σ σ 0 0 0 0).2.2.1 i

private lemma bounded_rename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : Bounded g P) : Bounded g (rename f P) :=
  (boundedLaws σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private lemma bounded_pderiv {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ)
    (hP : Bounded g P) : Bounded (2 * g) (pderiv i P) :=
  (boundedLaws σ σ g g P 0).2.2.2.2.2.2.2.2.1 hP i

private lemma quotOfSize_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {e e' : ℕ}
    (h : e ≤ e') (hx : QuotOfSize e w x) : QuotOfSize e' w x := by
  obtain ⟨p, q, hp, hq, h0, he⟩ := hx
  exact ⟨p, q, bounded_mono h hp, bounded_mono h hq, h0, he⟩

private lemma quotOfSize_inv {τ K : Type} [Field K] {w : τ → K} {x : K} {e : ℕ}
    (hx : QuotOfSize e w x) (h0 : x ≠ 0) : QuotOfSize e w x⁻¹ := by
  obtain ⟨p, q, hp, hq, hq0, he⟩ := hx
  refine ⟨q, p, hq, hp, ?_, ?_⟩
  · rw [← he]
    exact mul_ne_zero hq0 h0
  · rw [← he, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private lemma quotOfSize_inv_aeval {τ K : Type} [Field K] (w : τ → K) {e : ℕ}
    {c : MvPolynomial τ ℤ} (hc : Bounded e c) (h0 : aeval w c ≠ 0) :
    QuotOfSize e w (aeval w c)⁻¹ :=
  ⟨1, c, bounded_one e, hc, h0, by rw [mul_inv_cancel₀ h0, map_one]⟩

private lemma quotOfSize_x (P : Pair) (b : Fin (P.M + 1)) : QuotOfSize 1 P.x (P.x b) :=
  ⟨X b, 1, bounded_X b, bounded_one 1, by simp, by simp⟩

private lemma val_of_mem {K F : Type} [Field K] [Field F] (z : Point K F) {y : K}
    (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [Point.val, h]

private lemma val_one {K F : Type} [Field K] [Field F] (z : Point K F) : z.val 1 = 1 := by
  rw [val_of_mem z (one_mem z.A)]
  exact map_one z.φ

private lemma val_zero {K F : Type} [Field K] [Field F] (z : Point K F) : z.val 0 = 0 := by
  rw [val_of_mem z (zero_mem z.A)]
  exact map_zero z.φ

private lemma val_mul {K F : Type} [Field K] [Field F] (z : Point K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_of_mem z (mul_mem hx hy), val_of_mem z hx, val_of_mem z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma val_sub {K F : Type} [Field K] [Field F] (z : Point K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [val_of_mem z (sub_mem hx hy), val_of_mem z hx, val_of_mem z hy]
  exact map_sub z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma val_inv {K F : Type} [Field K] [Field F] (z : Point K F) {y : K} (hy : y ∈ z.A)
    (hi : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := val_mul z hy hi
  rw [mul_inv_cancel₀ h0, val_one] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

private lemma val_sum {K F ι : Type} [Field K] [Field F] [Fintype ι] (z : Point K F) (f : ι → K)
    (hf : ∀ i, f i ∈ z.A) : z.val (∑ i, f i) = ∑ i, z.val (f i) := by
  rw [val_of_mem z (sum_mem fun i _ ↦ hf i)]
  have h : (⟨∑ i, f i, sum_mem fun i _ ↦ hf i⟩ : z.A) = ∑ i, ⟨f i, hf i⟩ := Subtype.ext (by simp)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (val_of_mem z (hf i)).symm

private lemma val_aeval {ι K F : Type} [Field K] [Field F] (z : Point K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set wA : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval wA P : K) = aeval w P := comp_aeval_apply wA z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval wA P) = aeval (fun l ↦ z.φ (wA l)) P :=
    comp_aeval_apply wA z.φ.toIntAlgHom P
  refine ⟨h1 ▸ (aeval wA P).2, ?_⟩
  rw [← h1, val_of_mem z (aeval wA P).2]
  exact h2.trans (congrArg (aeval · P) (funext fun l ↦ (val_of_mem z (hw l)).symm))

private lemma val_det {K F ι : Type} [Field K] [Field F] [Fintype ι] [DecidableEq ι]
    (z : Point K F) (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  set MA : Matrix ι ι z.A := Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have h1 : (MA.det : K) = M.det :=
    (RingHom.map_det z.A.subtype MA).trans (congrArg Matrix.det (Matrix.ext fun i j ↦ rfl))
  rw [← h1, val_of_mem z MA.det.2]
  refine (RingHom.map_det z.φ MA).trans ?_
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ (val_of_mem z (hM i j)).symm)

private lemma val_ne_zero {P : Pair} {e : ℕ} {F : Type} [Field F] {z : Point P.K F}
    (hz : QuotientsDefined e P z) {y : P.K} (hy : y ∈ z.A) (h0 : y ≠ 0)
    (hi : QuotOfSize e P.x y⁻¹) : z.val y ≠ 0 :=
  (val_inv z hy (hz _ hi) h0).1

private lemma derivation_aeval {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) =
        aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) =
        Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

private lemma derivation_quot {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p q : MvPolynomial ι ℤ) (u : K)
    (h : aeval Y q * u = aeval Y p) :
    aeval Y q * D u = ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) := by
  have e := congrArg D h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_aeval, derivation_aeval] at e
  have hR : ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) =
      ∑ l, aeval Y (pderiv l p) * D (Y l) - u * ∑ l, aeval Y (pderiv l q) * D (Y l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  linear_combination e - hR

private lemma logHeight₁_le {P : Pair} {F : Type} [Field F] [NumberField F] (z : Point P.K F)
    (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight fun i ↦ z.val (P.x i) := by
  have h : ![z.val (P.x b), 1] = (fun i ↦ z.val (P.x i)) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, val_one]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private lemma step_bounds {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (b : ℕ) :
    (b + 2) ^ 4 ≤ G b ∧ G b ≤ G' b := by
  obtain ⟨⟨-, hf⟩, h9⟩ := h
  have hfb : ∀ c, (c + 2) ^ 4 ≤ G c := fun c ↦ by
    refine le_trans ?_ (hf c)
    unfold fair
    have h4 : 4 ≤ (a + 10) ^ 2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc (c + 2) ^ 4 ≤ (a + c + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + c + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4
  have hid : id ≤ G := fun c ↦ by
    have h1 : c + 2 ≤ (c + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h2 := hfb c
    change c ≤ G c
    omega
  refine ⟨hfb b, le_trans ?_ (h9 b)⟩
  exact Function.monotone_iterate_of_id_le hid (show 1 ≤ 9 by norm_num) b

end AbcNumberFields.Points.FieldFrames

namespace AbcNumberFields.Points
open AbcVojtaHyperbolicity NumberField Height MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open AbcNumberFields.V.Charts
open AbcNumberFields.Points.FieldFrames
open Fintype (card)

theorem fieldFramesOf : FieldFramesOf := by
  classical
  intro E a G G' hS hC hQ g P T B _ u hP hD hB hu hJ F _ _ z hz
  obtain ⟨hR, hcalc⟩ := hC g P T hP
  obtain ⟨hder, hjac⟩ := hcalc hD
  have hGg := step_bounds hS g
  have h2g : 2 * (g + 1) ^ 2 ≤ G' g := by
    have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (g + 1) ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    nlinarith [hGg.1, hGg.2]
  have hgG : g ≤ G' g := by nlinarith
  have h1G : 1 ≤ G' g := by nlinarith
  have hGG : G g ≤ G' g := hGg.2
  have hM : P.M ≤ g := by have := hP.1; omega
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have hdef : ∀ {f : P.K} {e : ℕ}, e ≤ G' g → QuotOfSize e P.x f → f ∈ z.A :=
    fun he hf ↦ hz _ (quotOfSize_mono he hf)
  have hxA : ∀ b, P.x b ∈ z.A := fun b ↦ hdef h1G (quotOfSize_x P b)
  have hxg : ∀ l, QuotOfSize g P.x (P.x l) := fun l ↦ by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have hl : l = 0 := Fin.ext (by rw [Fin.val_zero]; have := l.2; omega)
      subst hl
      rw [P.x_zero]
      exact ⟨1, 1, bounded_one g, bounded_one g, by simp, by simp⟩
    · exact quotOfSize_mono h0 (quotOfSize_x P l)
  have hdxA : ∀ s l, P.der s (P.x l) ∈ z.A := fun s l ↦ hdef hGG (hder (P.x l) s (hxg l))
  have huA : ∀ β i, u β i ∈ z.A := fun β i ↦ hdef hgG (hu β i)
  have hduA : ∀ s β i, P.der s (u β i) ∈ z.A := fun s β i ↦ hdef hGG (hder _ s (hu β i))
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h ↦ hJ β (by
    rw [Pair.logJacobian]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h])
  have huiA : ∀ β i, (u β i)⁻¹ ∈ z.A := fun β i ↦ hdef hgG (quotOfSize_inv (hu β i) (hu0 β i))
  have hJv : ∀ β, z.val (P.logJacobian (u β)) ≠ 0 := fun β ↦
    val_ne_zero hz (hdef hGG (hjac (u β) (hu β))) (hJ β)
      (quotOfSize_mono hGG (quotOfSize_inv (hjac (u β) (hu β)) (hJ β)))
  have hPA : ∀ F : MvPolynomial (Fin (P.M + 1)) ℤ, aeval P.x F ∈ z.A := fun F ↦
    (val_aeval z P.x hxA F).1
  let Y : Fin P.n ⊕ Fin (P.M + 1) → P.K := Sum.elim (P.x ∘ T) P.x
  have hYA : ∀ l, Y l ∈ z.A := fun l ↦ by
    cases l with
    | inl t => exact hxA _
    | inr b => exact hxA _
  have hDYA : ∀ s l, P.der s (Y l) ∈ z.A := fun s l ↦ by
    cases l with
    | inl t => exact hdxA _ _
    | inr b => exact hdxA _ _
  have hvalY : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ,
      aeval (fun l ↦ z.val (Y l)) F = z.val (aeval Y F) := fun F ↦
    (val_aeval z Y hYA F).2.symm
  have hmemY : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ, aeval Y F ∈ z.A := fun F ↦
    (val_aeval z Y hYA F).1
  let ψ : Fin (P.M + 1) → Option (Fin P.n) → Fin P.n ⊕ Fin (P.M + 1) := fun b o ↦
    o.elim (.inr b) .inl
  have hψ : ∀ b, Function.Injective (ψ b) := by
    intro b o o' h
    cases o <;> cases o' <;> simp_all [ψ]
  have hYψ : ∀ b, Y ∘ ψ b = fun o ↦ o.elim (P.x b) (P.x ∘ T) := fun b ↦
    funext fun o ↦ by cases o <;> rfl
  choose R hRb hR0 hRd using hR
  let ρ : Fin (P.M + 1) → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun b ↦ rename (ψ b) (R b)
  have hρ0 : ∀ b, aeval Y (ρ b) = 0 := fun b ↦ by
    change aeval Y (rename (ψ b) (R b)) = 0
    rw [aeval_rename, hYψ]
    exact hR0 b
  have hdR : ∀ b, z.val (aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T))
      (pderiv none (R b))) ≠ 0 := by
    intro b
    have hw : (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) =
        P.x ∘ fun o ↦ o.elim b T := funext fun o ↦ by cases o <;> rfl
    have hev : aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) (pderiv none (R b)) =
        aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) := by
      rw [aeval_rename, hw]
    have hne : aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) ≠ 0 :=
      by rw [← hev]; exact hRd b
    rw [hev]
    refine val_ne_zero hz (hPA _) hne (quotOfSize_mono h2g (quotOfSize_inv_aeval P.x ?_ hne))
    exact bounded_rename _ (bounded_pderiv none (hRb b))
  choose num den hnum hden hden0 hnd using fun β i ↦ hu β i
  let p : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (num k.1 k.2)
  let q : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (den k.1 k.2)
  have hYp : ∀ k, aeval Y (p k) = aeval P.x (num k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have hYq : ∀ k, aeval Y (q k) = aeval P.x (den k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have hcard : card (Fin P.n ⊕ Fin (P.M + 1)) + card (B × Fin P.n) ≤ 2 * (g + 1) ^ 4 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : card B * P.n ≤ g ^ 3 * (g + 1) := Nat.mul_le_mul hB (by omega)
    have h2 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (g + 1) ^ 4 = (g + 1) ^ 3 * (g + 1) := by ring
    have h4 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hgg : g ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 4 (g + 1) (by omega)]
  have hρb : ∀ b, Bounded (2 ^ 2 ^ (2 * (g + 1) ^ 4)) (ρ b) := fun b ↦ by
    refine bounded_mono ?_ (bounded_rename _ (hRb b))
    have h1 : (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 2 (g + 1) (by omega)]
    have h2 : 2 * (g + 1) ^ 4 ≤ 2 ^ 2 * (g + 1) ^ 4 := by nlinarith
    have h3 : 2 * (g + 1) ^ 4 < 2 ^ (2 * (g + 1) ^ 4) := Nat.lt_two_pow_self
    have h4 : 2 ^ (2 * (g + 1) ^ 4) < 2 ^ 2 ^ (2 * (g + 1) ^ 4) :=
      Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self
    omega
  have hpq : ∀ k, Bounded (2 * (g + 1) ^ 4) (p k) ∧ Bounded (2 * (g + 1) ^ 4) (q k) := fun k ↦
    ⟨bounded_mono hgg (bounded_rename _ (hnum k.1 k.2)),
      bounded_mono hgg (bounded_rename _ (hden k.1 k.2))⟩
  have hq0 : ∀ k : B × Fin P.n, z.val (aeval P.x (den k.1 k.2)) ≠ 0 := fun k ↦
    val_ne_zero hz (hPA _) (hden0 k.1 k.2)
      (quotOfSize_mono hgG (quotOfSize_inv_aeval P.x (hden k.1 k.2) (hden0 k.1 k.2)))
  have htan : Tangent ρ (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.der s (Y l))) := by
    refine ⟨fun i ↦ ?_, ?_, fun s t ↦ ?_, fun s i ↦ ?_⟩
    · rw [hvalY, hρ0, val_zero]
    · have hdiag : (Matrix.of fun i j ↦ aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (ρ i))) =
          Matrix.diagonal fun i ↦ z.val (aeval (fun o : Option (Fin P.n) ↦
            o.elim (P.x i) (P.x ∘ T)) (pderiv none (R i))) := by
        ext i j
        rw [Matrix.of_apply, Matrix.diagonal_apply]
        split_ifs with h
        · subst h
          change aeval (fun l ↦ z.val (Y l)) (pderiv (ψ i none) (rename (ψ i) (R i))) = _
          rw [pderiv_rename (hψ i), hvalY, aeval_rename, hYψ]
        · have h' : Sum.inr j ∉ (rename (ψ i) (R i)).vars := fun hv ↦ by
            obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hv)
            cases o with
            | none => exact h (Sum.inr_injective ho)
            | some t => exact Sum.inl_ne_inr ho
          change aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (rename (ψ i) (R i))) = 0
          rw [pderiv_eq_zero_of_notMem_vars h', map_zero]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hdR i
    · change z.val (P.der s (P.x (T t))) = _
      rw [hD t s]
      by_cases h : s = t
      · subst h
        simp [val_one]
      · simp [h, Ne.symm h, val_zero]
    · have hch := derivation_aeval (P.der s) Y (ρ i)
      rw [hρ0, map_zero] at hch
      rw [← val_zero z, hch, val_sum z _ fun l ↦ mul_mem (hmemY _) (hDYA s l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [val_mul z (hmemY _) (hDYA s l), hvalY]
      exact mul_comm _ _
  have hquot : ∀ k, aeval (fun l ↦ z.val (Y l)) (q k) ≠ 0 ∧
      aeval (fun l ↦ z.val (Y l)) (q k) * z.val (u k.1 k.2) =
        aeval (fun l ↦ z.val (Y l)) (p k) := fun k ↦ by
    rw [hvalY, hvalY, hYq, hYp]
    refine ⟨hq0 k, ?_⟩
    rw [← val_mul z (hPA _) (huA _ _), hnd]
  have hder' : ∀ s k, aeval (fun l ↦ z.val (Y l)) (q k) * z.val (P.der s (u k.1 k.2)) =
      ∑ l, z.val (P.der s (Y l)) * (aeval (fun l ↦ z.val (Y l)) (pderiv l (p k)) -
        aeval (fun l ↦ z.val (Y l)) (pderiv l (q k)) * z.val (u k.1 k.2)) := fun s k ↦ by
    have key := derivation_quot (P.der s) Y (p k) (q k) (u k.1 k.2)
      (by rw [hYq, hYp]; exact hnd k.1 k.2)
    simp only [hvalY]
    rw [← val_mul z (hmemY _) (hduA _ _ _), key,
      val_sum z _ fun l ↦ mul_mem (hDYA s l) (sub_mem (hmemY _) (mul_mem (hmemY _) (huA _ _)))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [val_mul z (hDYA s l) (sub_mem (hmemY _) (mul_mem (hmemY _) (huA _ _))),
      val_sub z (hmemY _) (mul_mem (hmemY _) (huA _ _)), val_mul z (hmemY _) (huA _ _)]
  have hjacv : ∀ β, tangentJac (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
      (fun s k ↦ z.val (P.der s (u k.1 k.2))) (fun s ↦ (β, s)) = z.val (P.logJacobian (u β)) := by
    intro β
    change (Matrix.of fun s t ↦ z.val (P.der s (u β t)) / z.val (u β t)).det = _
    rw [Pair.logJacobian, val_det z _ fun i j ↦ ?_]
    · conv_rhs => rw [← Matrix.det_transpose]
      congr 1
      ext s t
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, val_mul z (hduA s β t) (huiA β t),
        (val_inv z (huA β t) (huiA β t) (hu0 β t)).2]
    · rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (hduA j β i) (huiA β i)
  rcases hQ (2 * (g + 1) ^ 4) (Fin P.n) (Fin (P.M + 1)) (B × Fin P.n) ρ p q hcard hρb hpq F
    (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.der s (Y l)))
    (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
    (fun s (k : B × Fin P.n) ↦ z.val (P.der s (u k.1 k.2))) htan hquot hder' with hex | hin
  · exact Or.inl hex
  · refine Or.inr fun a b ↦ ?_
    have h := hin (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) (fun w ↦ by rw [hjacv]; exact hJv _)
      (fun w ↦ by rw [hjacv]; exact hJv _)
    have hfs : frameSum (tangentJac (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
        (fun s k ↦ z.val (P.der s (u k.1 k.2)))) (fun I s ↦ z.val (u (I s).1 (I s).2))
        (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) =
        frameSum (fun β ↦ z.val (P.logJacobian (u β))) (fun β i ↦ z.val (u β i)) a b := by
      simp only [frameSum, hjacv]
    rw [← hfs]
    refine h.trans (add_le_add ?_ le_rfl)
    set H := logHeight fun i ↦ z.val (P.x i) with hHdef
    have hH0 : 0 ≤ H := logHeight_nonneg _
    have hYh : ∀ l, logHeight₁ (z.val (Y l)) ≤ H := fun l ↦ by
      cases l with
      | inl t => exact logHeight₁_le z _
      | inr b => exact logHeight₁_le z _
    have hsum : ∑ l, logHeight₁ (z.val (Y l)) ≤ ((P.n + (P.M + 1) : ℕ) : ℝ) * H := by
      calc ∑ l, logHeight₁ (z.val (Y l)) ≤ ∑ _l : Fin P.n ⊕ Fin (P.M + 1), H :=
            Finset.sum_le_sum fun l _ ↦ hYh l
        _ = _ := by simp [Fintype.card_sum]
    have hnat : (P.n + (P.M + 1)) * (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 + 1 := by
      have h1 : P.n + (P.M + 1) ≤ 2 * (g + 1) := by omega
      have h2 : (g + 1) ≤ (g + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (g + 1) ^ 4 = (g + 1) ^ 2 * (g + 1) ^ 2 := by ring
      nlinarith [Nat.mul_le_mul_right ((g + 1) ^ 2) h1]
    have hreal : ((P.n + (P.M + 1) : ℕ) : ℝ) * ((g : ℝ) + 1) ^ 2 ≤
        ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    have hg : (0 : ℝ) < ((g : ℝ) + 1) ^ 2 := by positivity
    have hgs : (0 : ℝ) < ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by positivity
    calc (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * ∑ l, logHeight₁ (z.val (Y l))
        ≤ (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * (((P.n + (P.M + 1) : ℕ) : ℝ) * H) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (1 / ((g : ℝ) + 1) ^ 2) * H := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hgs hg]
          nlinarith [mul_le_mul_of_nonneg_left hreal hH0]

end AbcNumberFields.Points
