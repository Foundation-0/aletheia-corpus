/- Reading edition
Uses bounded polynomial substitutions and naturality of box expressions to transfer
regularity and named ratio conditions from a field to a commutative ring.
-/

import P.Arithmetic.N.NamedPointAndTransferSpecificationsPart2
import P.Arithmetic.U.UniversalBoxPolynomialEstimatesPart2

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.One
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
variable {F : Type} [Field F]

namespace ChartClassValueTransfer

private theorem bounded_mono136 (hB : PolynomialBoundProperties) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem bounded_X (hB : PolynomialBoundProperties) {τ : Type} (i : τ) : Bounded2 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem bounded_one (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem bounded_zero (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem boxCoord_map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : GaussianRayData ι s s' r' S)
    (k : Incidence ι s s' r') : boxCoord (z.map f) k = f (boxCoord z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem universalBox_map_aeval_boxCoord {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : GaussianRayData ι s s' r' S) :
    (universalBox ι s s' r').map (aeval (R := ℤ) (boxCoord z)).toRingHom = z := by
  cases z
  simp [GaussianRayData.map, universalBox, boxCoord]

private theorem box_expressions_eval_universalBox (hN : CertificateMapCompatibility) {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ}
    (κ : GaussianRayAgreement σ s s' r) {R : Type} [CommRing R] (z : GaussianRayData (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.leadingMinor z i = aeval (boxCoord z) (κ.leadingMinor (universalBox (σ ⊕ Fin r) s s' r') i)) ∧
      κ.base_proof z = aeval (boxCoord z) (κ.base_proof (universalBox (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.systemVarData z i = Prod.map (aeval (boxCoord z)) (Prod.map (aeval (boxCoord z)) id)
        (κ.systemVarData (universalBox (σ ⊕ Fin r) s s' r') i)) ∧
      κ.coordinateProductMinorRatioTuple z D W l' = Prod.map (aeval (boxCoord z)) (Prod.map (aeval (boxCoord z)) id)
        (κ.coordinateProductMinorRatioTuple (universalBox (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (boxCoord z)).toRingHom (universalBox (σ ⊕ Fin r) s s' r')
  rw [universalBox_map_aeval_boxCoord] at h
  exact h

open scoped Classical in
def coordNamePoly {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : GaussianRayData ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : Incidence ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, boxCoord name k = some (nm p) then X (.inr h.choose) else 0

private theorem bounded_one_coordNamePoly (hB : PolynomialBoundProperties) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : GaussianRayData ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : Incidence ι s s' r') :
    Bounded2 1 (coordNamePoly (γ := γ) name nm k) := by
  unfold coordNamePoly
  split_ifs
  exacts [bounded_X hB _, bounded_zero hB 1]

private theorem aeval_coordNamePoly_eq_boxCoord {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ} (name : GaussianRayData ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (hNameInRange : ∀ k φ, boxCoord name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : Incidence ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (coordNamePoly name nm k) = boxCoord (name.map fun o => o.elim 0 u) k := by
  rw [boxCoord_map]
  unfold coordNamePoly
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : boxCoord name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := hNameInRange k φ hk
      exact absurd ⟨p, hk⟩ h

variable {BoxRow γ Ξ S : Type} [CommRing S]

private theorem aeval_aeval_of_eval_eq {R : Type} [CommRing R] (θ : BoxRow → MvPolynomial (γ ⊕ Ξ) ℤ) (y : γ ⊕ Ξ → R)
    (e : BoxRow → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial BoxRow ℤ) : aeval y (aeval θ P) = aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : PolynomialBoundProperties) {b G : ℕ} (hG : 2 * b + 2 ≤ G) {θ : BoxRow → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, Bounded2 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S} (hTransfer52 : BoundedVanishingTransfer G y w) {evalValues : BoxRow → F}
    {targetCoeffs : BoxRow → S} (hy : ∀ k, aeval y (θ k) = evalValues k) (hw : ∀ k, aeval w (θ k) = targetCoeffs k) {P Q : MvPolynomial BoxRow ℤ}
    (hP : Bounded2 b P) (hQ : Bounded2 b Q) (o : Option Ξ) (h : aeval evalValues Q * o.elim 1 (y ∘ .inr) = aeval evalValues P) :
    aeval targetCoeffs Q * o.elim 1 (w ∘ .inr) = aeval targetCoeffs P := by
  have hP' := (hB BoxRow (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB BoxRow (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : Bounded2 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [bounded_one hB 1, bounded_X hB _]
  have hE : Bounded2 G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q) (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (bounded_mono136 hB (Nat.le_succ _) hn)
    exact bounded_mono136 hB (by omega) hs
  have hEvalSpec : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : BoxRow → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) = aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aeval_aeval_of_eval_eq θ u e he, aeval_aeval_of_eval_eq θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := hTransfer52 _ hE (by rw [hEvalSpec y evalValues hy, h, sub_self])
  rwa [hEvalSpec w targetCoeffs hw, sub_eq_zero] at h0

private theorem matchesClassValue_transfer (hB : PolynomialBoundProperties) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : BoxRow → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, Bounded2 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S}
    (hTransfer52 : BoundedVanishingTransfer G y w) {evalValues : BoxRow → F} {targetCoeffs : BoxRow → S} (hy : ∀ k, aeval y (θ k) = evalValues k)
    (hw : ∀ k, aeval w (θ k) = targetCoeffs k) {Φ : Type} {q : Φ → F} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (hWitness : ∀ p, w (.inr p) = v (nm p)) (isReal2 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial BoxRow ℤ × MvPolynomial BoxRow ℤ × ℤ × ℤ) (h₁ : Bounded2 b Y.1) (h₂ : Bounded2 b Y.2.1)
    (h : RepresentsDifferenceQuotient q isReal2 μ (Prod.map (aeval evalValues) (Prod.map (aeval evalValues) id) Y)) :
    RepresentsDifferenceQuotient v isReal2 μ (Prod.map (aeval targetCoeffs) (Prod.map (aeval targetCoeffs) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval evalValues Y.1 = 0 := h
    have := transfer hB hG hθ hTransfer52 hy hw h₁ (bounded_zero hB b) none (by rw [map_zero, zero_mul, h'])
    show aeval targetCoeffs Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ hTransfer52 hy hw h₁ h₂ (some p)
      (by show aeval evalValues Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval targetCoeffs Y.2.1 * w (.inr p) = aeval targetCoeffs Y.1 at this
    rwa [hWitness, hp] at this

end ChartClassValueTransfer

open ChartClassValueTransfer in
theorem chart_class_value_transfer : ChartClassValueTransfer := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v hConstantCase2 hTransfer52 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := hConstantCase2.chartCondition f
  obtain ⟨hKronecker, hbase, hEntryBound, hAux⟩ := certificate_size_bounds hB σ s 𝓛.s r r' D W l' (𝒩.chart2 f) hs hl
  have hG : 2 * boxPolynomialSizeBound (card σ + r) W D l' + 2 ≤ transferPolynomialSizeBound (card σ + r) g W D l' := by
    unfold transferPolynomialSizeBound
    omega
  have hθ := bounded_one_coordNamePoly (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := aeval_coordNamePoly_eq_boxCoord 𝒩.name nm hConstantCase2.named c₀ q
  rw [hConstantCase2.names] at hy
  have hw := aeval_coordNamePoly_eq_boxCoord 𝒩.name nm hConstantCase2.named c v
  obtain ⟨hDeg4, hCard4, hHt4, hSpec2⟩ := box_expressions_eval_universalBox hN (𝒩.chart2 f) (normalizedColumnExchange 𝒩.ε x V A ν) D W l'
  obtain ⟨hDeg, hCard, hHt, hSpec⟩ := box_expressions_eval_universalBox hN (𝒩.chart2 f) z D W l'
  have unit : ∀ P, Bounded2 (boxPolynomialSizeBound (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (boxCoord (normalizedColumnExchange 𝒩.ε x V A ν)) P → IsUnit (aeval (boxCoord z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ hTransfer52 hy hw hP (bounded_one hB _) (some p) (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (hConstantCase2.chartValuesRepresented f).1
    rw [hCard]
    exact unit _ hbase p (hp.trans hCard4)
  · obtain ⟨p, hp⟩ := (hConstantCase2.chartValuesRepresented f).2 i
    rw [hDeg]
    exact unit _ (hKronecker i) p (hp.trans (hDeg4 i))
  · have h := (hConstantCase2.chartRelations f).1
    rw [hSpec2] at h
    rw [hSpec]
    exact matchesClassValue_transfer hB hG hθ hTransfer52 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl) (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (hConstantCase2.classes f).1) _ hAux.1 hAux.2 h
  · have h := (hConstantCase2.chartRelations f).2 i
    rw [hHt4] at h
    rw [hHt]
    exact matchesClassValue_transfer hB hG hθ hTransfer52 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl) (fun _ => rfl) _ _
      ((hConstantCase2.classes f).2 i) _ (hEntryBound i).1 (hEntryBound i).2 h

end ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
