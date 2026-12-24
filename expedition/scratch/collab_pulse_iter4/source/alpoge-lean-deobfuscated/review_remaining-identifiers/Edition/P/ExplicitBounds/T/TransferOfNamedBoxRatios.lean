/- Reading edition
Represents named box coordinates by variables or zero and transfers bounded polynomial
ratio identities using evaluation on the universal box.
-/

import P.ExplicitBounds.N.NamedPointHypotheses
import P.ExplicitBounds.U.UniversalBoxPolynomialBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ArithmeticCore MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ProjectiveEstimates.LevelBounds
open Fintype (card)

namespace BoxRatioTransfer

private theorem bounded_mono6 (hB : PolynomialBoundProperties) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem bounded_X (hB : PolynomialBoundProperties) {τ : Type} (i : τ) :
    Bounded2 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem bounded_one (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) :
    Bounded2 g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem bounded_zero (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) :
    Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem transferDataCoords_map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : ColumnExchange ι s s' r' S)
    (k : TransferVars ι s s' r') : transferDataCoords (z.map f) k = f (transferDataCoords z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem universal_box_map_aeval {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : ColumnExchange ι s s' r' S) :
    (universalTransferData ι s s' r').map (aeval (R := ℤ) (transferDataCoords z)).toRingHom = z := by
  cases z
  simp [ColumnExchange.map, universalTransferData, transferDataCoords]

private theorem box_expressions_eq_universal_eval (hN : BoxExpressionNaturality) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : GaussianRayAgreement σ s s' r) {R : Type} [CommRing R] (z : ColumnExchange (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.leadCoordinate z i = aeval (transferDataCoords z) (κ.leadCoordinate (universalTransferData (σ ⊕ Fin r) s s' r') i)) ∧
      κ.base_proof z = aeval (transferDataCoords z) (κ.base_proof (universalTransferData (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.chartCoordinate z i = Prod.map (aeval (transferDataCoords z)) (Prod.map (aeval (transferDataCoords z)) id)
        (κ.chartCoordinate (universalTransferData (σ ⊕ Fin r) s s' r') i)) ∧
      κ.scaledQuotientTuple z D W l' = Prod.map (aeval (transferDataCoords z)) (Prod.map (aeval (transferDataCoords z)) id)
        (κ.scaledQuotientTuple (universalTransferData (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (transferDataCoords z)).toRingHom
      (universalTransferData (σ ⊕ Fin r) s s' r')
  rw [universal_box_map_aeval] at h
  exact h

open scoped Classical in
def namedCoordPolynomial {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : ColumnExchange ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : TransferVars ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, transferDataCoords name k = some (nm p) then X (.inr h.choose) else 0

private theorem bounded_named_coord_polynomial (hB : PolynomialBoundProperties) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : ColumnExchange ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : TransferVars ι s s' r') :
    Bounded2 1 (namedCoordPolynomial (γ := γ) name nm k) := by
  unfold namedCoordPolynomial
  split_ifs
  exacts [bounded_X hB _, bounded_zero hB 1]

private theorem aeval_named_coord_polynomial {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : ColumnExchange ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (hNameInRange : ∀ k φ, transferDataCoords name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : TransferVars ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (namedCoordPolynomial name nm k) = transferDataCoords (name.map fun o => o.elim 0 u) k := by
  rw [transferDataCoords_map]
  unfold namedCoordPolynomial
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : transferDataCoords name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := hNameInRange k φ hk
      exact absurd ⟨p, hk⟩ h

variable {coeffIndex2 γ Ξ S : Type} [CommRing S]

private theorem aeval_aeval_eq_aeval {R : Type} [CommRing R] (θ : coeffIndex2 → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : coeffIndex2 → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial coeffIndex2 ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : PolynomialBoundProperties) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : coeffIndex2 → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, Bounded2 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S} (hCompatible4 : PreservesBoundedRelations G y w)
    {evalValues : coeffIndex2 → ℚ}
    {evalValues2 : coeffIndex2 → S} (hy : ∀ k, aeval y (θ k) = evalValues k) (hw : ∀ k, aeval w (θ k) = evalValues2 k)
    {P Q : MvPolynomial coeffIndex2 ℤ}
    (hP : Bounded2 b P) (hQ : Bounded2 b Q) (o : Option Ξ)
    (h : aeval evalValues Q * o.elim 1 (y ∘ .inr) = aeval evalValues P) :
    aeval evalValues2 Q * o.elim 1 (w ∘ .inr) = aeval evalValues2 P := by
  have hP' := (hB coeffIndex2 (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB coeffIndex2 (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : Bounded2 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [bounded_one hB 1, bounded_X hB _]
  have hE : Bounded2 G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (bounded_mono6 hB (Nat.le_succ _) hn)
    exact bounded_mono6 hB (by omega) hs
  have hEvalSpec : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : coeffIndex2 → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aeval_aeval_eq_aeval θ u e he, aeval_aeval_eq_aeval θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := hCompatible4 _ hE (by rw [hEvalSpec y evalValues hy, h, sub_self])
  rwa [hEvalSpec w evalValues2 hw, sub_eq_zero] at h0

private theorem transfer_named_ratio_condition (hB : PolynomialBoundProperties) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : coeffIndex2 → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, Bounded2 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S}
    (hCompatible4 : PreservesBoundedRelations G y w) {evalValues : coeffIndex2 → ℚ} {evalValues2 : coeffIndex2 →
        S} (hy : ∀ k, aeval y (θ k) = evalValues k)
    (hw : ∀ k, aeval w (θ k) = evalValues2 k) {Φ : Type} {q : Φ → ℚ} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (hWitness : ∀ p, w (.inr p) = v (nm p)) (isReal2 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial coeffIndex2 ℤ × MvPolynomial coeffIndex2 ℤ × ℤ × ℤ) (h₁ : Bounded2 b Y.1) (h₂ : Bounded2 b Y.2.1)
    (h : matchesClassValue q isReal2 μ (Prod.map (aeval evalValues) (Prod.map (aeval evalValues) id) Y)) :
    matchesClassValue v isReal2 μ (Prod.map (aeval evalValues2) (Prod.map (aeval evalValues2) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval evalValues Y.1 = 0 := h
    have := transfer hB hG hθ hCompatible4 hy hw h₁ (bounded_zero hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval evalValues2 Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ hCompatible4 hy hw h₁ h₂ (some p)
      (by show aeval evalValues Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval evalValues2 Y.2.1 * w (.inr p) = aeval evalValues2 Y.1 at this
    rwa [hWitness, hp] at this

end BoxRatioTransfer

open BoxRatioTransfer in
theorem transfer_box_ratio_conditions : BoxRatioTransfer := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v hValueSpec hCompatible4 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := hValueSpec.chartCondition f
  obtain ⟨hKronecker, hbase, hEntryBound, hAux⟩ := universal_box_polynomial_bounds hB σ s 𝓛.s r r' D W l' (𝒩.chart2 f) hs hl
  have hG : 2 * auxDegreeBound2 (card σ + r) W D l' + 2 ≤ combinedDegreeBound3 (card σ + r) g W D l' := by
    unfold combinedDegreeBound3
    omega
  have hθ := bounded_named_coord_polynomial (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := aeval_named_coord_polynomial 𝒩.name nm hValueSpec.named 𝓛.c q
  rw [hValueSpec.names] at hy
  have hw := aeval_named_coord_polynomial 𝒩.name nm hValueSpec.named c v
  obtain ⟨hDeg4, hCard4, hHt4, hSpec2⟩ := box_expressions_eq_universal_eval hN (𝒩.chart2 f) (normalizedColumns 𝒩.ε x V A ν) D W l'
  obtain ⟨hDeg, hCard, hHt, hSpec⟩ := box_expressions_eq_universal_eval hN (𝒩.chart2 f) z D W l'
  have unit : ∀ P, Bounded2 (auxDegreeBound2 (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (transferDataCoords (normalizedColumns 𝒩.ε x V A ν)) P → IsUnit (aeval (transferDataCoords z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ hCompatible4 hy hw hP (bounded_one hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (hValueSpec.chartValuesRepresented f).1
    rw [hCard]
    exact unit _ hbase p (hp.trans hCard4)
  · obtain ⟨p, hp⟩ := (hValueSpec.chartValuesRepresented f).2 i
    rw [hDeg]
    exact unit _ (hKronecker i) p (hp.trans (hDeg4 i))
  · have h := (hValueSpec.chartRelations f).1
    rw [hSpec2] at h
    rw [hSpec]
    exact transfer_named_ratio_condition hB hG hθ hCompatible4 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (hValueSpec.classes f).1) _ hAux.1 hAux.2 h
  · have h := (hValueSpec.chartRelations f).2 i
    rw [hHt4] at h
    rw [hHt]
    exact transfer_named_ratio_condition hB hG hθ hCompatible4 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((hValueSpec.classes f).2 i) _ (hEntryBound i).1 (hEntryBound i).2 h

end ArithBounds.ProjectiveEstimates.TransferCertificate
