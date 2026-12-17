/- Reading edition
Derives explicit polynomial bounds for forms, leading determinants, and numerator and
denominator expressions evaluated on the universal box.
-/

import P.ExplicitBounds.T.TransferCertificateBoundStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ArithmeticCore MvPolynomial ArithmeticCore.V.Vojta ProjectiveEstimates.LevelBounds
open Fintype (card)

namespace UniversalBoxPolynomialBounds

section Laws
variable {ι : Type} (hB : PolynomialBoundProperties)
include hB

theorem bounded_mono7 {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem bounded_zero (g : ℕ) : Bounded2 g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem bounded_X (i : ι) : Bounded2 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem bounded_int_cast {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Bounded2 g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem bounded_one (g : ℕ) : Bounded2 g (1 : MvPolynomial ι ℤ) := by
  simpa using bounded_int_cast hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem bounded_neg2 {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem bounded_add2 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem bounded_mul2 {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow {g : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem bounded_lead {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, Bounded2 g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : Bounded2 (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact bounded_mono7 hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : PolynomialBoundProperties)
include hB

theorem bounded_universal_forms (κ : GaussianRayAgreement σ s s' r) (hL : κ.isAdmissibleKind W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    Bounded2 (W + 2) (κ.forms2 (universalTransferData (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, Bounded2 1 (Fin.append ((universalTransferData (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (TransferVars (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact bounded_X hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact bounded_one hB 1
      · exact bounded_zero hB 1
  have he : ∀ l, Bounded2 W ((κ.e l : ℤ) : MvPolynomial (TransferVars (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    bounded_int_cast hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [GaussianRayAgreement.forms2]
  split_ifs
  · rw [sub_eq_add_neg]
    exact bounded_add2 hB (bounded_mul2 hB (he _) (hcol _))
        (bounded_neg2 hB (bounded_mul2 hB (he _) (hcol _)))
  · exact bounded_mono7 hB (hcol l) (by omega)

theorem bounded_leads_and_auxiliary_minors (κ : GaussianRayAgreement σ s s' r) (hL : κ.isAdmissibleKind W) :
    (∀ i, Bounded2 ((s + r) * (W + 2 + (s + r))) (κ.leadCoordinate (universalTransferData (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, Bounded2 ((s + r) * (W + 2 + (s + r)))
        (updatedLeadEntry (κ.forms2 (universalTransferData (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => bounded_lead hB _ (bounded_universal_forms hB κ hL) _ i,
    fun i _ => bounded_lead hB _ (bounded_universal_forms hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem bounded_universal_base_det (κ : GaussianRayAgreement σ s s' r) :
    Bounded2 (s' * (1 + s')) (κ.base_proof (universalTransferData (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (TransferVars (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (universalTransferData (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        bounded_X hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem bounded_augmented_lead (κ : GaussianRayAgreement σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    Bounded2 ((s' + 1) * (1 + (s' + 1))) (lead
      (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial (TransferVars (σ ⊕ Fin r) s s' r') ℤ)
        ((universalTransferData (σ ⊕ Fin r) s s' r').A l') ((universalTransferData (σ ⊕ Fin r) s s' r').ν l' a))
            (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _)) := by
  refine bounded_lead hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact bounded_X hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact bounded_X hB _

theorem transfer_certificate_of_bounds [Fintype σ] (κ : GaussianRayAgreement σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.isAdmissibleKind W) :
    let z := universalTransferData (σ ⊕ Fin r) s s' r'
    let b := auxDegreeBound2 (s + r) W D l'
    (∀ i, Bounded2 b (κ.leadCoordinate z i)) ∧ Bounded2 b (κ.base_proof z) ∧
      (∀ i, Bounded2 b (κ.chartCoordinate z i).1 ∧ Bounded2 b (κ.chartCoordinate z i).2.1) ∧
      Bounded2 b (κ.scaledQuotientTuple z D W l').1 ∧ Bounded2 b (κ.scaledQuotientTuple z D W l').2.1 := by
  intro z b
  set N := s + r with hNSpec
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have hWeightShiftLe : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have hDegreeWeightLe : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have hWeightedSumLe : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) hWeightedSumLe
  obtain ⟨hLeftBound, hRightBound⟩ := bounded_leads_and_auxiliary_minors (r' := r') hB κ hL
  have hOneBounded : Bounded2 b (1 : MvPolynomial (TransferVars (σ ⊕ Fin r) s s' r') ℤ) := bounded_one hB b
  have hx : ∀ l, Bounded2 b (z.x l) := fun l => bounded_mono7 hB (bounded_X hB _) h1
  refine ⟨fun i => bounded_mono7 hB (hLeftBound i) hP, bounded_mono7 hB (bounded_universal_base_det hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨hOneBounded, hOneBounded⟩
    · exact ⟨hx l, hOneBounded⟩
    · exact ⟨hOneBounded, hx l⟩
    · exact ⟨bounded_zero hB b, hOneBounded⟩
    · refine ⟨?_, bounded_mono7 hB (hLeftBound _) hP⟩
      dsimp only [GaussianRayAgreement.chartCoordinate]
      split_ifs
      · exact bounded_mono7 hB (hRightBound _ _) hP
      · exact bounded_zero hB b
    · refine ⟨bounded_mono7 hB (bounded_mul2 hB (g := W) ?_ (bounded_augmented_lead hB κ a l)) hWeightShiftLe,
        bounded_mono7 hB (bounded_universal_base_det hB κ) hbase⟩
      split_ifs
      · exact bounded_int_cast hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact bounded_one hB W
    · refine ⟨?_, bounded_mono7 hB (hLeftBound _) hP⟩
      dsimp only [GaussianRayAgreement.chartCoordinate]
      split_ifs
      · exact bounded_zero hB b
      · exact bounded_mono7 hB (hRightBound _ _) hP
    · exact ⟨hOneBounded, hOneBounded⟩
    · refine ⟨bounded_mono7 hB (hLeftBound _) hP,
          bounded_mono7 hB (bounded_mul2 hB (g := N) ?_ (hLeftBound _)) hDegreeWeightLe⟩
      split_ifs
      · have h := bounded_int_cast hB (ι := TransferVars (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact bounded_one hB N
  · have hBoundRule := ((hB (TransferVars (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => bounded_X hB _).2
    rw [Finset.card_univ, hN] at hBoundRule
    exact bounded_mono7 hB (bounded_mul2 hB (bounded_pow hB hBoundRule D)
        (bounded_pow hB (hLeftBound _) l')) hWeightedSumLe
  · exact bounded_mono7 hB (bounded_pow hB (hLeftBound _) l') hden

end UniversalBoxPolynomialBounds

theorem universal_box_polynomial_bounds : UniversalBoxPolynomialBounds := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact UniversalBoxPolynomialBounds.transfer_certificate_of_bounds hB κ D l' (by omega) hN hL

end ArithBounds.ProjectiveEstimates.TransferCertificate
