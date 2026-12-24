/- Reading edition
Defines transfer complexity bounds and proves polynomial size estimates for universal box
expressions and quotient representations of solutions to nonsingular linear systems.
-/

import P.Arithmetic.P.PivotedMinorsAndCramerExpansion

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.One

def BoundedVanishingTransfer (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, Bounded2 g h → aeval y h = 0 → aeval w h = 0

abbrev Incidence (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def boxCoord {ι S : Type} {s s' r' : ℕ} (z : GaussianRayData ι s s' r' S) : Incidence ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def universalBox (ι : Type) (s s' r' : ℕ) : GaussianRayData ι s s' r' (MvPolynomial (Incidence ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def agreementCountBound (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def boxPolynomialSizeBound (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def liftedSizeBound2 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def transferPolynomialSizeBound (N g W D l' : ℕ) : ℕ := 4 * (boxPolynomialSizeBound N W D l' + liftedSizeBound2 N g + N * N + 4)

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open Fintype (card)

def QuotientOfSizeTransfer : Prop := PolynomialBoundProperties →
    ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, QuotOfSize2 e w (q f)) → Bounded2 g P →
      Bounded2 g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    QuotOfSize2 (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def BoundedVanishingExtension : Prop := PolynomialBoundProperties →
    ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) →
      (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  BoundedVanishingTransfer (2 * (g + 1) * (card Ψ * e + 1)) y w → BoundedVanishingTransfer g (Sum.elim y q) (Sum.elim w q')

def BoundedLinearSolution : Prop := PolynomialBoundProperties → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K]
    (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K),
      (∀ i j, Bounded2 g (M i j)) →
  (∀ i, Bounded2 g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j,
      QuotOfSize2 ((card ι + 1) * (g + card ι + 1)) w (y j)

def CertificateMapCompatibility : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
    (κ : GaussianRayAgreement σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : GaussianRayData (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.leadingMinor (z.map f) i = f (κ.leadingMinor z i)) ∧ κ.base_proof (z.map f) = f (κ.base_proof z) ∧
    (∀ i, κ.differenceQuotientData (z.map f) i = Prod.map f (Prod.map f id) (κ.differenceQuotientData z i)) ∧
    κ.scaledQuotientTuple (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.scaledQuotientTuple z D W l')

def CertificateSizeBounds : Prop := PolynomialBoundProperties → ∀ (σ : Type) [Fintype σ] [DecidableEq σ]
    (s s' r r' D W l' : ℕ)
  (κ : GaussianRayAgreement σ s s' r), s' ≤ card σ → κ.IsAdmissible12 W →
  let z := universalBox (σ ⊕ Fin r) s s' r'
  let b := boxPolynomialSizeBound (card σ + r) W D l'
  (∀ i, Bounded2 b (κ.leadingMinor z i)) ∧ Bounded2 b (κ.base_proof z) ∧
    (∀ i, Bounded2 b (κ.differenceQuotientData z i).1 ∧ Bounded2 b (κ.differenceQuotientData z i).2.1) ∧
    Bounded2 b (κ.scaledQuotientTuple z D W l').1 ∧ Bounded2 b (κ.scaledQuotientTuple z D W l').2.1

def AdmissibleFiniteness : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : GaussianRayAgreement σ s s' r | κ.IsAdmissible12 W}.Finite ∧
    Set.ncard {κ : GaussianRayAgreement σ s s' r | κ.IsAdmissible12 W} ≤ agreementCountBound (card σ + r) s' W

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One ArithmeticCore.V.Lifts3
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)

def agreementSizeBound (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (agreementCountBound N s' W + 1)

def certificateHeightBound (N g W D l' : ℕ) : ℕ :=
  100 * (boxPolynomialSizeBound N W D l' + liftedSizeBound2 N g + 3) * (N + 1) ^ 2 * (liftedSizeBound2 N g + g + 2)

def combinedRelations {σ : Type} {r : ℕ} (𝓛 : RationalPolynomialData σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate

end

end

section

namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One

def masterBound (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def ExplicitBoundGate : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + agreementSizeBound N s' W ≤ masterBound a g ∧ certificateHeightBound N g W D l' ≤ masterBound a g ∧
    2 * (transferPolynomialSizeBound N g W D l' + 1) * (agreementSizeBound N s' W * certificateHeightBound N g W D l' + 1) ≤ masterBound a g ∧
    agreementCountBound N s' W + 3 * (N + 1) ^ 2 + 4 ≤ masterBound a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤
        masterBound a g ∧
    masterBound a g ≤ baseGrowth a g

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.One
open Fintype (card)

namespace CertificateSizeBounds

section Laws
variable {ι : Type} (hB : PolynomialBoundProperties)
include hB

theorem polynomial_bound_mono {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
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

theorem bounded_mul35 {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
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
  exact polynomial_bound_mono hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : PolynomialBoundProperties)
include hB

theorem bounded_universal_box_forms (κ : GaussianRayAgreement σ s s' r) (hL : κ.IsAdmissible12 W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    Bounded2 (W + 2) (κ.forms2 (universalBox (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, Bounded2 1 (Fin.append ((universalBox (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (Incidence (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact bounded_X hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact bounded_one hB 1
      · exact bounded_zero hB 1
  have he : ∀ l, Bounded2 W ((κ.e l : ℤ) : MvPolynomial (Incidence (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    bounded_int_cast hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [GaussianRayAgreement.forms2]
  split_ifs
  · rw [sub_eq_add_neg]
    exact bounded_add2 hB (bounded_mul35 hB (he _) (hcol _))
        (bounded_neg2 hB (bounded_mul35 hB (he _) (hcol _)))
  · exact polynomial_bound_mono hB (hcol l) (by omega)

theorem bounded_active_ratio_and_form_minors (κ : GaussianRayAgreement σ s s' r) (hL : κ.IsAdmissible12 W) :
    (∀ i, Bounded2 ((s + r) * (W + 2 + (s + r))) (κ.leadingMinor (universalBox (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, Bounded2 ((s + r) * (W + 2 + (s + r)))
        (minor3 (κ.forms2 (universalBox (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => bounded_lead hB _ (bounded_universal_box_forms hB κ hL) _ i,
    fun i _ => bounded_lead hB _ (bounded_universal_box_forms hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem bounded_universal_box_base_det (κ : GaussianRayAgreement σ s s' r) :
    Bounded2 (s' * (1 + s')) (κ.base_proof (universalBox (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (Incidence (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (universalBox (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        bounded_X hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem bounded_lead_snoc (κ : GaussianRayAgreement σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    Bounded2 ((s' + 1) * (1 + (s' + 1))) (lead
        (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial
      (Incidence (σ ⊕ Fin r) s s' r') ℤ) ((universalBox (σ ⊕ Fin r) s s' r').A l')
        ((universalBox (σ ⊕ Fin r) s s' r').ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l)
            (Fin.last _)) := by
  refine bounded_lead hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact bounded_X hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact bounded_X hB _

theorem universal_box_polynomial_bounds2 [Fintype σ] (κ : GaussianRayAgreement σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.IsAdmissible12 W) :
    let z := universalBox (σ ⊕ Fin r) s s' r'
    let b := boxPolynomialSizeBound (s + r) W D l'
    (∀ i, Bounded2 b (κ.leadingMinor z i)) ∧ Bounded2 b (κ.base_proof z) ∧
      (∀ i, Bounded2 b (κ.differenceQuotientData z i).1 ∧ Bounded2 b (κ.differenceQuotientData z i).2.1) ∧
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
  obtain ⟨hLeftBound, hRightBound⟩ := bounded_active_ratio_and_form_minors (r' := r') hB κ hL
  have hOneBounded : Bounded2 b (1 : MvPolynomial (Incidence (σ ⊕ Fin r) s s' r') ℤ) := bounded_one hB b
  have hx : ∀ l, Bounded2 b (z.x l) := fun l => polynomial_bound_mono hB (bounded_X hB _) h1
  refine ⟨fun i => polynomial_bound_mono hB (hLeftBound i) hP, polynomial_bound_mono hB (bounded_universal_box_base_det hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨hOneBounded, hOneBounded⟩
    · exact ⟨hx l, hOneBounded⟩
    · exact ⟨hOneBounded, hx l⟩
    · exact ⟨bounded_zero hB b, hOneBounded⟩
    · refine ⟨?_, polynomial_bound_mono hB (hLeftBound _) hP⟩
      dsimp only [GaussianRayAgreement.differenceQuotientData]
      split_ifs
      · exact polynomial_bound_mono hB (hRightBound _ _) hP
      · exact bounded_zero hB b
    · refine ⟨polynomial_bound_mono hB (bounded_mul35 hB (g := W) ?_ (bounded_lead_snoc hB κ a l)) hWeightShiftLe,
        polynomial_bound_mono hB (bounded_universal_box_base_det hB κ) hbase⟩
      split_ifs
      · exact bounded_int_cast hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact bounded_one hB W
    · refine ⟨?_, polynomial_bound_mono hB (hLeftBound _) hP⟩
      dsimp only [GaussianRayAgreement.differenceQuotientData]
      split_ifs
      · exact bounded_zero hB b
      · exact polynomial_bound_mono hB (hRightBound _ _) hP
    · exact ⟨hOneBounded, hOneBounded⟩
    · refine ⟨polynomial_bound_mono hB (hLeftBound _) hP,
          polynomial_bound_mono hB (bounded_mul35 hB (g := N) ?_ (hLeftBound _)) hDegreeWeightLe⟩
      split_ifs
      · have h := bounded_int_cast hB (ι := Incidence (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact bounded_one hB N
  · have hBoundRule := ((hB (Incidence (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => bounded_X hB _).2
    rw [Finset.card_univ, hN] at hBoundRule
    exact polynomial_bound_mono hB (bounded_mul35 hB (bounded_pow hB hBoundRule D)
        (bounded_pow hB (hLeftBound _) l')) hWeightedSumLe
  · exact polynomial_bound_mono hB (bounded_pow hB (hLeftBound _) l') hden

end CertificateSizeBounds

theorem certificate_size_bounds : CertificateSizeBounds := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact CertificateSizeBounds.universal_box_polynomial_bounds2 hB κ D l' (by omega) hN hL

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V.Vojta Matrix
open Fintype (card)

namespace BoundedLinearSolution

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem aeval_det4 (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem bounded_update_col {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, Bounded2 g (M i k)) (hb : ∀ i, Bounded2 g (b i)) (i k : ι) :
    Bounded2 g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem bounded_det (hL : PolynomialBoundProperties) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ))
    (hM : ∀ i k, Bounded2 g (M i k)) :
    Bounded2 ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem chartMatrix_det_ne_zero (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, hVNeZero, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact hVNeZero (hA v hAv)

theorem det_mul_solution_eq_det_update_col (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0)
    (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end BoundedLinearSolution

open BoundedLinearSolution in
theorem cramer_solution_bound : BoundedLinearSolution := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, bounded_det hL _ (bounded_update_col M b j hM hb),
      bounded_det hL M hM, ?_, ?_⟩
  · rw [aeval_det4]
    exact chartMatrix_det_ne_zero A hA
  · rw [aeval_det4, aeval_det4, Matrix.map_updateCol]
    exact det_mul_solution_eq_det_update_col A _ y hA (by rw [hmul]; ext i; exact hy i) j

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate

end

end
