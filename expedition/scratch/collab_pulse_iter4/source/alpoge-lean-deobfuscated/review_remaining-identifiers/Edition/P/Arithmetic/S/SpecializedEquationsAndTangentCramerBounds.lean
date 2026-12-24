/- Reading edition
Transfers specialized polynomial equations and Jacobian conditions through bounded
vanishing, then uses Cramer’s rule to bound ambient and restricted tangent coordinates.
-/

import P.Arithmetic.N.NamedBoxRatiosAndNonsingularRows

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
variable {F : Type} [Field F]

namespace JacobianUnitTransfer

theorem polynomial_bound_mono (hB : PolynomialBoundProperties) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P := (hB ι ι g g' P P).1 h hP

theorem bounded_X (hB : PolynomialBoundProperties) {ι : Type} (i : ι) : Bounded2 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i

theorem bounded_zero (hB : PolynomialBoundProperties) {ι : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1

theorem bounded_one (hB : PolynomialBoundProperties) {ι : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem bounded_neg2 (hB : PolynomialBoundProperties) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded2 g P) :
    Bounded2 g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP

theorem bounded_add2 (hB : PolynomialBoundProperties) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ}
    (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem bounded_pderiv (hB : PolynomialBoundProperties) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded2 g P) (i : ι) : Bounded2 (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename33 (hB : PolynomialBoundProperties) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem bounded_det (hB : PolynomialBoundProperties) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem bounded_coeff_sumAlgEquiv (hB : PolynomialBoundProperties) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ)
    (hR : Bounded2 g R)
    (a : ι →₀ ℕ) : Bounded2 g ((sumAlgEquiv ℤ ι τ R).coeff a) :=
        (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a

theorem le_transferPolynomialSizeBound {N g W D l' : ℕ} : g ≤ transferPolynomialSizeBound N g W D l' := by
  unfold transferPolynomialSizeBound liftedSizeBound2
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem quadratic_le_transferPolynomialSizeBound {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤
    transferPolynomialSizeBound N g W D l' := by
  unfold transferPolynomialSizeBound liftedSizeBound2
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem evalParamsVars_eq_aeval4 {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParamsVars c y P = aeval (Sum.elim c y) P := by
  simp [evalParamsVars, aeval_def, algebraMap_int_eq]

theorem aeval_rename_sumMap_eq_evalParamsVars {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) =
        evalParamsVars a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, evalParamsVars_eq_aeval4, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : PolynomialBoundProperties) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : BoundedVanishingTransfer G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded2 G P) (h0 : evalParamsVars c₀ (q ∘ pt) P = 0) :
    evalParamsVars c (v ∘ pt) P = 0 := by
  rw [← aeval_rename_sumMap_eq_evalParamsVars]
  exact hI _ (bounded_rename33 hB _ hP) (by rw [aeval_rename_sumMap_eq_evalParamsVars]; exact h0)

theorem eval_eq_of_bounded_agreement {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : PolynomialBoundProperties) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : BoundedVanishingTransfer G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded2 B P) (hBG : B + 2 ≤ G) (p : Ξ)
    (hp : q p = evalParamsVars c₀ (q ∘ pt) P) : evalParamsVars c (v ∘ pt) P = v p := by
  have hb : Bounded2 (B + 1) (rename (Sum.map id pt) P) :=
    bounded_rename33 hB _ (polynomial_bound_mono hB (by omega) hP)
  have hX : Bounded2 (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    bounded_neg2 hB (polynomial_bound_mono hB (by omega) (bounded_X hB _))
  have h := hI _ (polynomial_bound_mono hB hBG (bounded_add2 hB hb hX)) (by
    rw [map_add, map_neg, aeval_rename_sumMap_eq_evalParamsVars, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, aeval_rename_sumMap_eq_evalParamsVars, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem subst_eq_map_sumAlgEquiv2 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem coeff_subst3 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ)
    (m : τ →₀ ℕ) :
    (subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap P)).coeff m) := by
  rw [subst_eq_map_sumAlgEquiv2, coeff_map]
  rfl

theorem eval_subst2 {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S)
    (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (subst c P) = evalParamsVars c y P := by
  rw [evalParamsVars_eq_aeval4]
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp

theorem pderiv_subst {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (subst c P) = subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]

theorem eval_dependentJacobianDet_subst {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ}
    (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (jacobianDet9 fun i => subst c (ρ i)) =
      evalParamsVars c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (jacobianDet9 fun i => subst c (ρ i)) =
      subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [jacobianDet9, show subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) :
          MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact pderiv_subst c (Sum.inr j) (ρ i)
  rw [h, eval_subst2]

theorem evalParamsVars_det_ite {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ]
    (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    evalParamsVars c y (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j)
        (R i)).det =
      (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else evalParamsVars c y
          (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem nonempty_pairIndex_of_binary {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ}
    {𝓛 : RationalPolynomialData σ r} {c₀ : 𝓛.γ → F}
    {𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F}
    {nm : Ξ → Φ}
    (h : CoordinateNamingData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l =
        some (nm p) := by
  have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg GaussianRayData.x h.names) l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hl
    exact absurd hl.symm (h.point.ne_zero l)
  | some φ =>
    obtain ⟨p, rfl⟩ := h.named (.inl l) φ hn
    exact ⟨p, rfl⟩

end JacobianUnitTransfer

open JacobianUnitTransfer in
theorem equations_and_jacobian_transfer : JacobianUnitTransfer := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c T v h hI hWitness hT z
  classical
  choose pt hCoeffBound15 using nonempty_pairIndex_of_binary h
  have hx : x = (q ∘ nm) ∘ pt := funext fun l => by
    have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg GaussianRayData.x h.names) l
    rw [hCoeffBound15 l] at hl
    exact hl.symm
  have hz : z.x = (v ∘ nm) ∘ pt := funext fun l => by
    show (𝒩.name.x l).elim 0 v = _
    rw [hCoeffBound15 l]
    rfl
  have hG : g ≤ transferPolynomialSizeBound (card σ + r) g W D l' := le_transferPolynomialSizeBound
  refine ⟨fun l => ?_, hT, fun i => ⟨?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [hz]
    exact hWitness _
  · rw [hz]
    exact transfer hB hI pt _ (polynomial_bound_mono hB hG (h.size.2.2 i))
        (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := coeff_subst3 c₀ (𝓛.ρ i) m
    have e₁ := coeff_subst3 c (𝓛.ρ i) m
    have h0 : aeval c₀ ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff m) = 0 := by
      rw [← e₀]
      by_contra hNonzero
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 hNonzero)) (h.degree i))
    have hQ := bounded_coeff_sumAlgEquiv hB _ (bounded_rename33 hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (polynomial_bound_mono hB hG (bounded_rename33 hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have hIndexJ := bounded_det hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => bounded_pderiv hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at hIndexJ
    rw [eval_dependentJacobianDet_subst, hz, eval_eq_of_bounded_agreement hB hI pt _ hIndexJ (quadratic_le_transferPolynomialSizeBound (by omega)) p
      (by rw [← hx, ← eval_dependentJacobianDet_subst, ← coe_aeval_eq_eval]; exact hp)]
    exact hWitness _
  · have h0 : eval (x ∘ Sum.inl) (subst c₀ (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Algebra.algebraMap_self] at h0
      exact h0
    rw [eval_subst2, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (polynomial_bound_mono hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := bounded_det hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact bounded_one hB _
        · exact bounded_zero hB _
        · exact bounded_pderiv hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := eval_eq_of_bounded_agreement hB hI (pt ∘ Sum.inl) _ hE (quadratic_le_transferPolynomialSizeBound (by omega)) p
      (by rw [evalParamsVars_det_ite]; exact hp)
    rw [hz, ← evalParamsVars_det_ite]
    exact (congrArg IsUnit e).mpr (hWitness (nm p))

end ArithmeticCore.UniformExplicitBoundsForm.ImportedModel

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
variable {F : Type} [Field F]

namespace TangentEntrySizeReduction

theorem evalParamsVars_eq_aeval4 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParamsVars c x P = aeval (Sum.elim c x) P := by
  rw [evalParamsVars, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aeval_subst {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderiv_subst {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aeval_pderiv_subst {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l) q) := by
  rw [pderiv_subst, aeval_subst]

theorem quotOfSize_mono5 (hB : PolynomialBoundProperties) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → F} {y : F}
    (hy : QuotOfSize2 g w y) : QuotOfSize2 g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem bounded_zero (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem bounded_pderiv (hB : PolynomialBoundProperties) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded2 g P) (i : τ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem bounded_rename33 (hB : PolynomialBoundProperties) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded2 g P)
    (f : τ → τ') : Bounded2 g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem bounded_ite_one_zero (hB : PolynomialBoundProperties) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded2 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact bounded_zero hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : RationalPolynomialData σ r) {c₀ : 𝓛.γ → F}

def tangentJacobian : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def inlIndicator (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def fullTangentJacobian : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def embeddedIndicator (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem tangent_vector_eq_zero {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (hHeight35 : IsTangentFrameAt 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim c₀ x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => aeval (Sum.elim c₀ x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with hIndexJ
  have hDetJNeZero : J.det ≠ 0 := by
    have h := hHeight35.hJacobianNe2
    rw [jacobianDet9, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [hIndexJ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [aeval_pderiv_subst]
  have hWitness : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, hIndexJ, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hDetJNeZero hWitness
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

omit [Fintype σ] in
theorem bounded_tangentJacobian (hB : PolynomialBoundProperties) {g : ℕ} (hS : 𝓛.Size2 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (tangentJacobian 𝓛 a l) := by
  rcases a with j | i
  · simp only [tangentJacobian, Matrix.of_apply, Sum.elim_inl]
    exact bounded_ite_one_zero hB _ _
  · exact bounded_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem bounded_inlIndicator (hB : PolynomialBoundProperties) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (inlIndicator 𝓛 i a) := by
  rcases a with j | i'
  · exact bounded_ite_one_zero hB _ _
  · exact bounded_zero hB _

omit [Fintype σ] in
theorem bounded_fullTangentJacobian (hB : PolynomialBoundProperties) {g : ℕ} (hS : 𝓛.Size2 g) (a l : σ ⊕ Fin r) :
    Bounded2 (2 * g) (fullTangentJacobian 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [fullTangentJacobian, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact bounded_ite_one_zero hB _ _
    · simp only [fullTangentJacobian, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact bounded_rename33 hB (bounded_pderiv hB (hS.2.1 j) (.inr l')) _
      · exact bounded_zero hB _
  · exact bounded_pderiv hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem bounded_embeddedIndicator (hB : PolynomialBoundProperties) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    Bounded2 (2 * g) (embeddedIndicator 𝓛 k a) := by
  rcases a with j | i'
  · exact bounded_ite_one_zero hB _ _
  · exact bounded_zero hB _

theorem sum_tangentJacobian_mul_row (hHeight35 : IsTangentFrameAt 𝓛 c₀ x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (tangentJacobian 𝓛 a l) * V i l = aeval (Sum.elim c₀ x) (inlIndicator 𝓛 i a) := by
  rcases a with j | i'
  · simp [tangentJacobian, inlIndicator, apply_ite, hHeight35.dual i j]
  · simpa [tangentJacobian, inlIndicator, evalParamsVars_eq_aeval4] using hHeight35.tangent i i'

theorem eq_zero_of_tangentJacobian_mulVec_eq_zero (hHeight35 : IsTangentFrameAt 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (tangentJacobian 𝓛 a l) * u l = 0) : u = 0 := by
  refine tangent_vector_eq_zero 𝓛 hHeight35 u (fun j => ?_) (fun i => ?_)
  · simpa [tangentJacobian, apply_ite] using hu (.inl j)
  · simpa only [tangentJacobian, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem sum_fullTangentJacobian_mul_column (hHeight35 : IsTangentFrameAt 𝓛 c₀ x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (fullTangentJacobian 𝓛 a l) * A k l = aeval (Sum.elim c₀ x) (embeddedIndicator 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [fullTangentJacobian, embeddedIndicator, apply_ite, hHeight35.A_inl k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have hNonzero : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (hHeight35.hSolutions2 k).2 j hj
      simp only [evalParamsVars_eq_aeval4] at h
      simp only [fullTangentJacobian, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [embeddedIndicator, hNonzero, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [fullTangentJacobian, embeddedIndicator, evalParamsVars_eq_aeval4] using (hHeight35.hSolutions2 k).1 i'

theorem eq_zero_of_fullTangentJacobian_mulVec_eq_zero (hHeight35 : IsTangentFrameAt 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (fullTangentJacobian 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine hHeight35.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [fullTangentJacobian, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [fullTangentJacobian, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
          Sum.elim_inr,
        Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, aeval_rename,
            Sum.elim_comp_map] at h
      simp only [aeval_pderiv_subst, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact tangent_vector_eq_zero 𝓛 hHeight35 u (fun j => congrFun hσ j)
    (fun i => by simpa only [fullTangentJacobian, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end TangentEntrySizeReduction

open TangentEntrySizeReduction in
theorem implicit_derivative_bound_of_cramer : TangentEntrySizeReduction := by
  intro hB hC σ _ _ r g 𝓛 F _ c₀
    x V A hS hHeight35 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      liftedSizeBound2 (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, liftedSizeBound2]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact quotOfSize_mono5 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (tangentJacobian 𝓛)
        (inlIndicator 𝓛 i)
      (V i) (bounded_tangentJacobian hB hS) (bounded_inlIndicator hB g i) (eq_zero_of_tangentJacobian_mulVec_eq_zero hHeight35)
          (sum_tangentJacobian_mul_row hHeight35 i) l)
  · exact quotOfSize_mono5 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (fullTangentJacobian 𝓛)
        (embeddedIndicator 𝓛 k)
      (A k) (bounded_fullTangentJacobian hB hS) (bounded_embeddedIndicator hB g k) (eq_zero_of_fullTangentJacobian_mulVec_eq_zero hHeight35)
          (sum_fullTangentJacobian_mul_column hHeight35 k) l)

end ArithmeticCore.UniformExplicitBoundsForm.ImportedModel

end
