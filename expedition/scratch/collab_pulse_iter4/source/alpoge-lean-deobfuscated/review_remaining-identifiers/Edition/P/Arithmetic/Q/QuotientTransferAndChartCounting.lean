/- Reading edition
Clears denominators to bound quotient substitutions and transfer polynomial vanishing,
proves chart expressions commute with ring maps, and counts bounded charts by injective
encoding.
-/

import P.Arithmetic.U.UniversalBoxAndCramerBounds
import P.Vojta.M.MultivariatePolynomialSizeBounds

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties
open Fintype (card)

namespace QuotientOfSizeTransfer

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def clearedQuotientSubst3 [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem eval_split_eq_aeval_sum_elim {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem split_support_apply_le_total_degree2 {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, coeff_coeff_sum_alg_equiv9] at hγ
  have h := exponent_le_total_degree_of_mem_support4 _ (mem_support_iff.mpr hγ) (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem sum_coeff_l1_norm_split_le (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, coeffNatAbsSum5 ((split P).coeff β) ≤ coeffNatAbsSum5 P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (coeff_norm_rename_le4 Sum.swap P)
  unfold coeffNatAbsSum5
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl fun x _ => by rw [split, coeff_coeff_sum_alg_equiv9]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, coeff_coeff_sum_alg_equiv9] at h
        exact mem_support_iff.mpr h

theorem bounded_cleared_quotient_subst3 [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : Bounded2 g P) :
    Bounded2 (g + card Ψ * (g * e)) (clearedQuotientSubst3 g num den P) := by
  have hValLe7 : ∀ β ∈ (split P).support,
      Bounded2 (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := bounded_prod17 Finset.univ (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := bounded_mul35 (bounded_pow (hnd f).1 (β f)) (bounded_pow (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((split_support_apply_le_total_degree2 hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, Bounded2 g ((split P).coeff β) := fun β =>
    bounded_coeff_sum_alg_equiv7 (bounded_rename20 hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (hValLe7 β hβ).1)
  · change coeffNatAbsSum5 _ ≤ _
    calc coeffNatAbsSum5 (clearedQuotientSubst3 g num den P)
        ≤ ∑ β ∈ (split P).support, coeffNatAbsSum5 ((split P).coeff β) * 2 ^ (card Ψ * (g * e)) :=
          (coeff_l1_norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ =>
            (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul_left _ (hValLe7 β hβ).2))
      _ ≤ coeffNatAbsSum5 P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (sum_coeff_l1_norm_split_le P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem aeval_cleared_quotient_subst3 [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (clearedQuotientSubst3 g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← eval_split_eq_aeval_sum_elim, eval₂_eq', clearedQuotientSubst3, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((split_support_apply_le_total_degree2 hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end QuotientOfSizeTransfer

open QuotientOfSizeTransfer in
theorem quotient_transfer_certificate : QuotientOfSizeTransfer := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ hPolyRelation
  choose num den hnum hden hNonzero hrel using hq
  have hnd : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => hNonzero f)
  refine ⟨clearedQuotientSubst3 g num den P, clearedQuotientSubst3 g num den Q, polynomial_bound_mono hsize
      (bounded_cleared_quotient_subst3 hnd hP),
    polynomial_bound_mono hsize (bounded_cleared_quotient_subst3 hnd hQ), ?_, ?_⟩
  · rw [aeval_cleared_quotient_subst3 w q hrel hQ.1]
    exact mul_ne_zero hD hPolyRelation
  · rw [aeval_cleared_quotient_subst3 w q hrel hQ.1, aeval_cleared_quotient_subst3 w q hrel hP.1]
    field_simp

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties
open Fintype (card)

namespace BoundedVanishingExtension

variable {τ Ψ : Type} [Fintype Ψ]

def clearedQuotientSubst3 (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem prod_support_pow_eq_inl_mul_inr {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem aeval_cleared_quotient_subst3 {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (clearedQuotientSubst3 g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [clearedQuotientSubst3, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g := fun f => (exponent_le_total_degree_of_mem_support4 h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [prod_support_pow_eq_inl_mul_inr, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem bounded_inl_monomial_of_mem_support {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : Bounded2 g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change coeffNatAbsSum5 _ ≤ _
    rw [coeff_l1_norm_monomial]
    simpa using Nat.one_le_two_pow

theorem bounded_num_pow_mul_den_pow {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : Bounded2 e num)
    (hd : Bounded2 e den)
    (hk : k ≤ g) : Bounded2 (g * e) (num ^ k * den ^ (g - k)) := by
  have := bounded_mul35 (bounded_pow hn k) (bounded_pow hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem bounded_sum_C_mul {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, Bounded2 G (T a)) :
    Bounded2 (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change coeffNatAbsSum5 _ ≤ _
    have hValLe7 : ∀ a ∈ s, coeffNatAbsSum5 (C (c a) * T a) ≤ (c a).natAbs * 2 ^ G := fun a ha => by
      refine (coeff_l1_norm_mul_le _ _).trans ?_
      rw [C_apply, coeff_l1_norm_monomial]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc coeffNatAbsSum5 (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^ G :=
          (coeff_l1_norm_sum_le _ _).trans (Finset.sum_le_sum hValLe7)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem bounded_cleared_quotient_subst3 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : Bounded2 g h) :
    Bounded2 (g + (g + card Ψ * (g * e))) (clearedQuotientSubst3 g num den h) := by
  refine bounded_sum_C_mul h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    bounded_mul35 (bounded_inl_monomial_of_mem_support hh.1 ha) ?_
  have := bounded_prod17 (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      bounded_num_pow_mul_den_pow (hnd f).1 (hnd f).2 ((exponent_le_total_degree_of_mem_support4 h ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end BoundedVanishingExtension

theorem bounded_vanishing_extension : BoundedVanishingExtension := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw hq2 h hh h0
  have hK := BoundedVanishingExtension.aeval_cleared_quotient_subst3 num den hh.1 y q fun f => (hy f).2
  have hS := BoundedVanishingExtension.aeval_cleared_quotient_subst3 num den hh.1 w q' fun f => (hw f).2
  have hB : Bounded2 (2 * (g + 1) * (card Ψ * e + 1)) (BoundedVanishingExtension.clearedQuotientSubst3 g num den h) :=
    polynomial_bound_mono (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (BoundedVanishingExtension.bounded_cleared_quotient_subst3 num den hnd hh)
  have h1 := hq2 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open ArithmeticCore.One

namespace CertificateMapCompatibility
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem lead_map {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem row_replacement_det_map {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    minor3 (M.map f) τ i l = f (minor3 M τ i l) :=
  lead_map f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : GaussianRayAgreement σ s s' r)
  (z : GaussianRayData (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem forms_map : κ.forms2 (z.map f) = (κ.forms2 z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [GaussianRayAgreement.forms2, GaussianRayData.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem active_ratio_variable_map (i : Fin (s + r + 1)) : κ.leadingMinor (z.map f) i = f (κ.leadingMinor z i) := by
  unfold GaussianRayAgreement.leadingMinor
  rw [forms_map, lead_map]

omit [Fintype σ] [DecidableEq σ] in
theorem base_det_map : κ.base_proof (z.map f) = f (κ.base_proof z) := by
  unfold GaussianRayAgreement.base_proof
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem map_x_apply (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem snoc_matrix_map (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [GaussianRayData.map]

end CertificateMapCompatibility

open CertificateMapCompatibility in
theorem certificate_map_compatibility : CertificateMapCompatibility := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨active_ratio_variable_map f κ z, base_det_map f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [GaussianRayAgreement.differenceQuotientData, map_x_apply, active_ratio_variable_map,
          base_det_map, forms_map, row_replacement_det_map, snoc_matrix_map, lead_map,
          apply_ite f, map_ofNat]
  · simp [GaussianRayAgreement.scaledQuotientTuple, map_x_apply, active_ratio_variable_map, map_prod]

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate

end

end

namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open ArithmeticCore.One
open Fintype (card)

namespace AdmissibleFiniteness

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def agreementData (κ : GaussianRayAgreement σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem agreement_data_injective : Function.Injective (agreementData : GaussianRayAgreement σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [agreementData, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def boundedAgreementData (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem agreement_data_mem_of_admissible {W : ℕ} {κ : GaussianRayAgreement σ s s' r} (h : κ.IsAdmissible12 W) :
    agreementData κ ∈ boundedAgreementData σ s s' r W := by
  simp only [boundedAgreementData, agreementData, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
      Finset.mem_Icc, true_and,
    and_true]
  intro l
  have := h.1 l
  omega

theorem card_equiv_le_factorial : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem card_bounded_agreement_data_le (W : ℕ) : (boundedAgreementData σ s s' r W).card ≤ agreementCountBound (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have hCardIcc : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, hCardIcc, Finset.prod_const, Finset.card_univ, hN]
  simp only [boundedAgreementData, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
      Fintype.card_bool,
    Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := card_equiv_le_factorial (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold agreementCountBound
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end AdmissibleFiniteness

open AdmissibleFiniteness in
theorem admissible_finite_and_card_le : AdmissibleFiniteness := by
  intro σ _ _ s s' r W
  have hsub : agreementData '' {κ : GaussianRayAgreement σ s s' r | κ.IsAdmissible12 W} ⊆ ↑(boundedAgreementData σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact agreement_data_mem_of_admissible hκ
  have hinj : Set.InjOn agreementData {κ : GaussianRayAgreement σ s s' r | κ.IsAdmissible12 W} := agreement_data_injective.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (agreementData '' {κ : GaussianRayAgreement σ s s' r | κ.IsAdmissible12 W}).ncard ≤
        (↑(boundedAgreementData σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (boundedAgreementData σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ agreementCountBound (card σ + r) s' W := card_bounded_agreement_data_le W

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
