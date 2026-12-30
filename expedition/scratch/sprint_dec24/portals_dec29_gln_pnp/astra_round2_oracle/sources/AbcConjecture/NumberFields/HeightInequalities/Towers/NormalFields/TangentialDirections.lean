module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Directions

@[expose] public section


noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open Fintype (card)

namespace TangentialDirections

theorem sum_smul_apply {K : Type} [Field K] [CharZero K] {ι : Type} (u : Finset ι) (g : ι → K)
    (δ : ι → Derivation ℚ K K) (x : K) : (∑ i ∈ u, g i • δ i) x = ∑ i ∈ u, g i * δ i x := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem exists_derivation_extension (duals : Bertini.DualDerivations) (hext : Bertini.DerivationExt)
    {Ω L : Type} [Field Ω] [CharZero Ω] [Field L] [CharZero L] [Algebra Ω L] {ι : Type} (T : ι → L)
    (hT : AlgebraicIndependent Ω T) (κ : IntermediateField ℚ Ω) (hfg : κ.FG) (D : Derivation ℚ κ κ) :
    ∃ D' : Derivation ℚ L L, (∀ x : κ, D' (algebraMap κ L x) = algebraMap κ L (D x)) ∧ ∀ j, D' (T j) = 0 := by
  classical
  have : Algebra.EssFiniteType ℚ κ := IntermediateField.essFiniteType_iff.2 hfg
  obtain ⟨B, hB⟩ := exists_finset_isTranscendenceBasis ℚ κ
  have hTκ : AlgebraicIndependent κ T := hT.restrictScalars (algebraMap κ Ω).injective
  have hind : AlgebraicIndependent ℚ (Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ))) :=
    hB.1.sumElim_comp hTκ
  set f := Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ)) with hf
  have hfinj : Function.Injective f := hind.injective
  obtain ⟨U, hU, hUb⟩ := exists_isTranscendenceBasis_superset hind.to_subtype_range
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ L) (Subtype.val : U → L) :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 hUb
  obtain ⟨δ, -, hδ⟩ := duals L ⊥ U Subtype.val hbot
  have hfU : ∀ a, f a ∈ U := fun a => hU ⟨a, rfl⟩
  let D' : Derivation ℚ L L := ∑ b : B, algebraMap κ L (D b) • δ ⟨f (Sum.inr b), hfU _⟩
  have hD' : ∀ a, D' (f a) = ∑ b : B, algebraMap κ L (D b) * if Sum.inr b = a then 1 else 0 := by
    intro a
    simp only [D', sum_smul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show f a = ((⟨f a, hfU a⟩ : U) : L) from rfl, hδ]
    congr 1
    exact if_congr (by rw [Subtype.mk.injEq, hfinj.eq_iff]) rfl rfl
  have hκ : ∀ b : B, D' (algebraMap κ L b) = algebraMap κ L (D b) := by
    intro b
    simpa [hf] using hD' (Sum.inr b)
  refine ⟨D', ?_, fun j => by simpa [hf] using hD' (Sum.inl j)⟩
  let d₁ : Derivation ℚ κ L := Derivation.mk' (D'.toLinearMap ∘ₗ (IsScalarTower.toAlgHom ℚ κ L).toLinearMap)
    (fun a b => by simp [Algebra.smul_def, Derivation.leibniz])
  let d₂ : Derivation ℚ κ L := (Algebra.linearMap κ L).compDer D
  have hzero : d₁ - d₂ = 0 := by
    refine hext κ ⊥ L B Subtype.val ((Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 hB) _ (fun x hx => ?_)
      (fun b => ?_)
    · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · simpa [d₁, d₂, sub_eq_zero] using hκ b
  intro x
  simpa [d₁, d₂, sub_eq_zero] using congrArg (fun d : Derivation ℚ κ L => d x) hzero

end TangentialDirections

namespace TangentialDirections

theorem derivation_aeval {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι] (d : Derivation ℚ L L)
    (x : ι → L) (q : MvPolynomial ι ℤ) : d (aeval x q) = ∑ l, aeval x (pderiv l q) * d (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

theorem tangential_of_derivation (hslope : DerivationSlope) {γ σ L : Type} [Fintype γ] [Fintype σ] [DecidableEq σ]
    [Field L] [CharZero L] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (c : γ → L) (t : Fin s → L) (ϑ : L) (z : γ → L) (d : Derivation ℚ L L) (hc : ∀ k, d (c k) = z k)
    (ht : ∀ j, d (t j) = 0) (hreg : 𝒮.Regular c t ϑ) (hρ : ∀ i, aeval (𝒮.coord c t ϑ) (ρ i) = 0) :
    𝒮.Tangential ρ c t ϑ z := by
  obtain ⟨hW, hW', hx⟩ := hreg
  have hmove : Sum.elim (d.restrictScalars ℤ ∘ c) (d.restrictScalars ℤ ∘ t) = Sum.elim z 0 := by
    funext k
    cases k with
    | inl k => simp [hc]
    | inr j => simp [ht]
  have hs : ∀ f, d (evalRoot c t ϑ f) = 𝒮.slope c t ϑ (Sum.elim z 0) f := fun f => by
    simpa [hmove] using hslope γ σ L s r 𝒮 (d.restrictScalars ℤ) c t ϑ f hW hW'
  have hcoord : ∀ l, d (𝒮.coord c t ϑ l) = 𝒮.coord c t ϑ l * 𝒮.logSlope c t ϑ (Sum.elim z 0) l := by
    intro l
    obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (hx l)
    simp only [Sheet.coord, Sheet.logSlope, Derivation.leibniz_div, hs, smul_eq_mul]
    field_simp
  intro i
  have h := congrArg d (hρ i)
  rw [derivation_aeval, map_zero] at h
  simpa [hcoord] using h

end TangentialDirections

namespace TangentialDirections
variable {Ω : Type} [Field Ω] {s : ℕ}

def specialise {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S) :
    Polynomial (MvPolynomial (Fin s) Ω) →+* S :=
  Polynomial.eval₂RingHom (aeval t).toRingHom ϑ

variable (Ω s) in
abbrev Quantity : Type 1 := ∀ (S : Type) [Field S] [Algebra Ω S], (Fin s → S) → S → S

def Cleared (u : Polynomial (MvPolynomial (Fin s) Ω)) (e : Quantity Ω s) : Prop :=
  ∃ (n : ℕ) (p : Polynomial (MvPolynomial (Fin s) Ω)), ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    specialise t ϑ u ≠ 0 → specialise t ϑ u ^ n * e S t ϑ = specialise t ϑ p

namespace Cleared
variable {u : Polynomial (MvPolynomial (Fin s) Ω)} {e e' : Quantity Ω s}

theorem specialise (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    Cleared u fun _ _ _ t ϑ => TangentialDirections.specialise t ϑ p :=
  ⟨0, p, fun _ _ _ _ _ _ => by simp⟩

theorem congr (h : Cleared u e) (h' : ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    TangentialDirections.specialise t ϑ u ≠ 0 → e' S t ϑ = e S t ϑ) : Cleared u e' := by
  obtain ⟨n, p, hp⟩ := h
  exact ⟨n, p, fun S _ _ t ϑ hu => by rw [h' S t ϑ hu, hp S t ϑ hu]⟩

theorem intCast (a : ℤ) : Cleared u fun S _ _ _ _ => (a : S) :=
  (Cleared.specialise (a : Polynomial (MvPolynomial (Fin s) Ω))).congr fun S _ _ t ϑ _ => by simp

theorem add (h : Cleared u e) (h' : Cleared u e') : Cleared u fun S _ _ t ϑ => e S t ϑ + e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' + p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem sub (h : Cleared u e) (h' : Cleared u e') : Cleared u fun S _ _ t ϑ => e S t ϑ - e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' - p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem mul (h : Cleared u e) (h' : Cleared u e') : Cleared u fun S _ _ t ϑ => e S t ϑ * e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * p', fun S _ _ t ϑ hu => ?_⟩
  rw [map_mul, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem div (h : Cleared u e) (v : Polynomial (MvPolynomial (Fin s) Ω)) (hvu : v ∣ u) :
    Cleared u fun S _ _ t ϑ => e S t ϑ / TangentialDirections.specialise t ϑ v := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨w, hu⟩ := hvu
  refine ⟨n + 1, p * w, fun S _ _ t ϑ hu' => ?_⟩
  have hv : TangentialDirections.specialise t ϑ v ≠ 0 := by
    rw [hu, map_mul] at hu'
    exact left_ne_zero_of_mul hu'
  rw [map_mul, ← hp S t ϑ hu', hu, map_mul]
  field_simp
  ring

theorem sum {ι : Type} (F : Finset ι) (e : ι → Quantity Ω s) (h : ∀ i, Cleared u (e i)) :
    Cleared u fun S _ _ t ϑ => ∑ i ∈ F, e i S t ϑ := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using intCast (u := u) 0
  | insert a F ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

theorem aeval {ι : Type} (q : MvPolynomial ι ℤ) (x : ι → Quantity Ω s) (h : ∀ l, Cleared u (x l)) :
    Cleared u fun S _ _ t ϑ => MvPolynomial.aeval (fun l => x l S t ϑ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using intCast (u := u) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (h l)

end Cleared
end TangentialDirections

namespace TangentialDirections
variable {γ σ Ω : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] {s r : ℕ}

def substitute (c : γ → Ω) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) Ω :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
theorem specialise_map (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    specialise t ϑ (h.map (substitute c)) = evalRoot (algebraMap Ω S ∘ c) t ϑ h := by
  simp only [specialise, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, evalRoot]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a => by simp) (fun k => ?_)
  cases k <;> simp [substitute, evalAt]

def denominator (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → Ω) : Polynomial (MvPolynomial (Fin s) Ω) :=
  (Polynomial.derivative 𝒮.W).map (substitute c) * ∏ l, ((𝒮.A l).map (substitute c) * 𝒮.B.map (substitute c))

omit [Fintype γ] [DecidableEq σ] in
theorem regular_iff (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S)
    (ϑ : S) : 𝒮.Regular (algebraMap Ω S ∘ c) t ϑ ↔
      specialise t ϑ (𝒮.W.map (substitute c)) = 0 ∧ specialise t ϑ (denominator 𝒮 c) ≠ 0 := by
  simp [Sheet.Regular, Sheet.coord, denominator, specialise_map, Finset.prod_ne_zero_iff]

def tangency (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω) (i : Fin r) :
    Quantity Ω s := fun S _ _ t ϑ => ∑ l, MvPolynomial.aeval (𝒮.coord (algebraMap Ω S ∘ c) t ϑ) (pderiv l (ρ i)) *
      (𝒮.coord (algebraMap Ω S ∘ c) t ϑ l * 𝒮.logSlope (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l)

omit [Fintype γ] [DecidableEq σ] in
theorem cleared_evalRoot (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → Ω) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Cleared (denominator 𝒮 c) fun S _ _ t ϑ => evalRoot (algebraMap Ω S ∘ c) t ϑ h :=
  (Cleared.specialise (h.map (substitute c))).congr fun _ _ _ t ϑ _ => (specialise_map c t ϑ h).symm

omit [Fintype γ] [DecidableEq σ] in
theorem dvd_denominator (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    (𝒮.A l).map (substitute c) ∣ denominator 𝒮 c ∧ 𝒮.B.map (substitute c) ∣ denominator 𝒮 c := by
  have h := Finset.dvd_prod_of_mem (fun l => (𝒮.A l).map (substitute c) * 𝒮.B.map (substitute c))
    (Finset.mem_univ l)
  exact ⟨((dvd_mul_right _ _).trans h).trans (dvd_mul_left _ _),
    ((dvd_mul_left _ _).trans h).trans (dvd_mul_left _ _)⟩

omit [Fintype γ] [DecidableEq σ] in
theorem cleared_coord (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    Cleared (denominator 𝒮 c) fun S _ _ t ϑ => 𝒮.coord (algebraMap Ω S ∘ c) t ϑ l :=
  ((cleared_evalRoot 𝒮 c (𝒮.A l)).div _ (dvd_denominator 𝒮 c l).2).congr fun _ _ _ t ϑ _ => by
    rw [specialise_map]; rfl

omit [DecidableEq σ] in
theorem cleared_slope (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c z : γ → Ω) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Cleared (denominator 𝒮 c) fun S _ _ t ϑ =>
      𝒮.slope (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) f := by
  have hz : ∀ k : γ ⊕ Fin s, Cleared (denominator 𝒮 c) fun S _ _ _ _ => Sum.elim (algebraMap Ω S ∘ z) 0 k := fun k =>
    (Cleared.specialise (Polynomial.C (MvPolynomial.C (Sum.elim z 0 k)))).congr fun _ _ _ t ϑ _ => by
      cases k <;> simp [specialise]
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), Cleared (denominator 𝒮 c) fun S _ _ t ϑ =>
      ∑ k : γ ⊕ Fin s, Sum.elim (algebraMap Ω S ∘ z) 0 k *
        evalRoot (algebraMap Ω S ∘ c) t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b)) := fun h =>
    Cleared.sum _ _ fun k => (hz k).mul (cleared_evalRoot 𝒮 c _)
  have hW' := (dvd_mul_right ((Polynomial.derivative 𝒮.W).map (substitute c)) _ : _ ∣ denominator 𝒮 c)
  refine ((hd f).sub (((cleared_evalRoot 𝒮 c (Polynomial.derivative f)).mul (hd 𝒮.W)).div _ hW')).congr
    fun _ _ _ t ϑ _ => ?_
  simp only [Sheet.slope, specialise_map]

omit [DecidableEq σ] in
theorem cleared_logSlope (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c z : γ → Ω) (l : σ ⊕ Fin r) :
    Cleared (denominator 𝒮 c) fun S _ _ t ϑ =>
      𝒮.logSlope (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l :=
  (((cleared_slope 𝒮 c z (𝒮.A l)).div _ (dvd_denominator 𝒮 c l).1).sub
    ((cleared_slope 𝒮 c z 𝒮.B).div _ (dvd_denominator 𝒮 c l).2)).congr fun _ _ _ t ϑ _ => by
      simp only [Sheet.logSlope, specialise_map]

omit [DecidableEq σ] in
theorem cleared_tangency (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω)
    (i : Fin r) : Cleared (denominator 𝒮 c) (tangency 𝒮 ρ c z i) :=
  Cleared.sum _ _ fun l => (Cleared.aeval _ _ (cleared_coord 𝒮 c)).mul
    ((cleared_coord 𝒮 c l).mul (cleared_logSlope 𝒮 c z l))

end TangentialDirections

namespace TangentialDirections

theorem specialise_generic {Ω : Type} [Field Ω] {s : ℕ} (ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
    (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    specialise (fun j => algebraMap (MvPolynomial (Fin s) Ω) _ (X j)) ϑ p = Polynomial.aeval ϑ p := by
  rw [Polynomial.aeval_def, specialise, Polynomial.coe_eval₂RingHom]
  congr 1
  exact congrArg AlgHom.toRingHom
    (MvPolynomial.aeval_unique (IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) _)).symm

theorem algebraicIndependent_generic (Ω : Type) [Field Ω] (s : ℕ) : AlgebraicIndependent Ω
    fun j : Fin s => algebraMap (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
      (X j) := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) Ω)
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) Ω) (FractionRing (MvPolynomial (Fin s) Ω)), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) Ω))
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))).injective.comp (IsFractionRing.injective _ _)
  exact (MvPolynomial.algebraicIndependent_X (Fin s) Ω).map'
    (f := IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))))
    hinj

end TangentialDirections

open TangentialDirections in
theorem tangentialDirectionsOf : TangentialDirectionsOf := by
  intro duals hext hslope hroots γ σ Ω _ _ _ _ _ _ s r 𝒮 ρ e c κ hc D hfg hvalid S' _ _ t ϑ hreg i
  let z : γ → Ω := fun k => (D ⟨c k, hc k⟩ : Ω)
  obtain ⟨n, p, hp⟩ := cleared_tangency 𝒮 ρ c z i
  let L := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))
  let T : Fin s → L := fun j => algebraMap (MvPolynomial (Fin s) Ω) L (X j)
  obtain ⟨d, hdκ, hdT⟩ := exists_derivation_extension duals hext T (algebraicIndependent_generic Ω s) κ hfg D
  have hgen : ∀ ϑ' : L, Polynomial.aeval ϑ' (𝒮.W.map (substitute c)) = 0 →
      Polynomial.aeval ϑ' (p * denominator 𝒮 c) = 0 := by
    intro ϑ' hW
    rw [← specialise_generic] at hW ⊢
    by_cases hu : specialise T ϑ' (denominator 𝒮 c) = 0
    · rw [map_mul, hu, mul_zero]
    have hreg' := (regular_iff 𝒮 c T ϑ').2 ⟨hW, hu⟩
    have htan := tangential_of_derivation hslope 𝒮 ρ (algebraMap Ω L ∘ c) T ϑ' (algebraMap Ω L ∘ z) d
      (fun k => by
        simpa [IsScalarTower.algebraMap_apply κ Ω L] using hdκ ⟨c k, hc k⟩)
      hdT hreg' (hvalid L T ϑ' hreg').1 i
    have h := hp L T ϑ' hu
    rw [show tangency 𝒮 ρ c z i L T ϑ' = 0 from htan, mul_zero] at h
    rw [map_mul, ← h, zero_mul]
  obtain ⟨hW, hu⟩ := (regular_iff 𝒮 c t ϑ).1 hreg
  have hP := hroots Ω s _ _ (𝒮.monic.map _) hgen S' t ϑ hW
  have hp0 : specialise t ϑ p = 0 := by
    have : specialise t ϑ (p * denominator 𝒮 c) = 0 := hP
    simpa [hu] using this
  have h := hp S' t ϑ hu
  rw [hp0] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hu)

end AbcNumberFields.Extra.Towers.Normal
