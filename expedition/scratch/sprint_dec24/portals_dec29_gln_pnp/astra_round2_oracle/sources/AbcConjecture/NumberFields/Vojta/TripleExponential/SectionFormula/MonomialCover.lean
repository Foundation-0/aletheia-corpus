module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula
import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.PolynomialSize

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate AbcNumberFields.V.Taylor
    AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcFoundations.JetTheory (Kb)

section Sizes
variable {σ : Type}

private def coeffNorm (q : Polynomial (MvPolynomial σ ℤ)) : ℕ := ∑ k ∈ q.support, l1Norm (q.coeff k)

private theorem coeffNorm_eq_of_subset {q : Polynomial (MvPolynomial σ ℤ)} {t : Finset ℕ}
    (h : q.support ⊆ t) : coeffNorm q = ∑ k ∈ t, l1Norm (q.coeff k) := by
  unfold coeffNorm
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.1 hk, l1Norm_zero]

private theorem l1Norm_coeff_le (q : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    l1Norm (q.coeff k) ≤ coeffNorm q := by
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => l1Norm (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk, l1Norm_zero]
    exact Nat.zero_le _

private theorem coeffNorm_add_le (p q : Polynomial (MvPolynomial σ ℤ)) :
    coeffNorm (p + q) ≤ coeffNorm p + coeffNorm q := by
  classical
  rw [coeffNorm_eq_of_subset (Polynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeffNorm_eq_of_subset (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeffNorm_eq_of_subset (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact l1Norm_add_le _ _

private theorem coeffNorm_sum_le {ι : Type} (t : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    coeffNorm (∑ i ∈ t, f i) ≤ ∑ i ∈ t, coeffNorm (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem coeffNorm_monomial (n : ℕ) (P : MvPolynomial σ ℤ) :
    coeffNorm (Polynomial.monomial n P) ≤ l1Norm P := by
  classical
  rw [coeffNorm_eq_of_subset (Polynomial.support_monomial_subset n P), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem coeffNorm_mul_le (p q : Polynomial (MvPolynomial σ ℤ)) :
    coeffNorm (p * q) ≤ coeffNorm p * coeffNorm q := by
  calc coeffNorm (p * q)
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, l1Norm (p.coeff i) * l1Norm (q.coeff j) := by
        rw [Polynomial.mul_eq_sum_sum]
        refine (coeffNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Polynomial.sum_def]
        refine (coeffNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact (coeffNorm_monomial _ _).trans (l1Norm_mul_le _ _)
    _ = coeffNorm p * coeffNorm q := by unfold coeffNorm; rw [Finset.sum_mul_sum]

private def Sized (d t w : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ d ∧ (∀ k, (q.coeff k).totalDegree ≤ t) ∧ coeffNorm q ≤ 2 ^ w

private theorem Sized.mono {d t w d' t' w' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized d t
    w q)
    (hd : d ≤ d') (ht : t ≤ t') (hw : w ≤ w') : Sized d' t' w' q :=
  ⟨h.1.trans hd, fun k => (h.2.1 k).trans ht, h.2.2.trans (Nat.pow_le_pow_right two_pos hw)⟩

private theorem Sized.mul {d t w d' t' w' : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)} (h : Sized d t
    w p)
    (h' : Sized d' t' w' q) : Sized (d + d') (t + t') (w + w') (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1), fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    exact totalDegree_finsetSum_le fun x _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (h.2.1 _) (h'.2.1 _))
  · rw [pow_add]
    exact (coeffNorm_mul_le p q).trans (Nat.mul_le_mul h.2.2 h'.2.2)

private theorem sized_C {t w : ℕ} {P : MvPolynomial σ ℤ} (ht : P.totalDegree ≤ t) (hw : l1Norm P ≤
    2 ^ w) :
    Sized 0 t w (Polynomial.C P) := by
  refine ⟨(Polynomial.natDegree_C P).le, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    exacts [ht, by simp]
  · rw [← Polynomial.monomial_zero_left]
    exact (coeffNorm_monomial 0 P).trans hw

private theorem Sized.pow {d t w : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized d t w q) (n :
    ℕ) :
    Sized (n * d) (n * t) (n * w) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← Polynomial.C_1]
    simpa using sized_C (σ := σ) (t := 0) (w := 0) (P := 1) (by simp) (by rw [l1Norm_one]; simp)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (Nat.succ_mul n d).ge (Nat.succ_mul n t).ge (Nat.succ_mul n w).ge

private theorem sized_of_boundedPoly {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : BoundedPoly g
    q) :
    Sized g g (2 * g) q := by
  refine ⟨h.1, fun k => (h.2 k).1, ?_⟩
  calc coeffNorm q = ∑ k ∈ Finset.range (g + 1), l1Norm (q.coeff k) :=
        coeffNorm_eq_of_subset fun k hk => Finset.mem_range.2
          (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans h.1))
    _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (h.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem Sized.boundedPoly {d t w B : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : Sized d t
    w q)
    (hd : d ≤ B) (ht : t ≤ B) (hw : w ≤ B) : BoundedPoly B q :=
  ⟨h.1.trans hd, fun k => ⟨(h.2.1 k).trans ht,
    ((l1Norm_coeff_le q k).trans h.2.2).trans (Nat.pow_le_pow_right two_pos hw)⟩⟩

private theorem l1Norm_rename_le {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) :
    l1Norm (rename f P) ≤ l1Norm P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (l1Norm_sum_le _ _).trans ?_
  change _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs
  exact Finset.sum_le_sum fun a _ => by rw [rename_monomial, l1Norm_monomial]

private theorem Sized.map_rename {τ : Type} (e : σ → τ) {d t w : ℕ} {q : Polynomial (MvPolynomial σ
    ℤ)}
    (h : Sized d t w q) : Sized d t w (q.map (rename e).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans h.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (totalDegree_rename_le _ _).trans (h.2.1 k)
  · refine le_trans ?_ h.2.2
    rw [coeffNorm_eq_of_subset (Polynomial.support_map_subset _ q)]
    exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_map]; exact l1Norm_rename_le _ _

private theorem l1Norm_X (i : σ) : l1Norm (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, l1Norm_monomial]
  rfl

end Sizes

section Construction
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ}

private def liftVar (η : Type) : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ η) := Sum.map id Sum.inl

private def liftPoly (η : Type) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  q.map (rename (liftVar η)).toRingHom

private def unitMono (k : η → ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ := ∏ j, X (Sum.inr (Sum.inr j))
    ^ k j

private def coverDen (η : Type) [Fintype η] (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ :=
  rename (liftVar η) dl ^ (g + 2) * unitMono (fun _ => g * g + g + 1)

private def numer (𝓜 : Model γ s Φ Unit) (g : ℕ) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  liftPoly η (𝓜.el φ₁) ^ a₁ * liftPoly η (𝓜.el φ₂) ^ a₂ *
    Polynomial.C (rename (liftVar η) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
      unitMono fun j => (k j + (g * g + g + 1 : ℕ)).toNat)

private def monomialCoverOf (𝓜 : Model γ s Φ Unit) (𝒞 : Classes Φ η ψ ζ) (b D g : ℕ) :
    Cover γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ) where
  D := coverDen η 𝓜.dl g
  W := liftPoly η 𝓜.W
  z f := Sum.elim (fun i => (𝒞.z f.1 i).elim 0 fun μ => numer 𝓜 g μ.1 1 μ.1 0 μ.2)
    fun o => o.elim (numer 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) fun φ => numer 𝓜 g φ 1 (𝓜.inv f.2) 1 0
  β f := numer 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j
  monic := 𝓜.monic.1.map _

section Values
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ η → S)

omit [Fintype η] in
private theorem evalAt_rename_liftVar (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalAt c x (rename (liftVar η) P) = evalAt c (fun l => x (.inl l)) P := by
  have h : Sum.elim c x ∘ liftVar η = Sum.elim c fun l => x (.inl l) := by
    funext i
    rcases i with i | i <;> rfl
  simp only [evalAt, coe_eval₂Hom, eval₂_rename, h]

omit [Fintype η] in
private theorem evalRoot_liftPoly (Θ : S) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalRoot c x Θ (liftPoly η q) = evalRoot c (fun l => x (.inl l)) Θ q := by
  unfold evalRoot liftPoly
  rw [Polynomial.eval₂_map, show (evalAt c x).comp (rename (liftVar η)).toRingHom =
    evalAt c (fun l => x (.inl l)) from RingHom.ext fun P => evalAt_rename_liftVar c x P]

private theorem evalAt_unitMono (k : η → ℕ) : evalAt c x (unitMono k) = ∏ j, x (.inr j) ^ k j := by
  simp only [unitMono, map_prod, map_pow, evalAt, eval₂Hom_X', Sum.elim_inr]

private theorem evalAt_coverDen (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    evalAt c x (coverDen η dl g) =
      evalAt c (fun l => x (.inl l)) dl ^ (g + 2) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
  rw [coverDen, map_mul, map_pow, evalAt_rename_liftVar, evalAt_unitMono]

omit [Fintype η] in
private theorem evalRoot_mul (Θ : S) (p q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) :
    evalRoot c x Θ (p * q) = evalRoot c x Θ p * evalRoot c x Θ q := Polynomial.eval₂_mul _ _

omit [Fintype η] in
private theorem evalRoot_pow (Θ : S) (p : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) (n : ℕ) :
    evalRoot c x Θ (p ^ n) = evalRoot c x Θ p ^ n := Polynomial.eval₂_pow _ _ _

omit [Fintype η] in
private theorem evalRoot_C (Θ : S) (P : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :
    evalRoot c x Θ (Polynomial.C P) = evalAt c x P := Polynomial.eval₂_C _ _

variable (u : η → Sˣ) (hx : ∀ j, x (.inr j) = u j) (Θ : S) (v : Φ → S)
include hx

omit [Fintype η] in
private theorem unit_zpow_mul {M : ℕ} (k : η → ℤ) (hk : ∀ j, 0 ≤ k j + M) (j : η) :
    ((u j ^ k j : Sˣ) : S) * x (.inr j) ^ M = x (.inr j) ^ (k j + M).toNat := by
  rw [hx, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (hk j)]

private theorem evalRoot_numer (𝓜 : Model γ s Φ Unit) (g : ℕ)
    (hv : ∀ f, evalAt c (fun l => x (.inl l)) 𝓜.dl * v f = evalRoot c (fun l => x (.inl l)) Θ (𝓜.el
        f))
    (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, 0 ≤ k j + (g * g + g + 1 : ℕ)) :
    evalRoot c x Θ (numer 𝓜 g φ₁ a₁ φ₂ a₂ k) =
      evalAt c x (coverDen η 𝓜.dl g) * (v φ₁ ^ a₁ * v φ₂ ^ a₂ * ((∏ j, u j ^ k j : Sˣ) : S)) := by
  have hprod : ∏ j, x (.inr j) ^ (k j + (g * g + g + 1 : ℕ)).toNat =
      ((∏ j, u j ^ k j : Sˣ) : S) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (unit_zpow_mul x u hx k hk j).symm
  have hK : evalAt c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2) =
      evalAt c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
        evalAt c (fun l => x (.inl l)) 𝓜.dl ^ a₁ * evalAt c (fun l => x (.inl l)) 𝓜.dl ^ a₂ := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [numer, evalRoot_mul, evalRoot_mul, evalRoot_pow, evalRoot_pow, evalRoot_C, evalRoot_liftPoly,
    evalRoot_liftPoly, map_mul, map_pow, evalAt_rename_liftVar, evalAt_unitMono, evalAt_coverDen, ←
        hv, ← hv,
    hprod, hK]
  ring

variable [Fintype ψ] [Fintype ζ]

private theorem evalRoot_coverBeta (𝓜 : Model γ s Φ Unit) (𝒞 : Classes Φ η ψ ζ) {b D g : ℕ} (h𝒞 :
    𝒞.Size g)
    (hbD : b + D ≤ g)
    (hv : ∀ f, evalAt c (fun l => x (.inl l)) 𝓜.dl * v f = evalRoot c (fun l => x (.inl l)) Θ (𝓜.el
        f))
    (f : ψ × Φ) :
    evalRoot c x Θ ((monomialCoverOf 𝓜 𝒞 b D g).β f) =
      evalAt c x (coverDen η 𝓜.dl g) * 𝒞.gainTop b D v u f := by
  have hk : ∀ j, 0 ≤ (b : ℤ) * (𝒞.β f.1).2 j + (g * g + g + 1 : ℕ) := by
    intro j
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  have hpow : ((∏ j, u j ^ (𝒞.β f.1).2 j : Sˣ) ^ b) = ∏ j, u j ^ ((b : ℤ) * (𝒞.β f.1).2 j) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  change evalRoot c x Θ (numer 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j) = _
  rw [evalRoot_numer c x u hx Θ v 𝓜 g hv _ _ _ _ _ (by omega) hk]
  unfold Classes.gainTop Classes.gain monoVal
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hpow]
  ring

private theorem evalRoot_coverZ (𝓜 : Model γ s Φ Unit) (𝒞 : Classes Φ η ψ ζ) {b D g : ℕ} (h𝒞 :
    𝒞.Size g)
    (hv : ∀ f, evalAt c (fun l => x (.inl l)) 𝓜.dl * v f = evalRoot c (fun l => x (.inl l)) Θ (𝓜.el
        f))
    (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    evalRoot c x Θ ((monomialCoverOf 𝓜 𝒞 b D g).z f i) =
      evalAt c x (coverDen η 𝓜.dl g) * 𝒞.entryTop 𝓜.inv v u f i := by
  have h0 : ∀ j, 0 ≤ (0 : η → ℤ) j + (g * g + g + 1 : ℕ) := fun j => by
    rw [Pi.zero_apply, zero_add]
    exact Int.natCast_nonneg _
  rcases i with i | o
  · change evalRoot c x Θ ((𝒞.z f.1 i).elim 0 fun μ => numer 𝓜 g μ.1 1 μ.1 0 μ.2) = _ * 𝒞.entry v u
      f.1 i
    unfold Classes.entry
    cases hz : 𝒞.z f.1 i with
    | none => simp [evalRoot]
    | some μ =>
      have hk : ∀ j, 0 ≤ μ.2 j + (g * g + g + 1 : ℕ) := by
        intro j
        have := (h𝒞.2 f.1 j).2 i μ hz
        have : g ≤ g * g + g + 1 := by omega
        omega
      simp only [Option.elim]
      rw [evalRoot_numer c x u hx Θ v 𝓜 g hv _ _ _ _ _ (by omega) hk, monoVal]
      ring
  · cases o with
    | none =>
      change evalRoot c x Θ (numer 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) = _ * (1 * v (𝓜.inv f.2))
      rw [evalRoot_numer c x u hx Θ v 𝓜 g hv _ _ _ _ _ (by omega) h0]
      simp
    | some φ =>
      change evalRoot c x Θ (numer 𝓜 g φ 1 (𝓜.inv f.2) 1 0) = _ * (v φ * v (𝓜.inv f.2))
      rw [evalRoot_numer c x u hx Θ v 𝓜 g hv _ _ _ _ _ (by omega) h0]
      simp

end Values
end Construction

section Bounds
variable {γ Φ η ψ ζ : Type} [Fintype γ] [Fintype Φ] [Fintype η] {s : ℕ}

omit [Fintype γ] [Fintype Φ] in
private theorem unitMono_totalDegree_le (k : η → ℕ) :
    (unitMono (γ := γ) (s := s) k).totalDegree ≤ ∑ j, k j :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one]))

omit [Fintype γ] [Fintype Φ] in
private theorem unitMono_l1Norm_le (k : η → ℕ) : l1Norm (unitMono (γ := γ) (s := s) k) ≤ 1 :=
  (l1Norm_prod_le _ _).trans ((Finset.prod_le_prod fun j _ =>
    (l1Norm_pow_le _ _).trans (by rw [l1Norm_X, one_pow])).trans (by rw [Finset.prod_const_one]))

private theorem den_part (𝓜 : Model γ s Φ Unit) {g : ℕ} (h𝓜 : ModelBounded g 𝓜) (r : ℕ) (k : η → ℕ)
    :
    (rename (liftVar η) 𝓜.dl ^ r * unitMono k).totalDegree ≤ r * g + ∑ j, k j ∧
      l1Norm (rename (liftVar η) 𝓜.dl ^ r * unitMono k) ≤ 2 ^ (r * g) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ((totalDegree_rename_le _ _).trans h𝓜.2.1.1))) (unitMono_totalDegree_le
        k)), ?_⟩
  calc _ ≤ l1Norm (rename (liftVar η) 𝓜.dl ^ r) * l1Norm (unitMono (γ := γ) (s := s) k) :=
      l1Norm_mul_le _ _
    _ ≤ (2 ^ g) ^ r * 1 := Nat.mul_le_mul ((l1Norm_pow_le _ _).trans
        (Nat.pow_le_pow_left ((l1Norm_rename_le _ _).trans h𝓜.2.1.2) r)) (unitMono_l1Norm_le k)
    _ = 2 ^ (r * g) := by rw [mul_one, ← pow_mul, mul_comm]

private theorem sized_numer (𝓜 : Model γ s Φ Unit) {g : ℕ} (h𝓜 : ModelBounded g 𝓜) (φ₁ : Φ) (a₁ : ℕ)
    (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    Sized (a₁ * g + a₂ * g + 0)
      (a₁ * g + a₂ * g + ((g + 2 - a₁ - a₂) * g + ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat))
      (a₁ * (2 * g) + a₂ * (2 * g) + (g + 2 - a₁ - a₂) * g) (numer 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hel : ∀ f, Sized g g (2 * g) (liftPoly η (𝓜.el f)) := fun f =>
    (sized_of_boundedPoly (h𝓜.2.2.2.1 f)).map_rename _
  have hC := den_part 𝓜 h𝓜 (g + 2 - a₁ - a₂) fun j => (k j + (g * g + g + 1 : ℕ)).toNat
  exact (((hel φ₁).pow a₁).mul ((hel φ₂).pow a₂)).mul (sized_C hC.1 hC.2)

private theorem numer_boundedPoly (𝓜 : Model γ s Φ Unit) {g : ℕ} (h𝓜 : ModelBounded g 𝓜)
    (hη : Fintype.card η ≤ g) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, (k j).natAbs ≤ g * g + g + 1) :
    BoundedPoly (8 * (g + 2) ^ 3) (numer 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hsum : ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat ≤ g * (2 * (g * g + g + 1)) :=
    calc _ ≤ ∑ _j : η, 2 * (g * g + g + 1) := Finset.sum_le_sum fun j _ => by have := hk j; omega
      _ = Fintype.card η * (2 * (g * g + g + 1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hη
  have hA : a₁ * g + a₂ * g ≤ (g + 2) * g := by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha
  have hR : (g + 2 - a₁ - a₂) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have hA2 : a₁ * (2 * g) + a₂ * (2 * g) = 2 * (a₁ * g + a₂ * g) := by ring
  have hP : (g + 2) * g + (g + 2) * g + g * (2 * (g * g + g + 1)) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  have hP' : 3 * ((g + 2) * g) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  refine (sized_numer 𝓜 h𝓜 φ₁ a₁ φ₂ a₂ k).boundedPoly ?_ ?_ ?_ <;> omega

private theorem coverDen_bounded (𝓜 : Model γ s Φ Unit) {g : ℕ} (h𝓜 : ModelBounded g 𝓜)
    (hη : Fintype.card η ≤ g) : Bounded (8 * (g + 2) ^ 3) (coverDen η 𝓜.dl g) := by
  have h := den_part (η := η) 𝓜 h𝓜 (g + 2) fun _ => g * g + g + 1
  have hsum : ∑ _j : η, (g * g + g + 1) ≤ g * (g * g + g + 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hη
  have hP : (g + 2) * g + g * (g * g + g + 1) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  exact ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by nlinarith))⟩

end Bounds

private theorem boundedPoly_mono {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h :
    BoundedPoly a q)
    (hab : a ≤ b) : BoundedPoly b q :=
  ⟨h.1.trans hab, fun k => ⟨(h.2 k).1.trans hab, (h.2 k).2.trans (Nat.pow_le_pow_right two_pos
      hab)⟩⟩

private theorem bound_le {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g : ℕ) : 8 * (g + 2) ^ 3 ≤ G' g
    := by
  obtain ⟨⟨hmono, hfair⟩, hiter⟩ := h
  have hself : ∀ y, y ≤ G y := fun y =>
    le_trans (by unfold fair; exact le_trans (by omega) (Nat.le_self_pow (by positivity) (a + y +
        2)))
      (hfair y)
  have hit : ∀ n y, y ≤ G^[n] y := by
    intro n y
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hself _)
  have h8 : 8 ≤ (g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by
      omega) 3)
  have h6 : 6 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by
      omega) 2)
  calc 8 * (g + 2) ^ 3 ≤ (g + 2) ^ 3 * (g + 2) ^ 3 := Nat.mul_le_mul_right _ h8
    _ = (g + 2) ^ 6 := by ring
    _ ≤ (g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) h6
    _ ≤ fair a g := Nat.pow_le_pow_left (by omega) _
    _ ≤ G g := hfair g
    _ ≤ G (G^[8] g) := hmono (hit 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := hiter g

theorem monomialCover_holds : Leaf MonomialCover := by
  intro a G G' hstep γ Φ η ψ ζ _ _ _ _ _ s 𝓜 𝒞 b D g h𝓜 h𝒞 hbD
  have hN := bound_le hstep g
  have hη : Fintype.card η ≤ g := by have := h𝒞.1; omega
  refine ⟨monomialCoverOf 𝓜 𝒞 b D g, ⟨?_, ?_, fun f i => ?_, fun f => ?_⟩, ?_, ?_, ?_⟩
  · have h := coverDen_bounded 𝓜 h𝓜 hη
    exact ⟨h.1.trans hN, h.2.trans (Nat.pow_le_pow_right two_pos hN)⟩
  · have hg : 2 * g ≤ G' g :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 2); omega) hN
    exact ((sized_of_boundedPoly h𝓜.2.2.1).map_rename _).boundedPoly (by omega) (by omega) hg
  · refine boundedPoly_mono ?_ hN
    rcases i with i | _ | φ
    · change BoundedPoly _ ((𝒞.z f.1 i).elim 0 fun μ => numer 𝓜 g μ.1 1 μ.1 0 μ.2)
      cases hz : 𝒞.z f.1 i with
      | none => exact ⟨by simp, fun k => ⟨by simp, by simp⟩⟩
      | some μ =>
        refine numer_boundedPoly 𝓜 h𝓜 hη _ _ _ _ _ (by omega) fun j => ?_
        have := (h𝒞.2 f.1 j).2 i μ hz
        omega
    · exact numer_boundedPoly 𝓜 h𝓜 hη _ _ _ _ _ (by omega) fun j => by simp
    · exact numer_boundedPoly 𝓜 h𝓜 hη _ _ _ _ _ (by omega) fun j => by simp
  · refine boundedPoly_mono (numer_boundedPoly 𝓜 h𝓜 hη _ _ _ _ _ (by omega) fun j => ?_) hN
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  · intro I hI S _ c x Θ hc hD hW
    have hdl : evalAt c (fun l => x (.inl l)) 𝓜.dl ≠ 0 := by
      intro h0
      apply hD
      change evalAt c x (coverDen η 𝓜.dl g) = 0
      rw [evalAt_coverDen, h0, zero_pow (by omega), zero_mul]
    have hW' : evalRoot c (fun l => x (.inl l)) Θ 𝓜.W = 0 := (evalRoot_liftPoly c x Θ
        𝓜.W).symm.trans hW
    obtain ⟨h1, -⟩ := hI S c _ Θ (fun f => evalRoot c (fun l => x (.inl l)) Θ (𝓜.el f) /
      evalAt c (fun l => x (.inl l)) 𝓜.dl) hc (isUnit_iff_ne_zero.2 hdl) hW' fun f =>
          mul_div_cancel₀ _ hdl
    change evalRoot c x Θ (Polynomial.derivative (liftPoly η 𝓜.W)) ≠ 0
    rw [liftPoly, Polynomial.derivative_map, ← liftPoly, evalRoot_liftPoly]
    exact h1.ne_zero
  · intro p _ n e c hfam
    obtain ⟨m, A, P, h, hh, hdeg, hAP, hsum⟩ := hfam
    choose R hR hRP using fun i => (hAP i).2
    refine ⟨m, A, R, h, hh, hdeg, fun i => ⟨(hAP i).1, hR i⟩, ?_⟩
    intro S _ _ _ x Θ β Z c' hD hW hZ hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (Kb p) S).injective p
    have hDu : IsUnit (evalAt c' x (coverDen η 𝓜.dl g)) := WittVector.isUnit_of_coeff_zero_ne_zero
        _ hD
    have hDu' := hDu
    rw [evalAt_coverDen] at hDu'
    have hdl : IsUnit (evalAt c' (fun l => x (.inl l)) 𝓜.dl) :=
      isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self _ (show g + 2 ≠ 0 by omega)) _) hDu'
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => isUnit_of_dvd_unit (dvd_mul_of_dvd_right
      ((dvd_pow_self (x (.inr j)) (show g * g + g + 1 ≠ 0 by omega)).trans (Finset.dvd_prod_of_mem
          (fun j => x (.inr j) ^ (g * g + g + 1)) (Finset.mem_univ j))) _) hDu'
    let u : η → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    let v : Pt p Φ S := fun f => ↑hdl.unit⁻¹ * evalRoot c' (fun l => x (.inl l)) Θ (𝓜.el f)
    have hv : ∀ f, evalAt c' (fun l => x (.inl l)) 𝓜.dl * v f =
        evalRoot c' (fun l => x (.inl l)) Θ (𝓜.el f) := fun f => by
      simp only [v]
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
    have hpt : WittPoint 𝓜 p c (fun l => x (.inl l)) Θ v :=
      ⟨hdl, (evalRoot_liftPoly c' x Θ 𝓜.W).symm.trans hW, hv⟩
    refine ⟨fun i => ev (Kb p) _ v (P i), fun i f => ?_, hsum S _ Θ v hpt⟩
    change ev (Kb p) _ v (P i) = _
    rw [hRP i f S _ Θ v u hpt]
    have hβf : β f = 𝒞.gainTop b D v u f :=
      hDu.mul_left_cancel ((hβ f).trans (evalRoot_coverBeta c' x u hx Θ v 𝓜 𝒞 h𝒞 hbD hv f))
    have hZi : ∀ i, Z f i = 𝒞.entryTop 𝓜.inv v u f i := fun i => by
      have h1 : evalAt c' x (coverDen η 𝓜.dl g) * Z f i = evalRoot c' x Θ ((monomialCoverOf 𝓜 𝒞 b D
          g).z f i) :=
        hZ f i
      rw [evalRoot_coverZ c' x u hx Θ v 𝓜 𝒞 h𝒞 hv f i] at h1
      exact hDu.mul_left_cancel h1
    have hZf : Z f = 𝒞.entryTop 𝓜.inv v u f := funext hZi
    rw [hβf, hZf]
  · intro F _ c t ϑ v u hP x
    have hdl : evalAt c t 𝓜.dl ≠ 0 := hP.1.ne_zero
    have hx : ∀ j, x (.inr j) = u j := fun j => rfl
    have hv : ∀ f, evalAt c (fun l => x (.inl l)) 𝓜.dl * v f =
        evalRoot c (fun l => x (.inl l)) ϑ (𝓜.el f) := hP.2.2
    have hD0 : evalAt c x (coverDen η 𝓜.dl g) ≠ 0 := by
      rw [evalAt_coverDen]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by rw [hx]; exact (u j).ne_zero))
    refine ⟨hD0, (evalRoot_liftPoly c x ϑ 𝓜.W).trans hP.2.1, fun f i => ?_, fun f => ?_⟩
    · rw [evalRoot_coverZ c x u hx ϑ v 𝓜 𝒞 h𝒞 hv f i]
      exact mul_div_cancel_left₀ _ hD0
    · rw [evalRoot_coverBeta c x u hx ϑ v 𝓜 𝒞 h𝒞 hbD hv f]
      exact mul_div_cancel_left₀ _ hD0

end AbcNumberFields.V.Four
