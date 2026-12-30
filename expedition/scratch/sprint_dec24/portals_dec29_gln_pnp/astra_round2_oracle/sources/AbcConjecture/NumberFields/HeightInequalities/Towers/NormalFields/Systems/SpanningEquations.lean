module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Statements
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.BorderedDeterminant
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Slopes
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Systems
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws
open AbcNumberFields.Extra.Towers.Normal.Slopes (logSlope_elim logSlope_elim_sum logNum eval_logNum sized_logNum
  evalRoot_lift sized_lift)
open AbcNumberFields.Extra.Towers.Normal.ThetaSize (Sized sized_derivative)
open Fintype (card)
open scoped Matrix

namespace SpanningEquations

section Subst
variable {π : Type} {s : ℕ}

def subst (pt : Fin s → π) (θ : π) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) →+* MvPolynomial π ℤ :=
  Polynomial.eval₂RingHom (rename (Sum.elim id pt)).toRingHom (X θ)

theorem aeval_subst {S : Type} [CommRing S] (pt : Fin s → π) (θ : π) (q : π → S)
    (f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)) :
    aeval q (subst pt θ f) = evalRoot q (q ∘ pt) (q θ) f := by
  rw [subst, Polynomial.coe_eval₂RingHom, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, evalRoot]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun m => by simp [evalAt]) fun i => ?_
    rcases i with k | j <;> simp [evalAt]
  · simp

theorem bounded_subst (pt : Fin s → π) (θ : π) {d b : ℕ} {f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)}
    (hf : Sized d b f) : Bounded (b + 2 * d + 1) (subst pt θ f) := by
  rw [subst, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf.1)]
  have := bounded_sum (Finset.range (d + 1))
    (fun k => (rename (Sum.elim id pt)).toRingHom (f.coeff k) * X θ ^ k) fun k hk =>
      bounded_mono (g' := b + d) (by have := Finset.mem_range.mp hk; omega)
        (bounded_mul (bounded_rename (hf.2 k) _) (bounded_pow (bounded_X θ) k))
  rw [Finset.card_range] at this
  exact bounded_mono (by omega) this

end Subst

section Field
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [Field S] {s r : ℕ}
  (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype γ] in
theorem regular_iff : 𝒮.Regular c t ϑ ↔ evalRoot c t ϑ 𝒮.W = 0 ∧
    evalRoot c t ϑ (Polynomial.derivative 𝒮.W) * ∏ l, (evalRoot c t ϑ (𝒮.A l) * evalRoot c t ϑ 𝒮.B) ≠ 0 := by
  simp only [Sheet.Regular, Sheet.coord, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

def colSlope (z : Fin (card σ) → γ → S) (p : Fin (card σ) ⊕ Fin s) (l : σ ⊕ Fin r) : S :=
  p.elim (fun b => 𝒮.logSlope c t ϑ (Sum.elim (z b) 0) l) fun j => 𝒮.logSlope c t ϑ (Sum.elim 0 (Pi.single j 1)) l

theorem logSlope_eq_sum (z : Fin (card σ) → γ → S) (y : Fin s → S) (y' : Fin (card σ) → S) (l : σ ⊕ Fin r) :
    𝒮.logSlope c t ϑ (Sum.elim (∑ b, y' b • z b) y) l = ∑ p, colSlope 𝒮 c t ϑ z p l * Sum.elim y' y p := by
  rw [logSlope_elim, logSlope_elim_sum, Fintype.sum_sum_type]
  simp only [colSlope, Sum.elim_inl, Sum.elim_inr, mul_comm]

theorem spanning_iff (z : Fin (card σ) → γ → S) : 𝒮.Spanning c t ϑ z ↔
    ∀ v : σ → S, ∃ x, (Matrix.of fun i p => colSlope 𝒮 c t ϑ z p (.inl i)) *ᵥ x = v := by
  constructor
  · intro h v
    obtain ⟨y, y', hy⟩ := h v
    refine ⟨Sum.elim y' y, funext fun i => ?_⟩
    rw [hy i, logSlope_eq_sum]
    simp [Matrix.mulVec, dotProduct]
  · intro h v
    obtain ⟨x, hx⟩ := h v
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [logSlope_eq_sum, ← hx, Sum.elim_comp_inl_inr]
    simp [Matrix.mulVec, dotProduct]

omit [Fintype γ] [Fintype σ] in
theorem surjective_iff_of_scale {κ : Type} [Fintype κ] (M : Matrix σ κ S) (δ : σ → S) (hδ : ∀ i, δ i ≠ 0) :
    (∀ v : σ → S, ∃ x, M *ᵥ x = v) ↔ ∀ v : σ → S, ∃ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = v := by
  have key : ∀ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = fun i => δ i * (M *ᵥ x) i := by
    intro x; funext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  constructor
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => v i / δ i
    refine ⟨x, ?_⟩
    rw [key, hx]
    funext i
    field_simp [hδ i]
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => δ i * v i
    refine ⟨x, funext fun i => ?_⟩
    have := congrFun hx i
    rw [key] at this
    exact mul_left_cancel₀ (hδ i) this

end Field

section Poly
variable {γ σ : Type} [Fintype σ] {s r n : ℕ}

abbrev FurtherIdx (σ : Type) [Fintype σ] (s : ℕ) : Type := Unit ⊕ ((Fin (card σ) ⊕ Fin s) × σ)

abbrev VarIdx (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type := γ ⊕ (WitnessIdx γ σ s r n ⊕ FurtherIdx σ s)

def pointVar : Fin s → VarIdx γ σ s r n := fun j => .inr (.inl (.inr (.inr (.inl j))))

def rootVar : VarIdx γ σ s r n := .inr (.inl (.inr (.inr (.inr ()))))

def colDir : Fin (card σ) ⊕ Fin s → γ ⊕ Fin s → MvPolynomial (VarIdx γ σ s r n ⊕ Fin s) ℤ :=
  Sum.elim (fun b => Sum.elim (fun k => X (.inl (.inr (.inl (.inl (b, k)))))) 0) fun j => Sum.elim 0 (Pi.single j 1)

def entry [Fintype γ] (𝒮 : Sheet γ s (σ ⊕ Fin r)) (i : σ) (p : Fin (card σ) ⊕ Fin s) :
    MvPolynomial (VarIdx γ σ s r n) ℤ :=
  subst pointVar rootVar (logNum 𝒮 Sum.inl (colDir p) (.inl i))

def denom (𝒮 : Sheet γ s (σ ⊕ Fin r)) : MvPolynomial (VarIdx γ σ s r n) ℤ :=
  subst pointVar rootVar (Slopes.lift Sum.inl (Polynomial.derivative 𝒮.W) *
    ∏ l, (Slopes.lift Sum.inl (𝒮.A l) * Slopes.lift Sum.inl 𝒮.B))

def eqns [Fintype γ] [DecidableEq σ] (𝒮 : Sheet γ s (σ ⊕ Fin r)) :
    Unit ⊕ Unit ⊕ (σ × σ) → MvPolynomial (VarIdx γ σ s r n) ℤ
  | .inl _ => subst pointVar rootVar (Slopes.lift Sum.inl 𝒮.W)
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) * denom 𝒮 - 1
  | .inr (.inr (i, i')) => (∑ p, entry 𝒮 i p * X (.inr (.inr (.inr (p, i'))))) - if i = i' then 1 else 0

variable {S : Type} [Field S] (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → S) (u : WitnessIdx γ σ s r n → S)
  (w : FurtherIdx σ s → S)

omit [Field S] in
theorem comp_pointVar : Sum.elim c (Sum.elim u w) ∘ pointVar = pointOf u := rfl

omit [Field S] in
theorem apply_rootVar : Sum.elim c (Sum.elim u w) rootVar = rootOf u := rfl

theorem aeval_subst_lift (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim c (Sum.elim u w)) (subst pointVar rootVar (Slopes.lift Sum.inl f)) =
      evalRoot c (pointOf u) (rootOf u) f := by
  rw [aeval_subst, evalRoot_lift]
  rfl

theorem aeval_denom : aeval (Sum.elim c (Sum.elim u w)) (denom 𝒮) =
    evalRoot c (pointOf u) (rootOf u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (evalRoot c (pointOf u) (rootOf u) (𝒮.A l) * evalRoot c (pointOf u) (rootOf u) 𝒮.B) := by
  simp only [denom, map_mul, map_prod, aeval_subst_lift]

theorem aeval_entry [Fintype γ] (i : σ) (p : Fin (card σ) ⊕ Fin s)
    (hW : evalRoot c (pointOf u) (rootOf u) (Polynomial.derivative 𝒮.W) ≠ 0)
    (hA : evalRoot c (pointOf u) (rootOf u) (𝒮.A (.inl i)) ≠ 0) (hB : evalRoot c (pointOf u) (rootOf u) 𝒮.B ≠ 0) :
    aeval (Sum.elim c (Sum.elim u w)) (entry 𝒮 i p) =
      evalRoot c (pointOf u) (rootOf u) (Polynomial.derivative 𝒮.W) *
        evalRoot c (pointOf u) (rootOf u) (𝒮.A (.inl i)) * evalRoot c (pointOf u) (rootOf u) 𝒮.B *
          colSlope 𝒮 c (pointOf u) (rootOf u) (dirOf u) p (.inl i) := by
  have h := eval_logNum 𝒮 Sum.inl (Sum.elim c (Sum.elim u w)) (pointOf u) (rootOf u) (colDir p) (.inl i) hW hA hB
  rw [entry, aeval_subst, comp_pointVar, apply_rootVar, h, mul_comm]
  congr 1
  rcases p with b | j
  · simp only [colSlope, Sum.elim_inl]
    congr 1
    funext k
    rcases k with k | j <;> simp [colDir, evalAt, dirOf]
  · simp only [colSlope, Sum.elim_inr]
    congr 1
    funext k
    rcases k with k | j' <;> simp [colDir, evalAt, Pi.single_apply, apply_ite]

end Poly

section Equivalence
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r n : ℕ} {S : Type} [Field S]
  (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → S) (u : WitnessIdx γ σ s r n → S)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem ne_zero_of_regular {t : Fin s → S} {ϑ : S} (h : 𝒮.Regular c t ϑ) :
    evalRoot c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧ ∀ l, evalRoot c t ϑ (𝒮.A l) ≠ 0 ∧ evalRoot c t ϑ 𝒮.B ≠ 0 :=
  ⟨h.2.1, fun l => div_ne_zero_iff.mp (h.2.2 l)⟩

theorem holds_iff : (𝒮.Regular c (pointOf u) (rootOf u) ∧ 𝒮.Spanning c (pointOf u) (rootOf u) (dirOf u)) ↔
    ∃ w : FurtherIdx σ s → S, ∀ j, aeval (Sum.elim c (Sum.elim u w)) (eqns 𝒮 j) = 0 := by
  constructor
  · rintro ⟨hreg, hspan⟩
    have hreg' := (regular_iff 𝒮 c _ _).mp hreg
    obtain ⟨hW, hAB⟩ := ne_zero_of_regular 𝒮 c hreg
    rw [spanning_iff, surjective_iff_of_scale _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, Bordered.surjective_iff_exists_rightInverse] at hspan
    obtain ⟨R, hR⟩ := hspan
    refine ⟨Sum.elim (fun _ => (evalRoot c (pointOf u) (rootOf u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (evalRoot c (pointOf u) (rootOf u) (𝒮.A l) * evalRoot c (pointOf u) (rootOf u) 𝒮.B))⁻¹)
        fun q => R q.1 q.2, ?_⟩
    rintro (_ | _ | ⟨i, i'⟩)
    · simp only [eqns, aeval_subst_lift]
      exact hreg'.1
    · simp only [eqns, map_sub, map_mul, aeval_X, map_one, aeval_denom, Sum.elim_inr, Sum.elim_inl]
      rw [inv_mul_cancel₀ hreg'.2, sub_self]
    · have e := fun p => aeval_entry 𝒮 c u (Sum.elim (fun _ => (evalRoot c (pointOf u) (rootOf u)
        (Polynomial.derivative 𝒮.W) * ∏ l, (evalRoot c (pointOf u) (rootOf u) (𝒮.A l) *
          evalRoot c (pointOf u) (rootOf u) 𝒮.B))⁻¹) fun q => R q.1 q.2) i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
      have hRi := congrFun (congrFun hR i) i'
      rw [Matrix.mul_apply, Matrix.one_apply] at hRi
      simp only [Matrix.of_apply] at hRi
      simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, hRi]
      split_ifs <;> simp
  · rintro ⟨w, hw⟩
    have h1 := hw (.inl ())
    have h2 := hw (.inr (.inl ()))
    simp only [eqns, aeval_subst_lift] at h1
    simp only [eqns, map_sub, map_mul, aeval_X, map_one, aeval_denom, Sum.elim_inr, sub_eq_zero] at h2
    have hreg := (regular_iff 𝒮 c _ _).mpr ⟨h1, right_ne_zero_of_mul_eq_one h2⟩
    refine ⟨hreg, ?_⟩
    obtain ⟨hW, hAB⟩ := ne_zero_of_regular 𝒮 c hreg
    rw [spanning_iff, surjective_iff_of_scale _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, Bordered.surjective_iff_exists_rightInverse]
    refine ⟨Matrix.of fun p i' => w (.inr (p, i')), ?_⟩
    ext i i'
    have h3 := hw (.inr (.inr (i, i')))
    have e := fun p => aeval_entry 𝒮 c u w i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
    simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, sub_eq_zero] at h3
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [h3]
    split_ifs <;> simp

end Equivalence

section Sizes
variable {γ σ : Type} [Fintype γ] [Fintype σ] {s r n g : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r))

omit [Fintype γ] [Fintype σ] in
theorem bounded_sub {τ : Type} {b : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded b P) (hQ : Bounded b Q) :
    Bounded (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add hP (bounded_neg hQ)

omit [Fintype γ] [Fintype σ] in
theorem bounded_one {τ : Type} (b : ℕ) : Bounded b (1 : MvPolynomial τ ℤ) := by
  simpa using bounded_C (σ := τ) (g := b) (m := 1) (by simpa using Nat.one_le_two_pow)

omit [Fintype γ] in
theorem bounded_colDir (p : Fin (card σ) ⊕ Fin s) (k : γ ⊕ Fin s) :
    Bounded (g + 1) (colDir (r := r) (n := n) p k) := by
  rcases p with b | j <;> rcases k with k | j'
  · exact bounded_mono (by omega) (bounded_X _)
  · exact bounded_zero _
  · exact bounded_zero _
  · simp only [colDir, Sum.elim_inr, Pi.single_apply]
    split_ifs
    · exact bounded_one _
    · exact bounded_zero _

omit [Fintype γ] in
theorem bounded_subst_lift {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : Sized g g f) :
    Bounded (4 * g + 1) (subst (pointVar (σ := σ) (r := r) (n := n)) rootVar (Slopes.lift Sum.inl f)) :=
  bounded_mono (by omega) (bounded_subst _ _ (sized_lift Sum.inl_injective hf))

omit [Fintype γ] in
theorem bounded_subst_lift_derivative {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : Sized g g f) :
    Bounded (4 * g + 1)
      (subst (pointVar (σ := σ) (r := r) (n := n)) rootVar (Slopes.lift Sum.inl (Polynomial.derivative f))) :=
  bounded_mono (by omega) (bounded_subst _ _ (sized_lift Sum.inl_injective (sized_derivative hf)))

omit [Fintype γ] in
theorem bounded_denom (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B) (hA : ∀ l, Sized g g (𝒮.A l)) :
    Bounded ((4 * g + 1) + (card σ + r) * ((4 * g + 1) + (4 * g + 1))) (denom (n := n) 𝒮) := by
  rw [denom, map_mul, map_prod]
  simp_rw [map_mul]
  have := bounded_prod Finset.univ _ fun l _ =>
    bounded_mul (bounded_subst_lift (σ := σ) (r := r) (n := n) (hA l)) (bounded_subst_lift hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
  exact bounded_mul (bounded_subst_lift_derivative hW) this

theorem bounded_entry (hγ : card γ ≤ g) (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B) (hA : ∀ l, Sized g g (𝒮.A l))
    (i : σ) (p : Fin (card σ) ⊕ Fin s) : Bounded (16 * g + s + 21) (entry (n := n) 𝒮 i p) := by
  have mono : ∀ {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, Sized g g f → Sized (g + 1) (g + 1) f :=
    fun hf => ⟨hf.1.trans (by omega), fun k => bounded_mono (by omega) (hf.2 k)⟩
  have h := bounded_subst (pointVar (σ := σ) (r := r) (n := n)) rootVar
    (sized_logNum 𝒮 Sum.inl_injective (bounded_colDir p) (mono hW) (mono hB) (.inl i) (mono (hA _)))
  exact bounded_mono (by omega) h

variable [DecidableEq σ]

theorem bounded_eqns (hγ : card γ ≤ g) (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B) (hA : ∀ l, Sized g g (𝒮.A l))
    (j : Unit ⊕ Unit ⊕ (σ × σ)) : Bounded (16 * (card σ + r + s + g + 2) ^ 2) (eqns (n := n) 𝒮 j) := by
  have hN : 2 ≤ card σ + r + s + g + 2 := by omega
  have hsq : 2 * (card σ + r + s + g + 2) ≤ (card σ + r + s + g + 2) ^ 2 := by nlinarith
  rcases j with _ | _ | ⟨i, i'⟩
  · refine bounded_mono ?_ (bounded_subst_lift (σ := σ) (r := r) (n := n) hW)
    nlinarith
  · have h := bounded_sub
      (bounded_mul (bounded_X (.inr (.inr (.inl ())) : VarIdx γ σ s r n)) (bounded_denom 𝒮 hW hB hA))
      (bounded_one _)
    refine bounded_mono ?_ h
    have hm := Nat.mul_le_mul (show card σ + r ≤ card σ + r + s + g + 2 by omega)
      (show 4 * g + 1 + (4 * g + 1) ≤ 8 * (card σ + r + s + g + 2) by omega)
    nlinarith
  · have hs := bounded_sum Finset.univ _ fun p _ =>
      bounded_mul (bounded_entry 𝒮 hγ hW hB hA i p) (bounded_X (.inr (.inr (.inr (p, i'))) : VarIdx γ σ s r n))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hs
    have hc : Bounded (16 * g + s + 21 + 1 + (card σ + s))
        (if i = i' then 1 else 0 : MvPolynomial (VarIdx γ σ s r n) ℤ) := by
      split_ifs
      · exact bounded_one _
      · exact bounded_zero _
    refine bounded_mono ?_ (bounded_sub hs hc)
    nlinarith

end Sizes

end SpanningEquations

open SpanningEquations in
theorem spanningCutOut : SpanningCutOut := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS
  obtain ⟨hγ, hW, hB, hA, -⟩ := hS
  have ha' : card σ + r + 1 ≤ a := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha
  have hX : 64 * (a + g + 2) ^ 2 ≤ G g := by
    have h1 : 2 ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ 6 * (a + g + 2) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 6)
    have h2 : (a + g + 2) ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ (a + 10) ^ 2 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact (h1.trans h2).trans (hG.2 g)
  have hN : 16 * (card σ + r + s + g + 2) ^ 2 ≤ 64 * (a + g + 2) ^ 2 := by
    have : card σ + r + s + g + 2 ≤ 2 * (a + g + 2) := by omega
    calc 16 * (card σ + r + s + g + 2) ^ 2 ≤ 16 * (2 * (a + g + 2)) ^ 2 := by gcongr
      _ = 64 * (a + g + 2) ^ 2 := by ring
  refine ⟨FurtherIdx σ s, Unit ⊕ Unit ⊕ (σ × σ), inferInstance, inferInstance, eqns 𝒮, ?_,
    fun j => bounded_mono (hN.trans hX) (bounded_eqns 𝒮 hγ hW hB hA j), fun S _ _ c u => holds_iff 𝒮 c u⟩
  simp only [FurtherIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end AbcNumberFields.Extra.Towers.Normal.Systems
