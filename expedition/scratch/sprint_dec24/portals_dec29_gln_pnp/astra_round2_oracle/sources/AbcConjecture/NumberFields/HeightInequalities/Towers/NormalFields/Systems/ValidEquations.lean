module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Statements
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Systems
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws
open Fintype (card)

section Eval
variable {γ σ : Type} {s : ℕ}

private def sysVar (e : Fin s ↪ σ) : γ ⊕ Fin s → σ ⊕ γ ⊕ Bool :=
  Sum.elim (fun k => .inr (.inl k)) fun j => .inl (e j)

private def atRoot (e : Fin s ↪ σ) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ :=
  q.eval₂ (rename (sysVar e)).toRingHom (X (.inr (.inr true)))

private theorem aeval_atRoot {S : Type} [CommRing S] (e : Fin s ↪ σ) (x : σ → S) (c : γ → S) (ϑ y : S)
    (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (atRoot e q) = evalRoot c (x ∘ e) ϑ q := by
  unfold atRoot evalRoot
  refine (Polynomial.hom_eval₂ q (rename (sysVar e)).toRingHom
    (aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y))).toRingHom (X (.inr (.inr true)))).trans ?_
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n
      simp [evalAt]
    · intro i
      cases i <;> simp [evalAt, sysVar]
  · simp

private theorem bounded_atRoot (e : Fin s ↪ σ) {b : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hq : BoundedPoly b q) : Bounded (3 * b + 1) (atRoot e q) := by
  unfold atRoot
  rw [Polynomial.eval₂_eq_sum_range]
  have h := bounded_sum (g := 2 * b) (Finset.range (q.natDegree + 1))
    (fun i => (rename (sysVar e)).toRingHom (q.coeff i) * X (.inr (.inr true)) ^ i) fun i hi => by
      have hi' : i ≤ b := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1
      exact bounded_mono (by omega) (bounded_mul (bounded_rename (hq.2 i) (sysVar e))
        (bounded_pow (bounded_X (σ := σ ⊕ γ ⊕ Bool) (.inr (.inr true))) i))
  rw [Finset.card_range] at h
  exact bounded_mono (by have := hq.1; omega) h

end Eval

private theorem boundedPoly_mono {τ : Type} {b b' : ℕ} {q : Polynomial (MvPolynomial τ ℤ)} (h : b ≤ b')
    (hq : BoundedPoly b q) : BoundedPoly b' q :=
  ⟨hq.1.trans h, fun k => bounded_mono h (hq.2 k)⟩

private theorem boundedPoly_derivative {τ : Type} {b : ℕ} {q : Polynomial (MvPolynomial τ ℤ)}
    (hq : BoundedPoly b q) : BoundedPoly (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ b
  · have hn : ((k : ℤ) + 1).natAbs ≤ 2 ^ b := by
      have : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      rw [this]
      exact hk.trans Nat.lt_two_pow_self.le
    have hC : ((k : MvPolynomial τ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
    rw [hC, two_mul]
    exact bounded_mul (hq.2 (k + 1)) (bounded_C hn)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact bounded_zero _

private theorem self_le_of_fair {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fair
  exact (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

private theorem le_polyDominating_of_le_quadratic {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b n : ℕ) (hn : n ≤ 8 * (a + b + 2) ^ 2) :
    n ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fair
  have h8 : 8 ≤ (a + b + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc n ≤ 8 * (a + b + 2) ^ 2 := hn
    _ ≤ (a + b + 2) ^ 3 * (a + b + 2) ^ 2 := Nat.mul_le_mul_right _ h8
    _ = (a + b + 2) ^ 5 := by ring
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by omega : 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

private theorem iterate_two_le {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : G (G b) ≤ G^[9] b := by
  have hid : id ≤ G := fun x => self_le_of_fair hG x
  have h7 : b ≤ G^[7] b := Function.id_le_iterate_of_id_le hid 7 b
  have h := (hG.1.iterate 2) h7
  rw [← Function.iterate_add_apply] at h
  simpa using h

section Sheet
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ}
  (𝒮 : Sheet γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
private theorem regular_iff (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.Regular c t ϑ ↔ evalRoot c t ϑ 𝒮.W = 0 ∧ evalRoot c t ϑ (Polynomial.derivative 𝒮.W) *
      ∏ l, (evalRoot c t ϑ (𝒮.A l) * evalRoot c t ϑ 𝒮.B) ≠ 0 := by
  simp only [Sheet.Regular, Sheet.coord, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies, div_ne_zero_iff]

private def parVar : γ ⊕ Empty → σ ⊕ γ ⊕ Bool := Sum.elim (fun k => .inr (.inl k)) Empty.elim

private def validEqns (e : Fin s ↪ σ) {J : Type} {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) :
    (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ
  | .inl ⟨j, i⟩ => rename parVar (Y j i)
  | .inr (.inl _) => atRoot e 𝒮.W
  | .inr (.inr (.inl _)) => X (.inr (.inr false)) *
      (atRoot e (Polynomial.derivative 𝒮.W) * ∏ l, (atRoot e (𝒮.A l) * atRoot e 𝒮.B)) - 1
  | .inr (.inr (.inr l)) => atRoot e 𝒮.B * X (.inl l) - atRoot e (𝒮.A (.inl l))

omit [Fintype γ] [DecidableEq σ] in
private theorem validEqns_iff (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (x : σ → S) (c : γ → S) (ϑ y : S) :
    (∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (validEqns 𝒮 e Y i) = 0) ↔
      (∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0) ∧ evalRoot c (x ∘ e) ϑ 𝒮.W = 0 ∧
        y * (evalRoot c (x ∘ e) ϑ (Polynomial.derivative 𝒮.W) *
          ∏ l, (evalRoot c (x ∘ e) ϑ (𝒮.A l) * evalRoot c (x ∘ e) ϑ 𝒮.B)) = 1 ∧
        ∀ l, evalRoot c (x ∘ e) ϑ 𝒮.B * x l = evalRoot c (x ∘ e) ϑ (𝒮.A (.inl l)) := by
  have hpar : Sum.elim x (Sum.elim c fun b => cond b ϑ y) ∘ parVar = Sum.elim c (Empty.elim : Empty → S) := by
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  simp only [Sum.forall, Sigma.forall, validEqns, aeval_rename, hpar, aeval_atRoot, map_sub, map_mul, map_prod,
    aeval_X, map_one, sub_eq_zero, Sum.elim_inl, Sum.elim_inr, Bool.cond_false, forall_const]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
private theorem valid_iff (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ) {J : Type}
    {D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)}
    (hN : ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.Regular c t ϑ → (∀ i, aeval (𝒮.coord c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.coord c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, evalRoot c t ϑ 𝒮.W = 0 → evalRoot (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          evalRoot (Sum.elim c Empty.elim) t ϑ (P j) = 0))
    {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ)
    (hY : ∀ j (S : Type) [Field S] (c : γ → S) (u : Empty → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        evalRoot (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
          evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y j i) = 0))
    (c : γ → S) :
    𝒮.Valid ρ c e ↔ ∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0 := by
  have hc : ∀ (S' : Type) [Field S'] [Algebra S S'],
      algebraMap S S' ∘ Sum.elim c (Empty.elim : Empty → S) = Sum.elim (algebraMap S S' ∘ c) Empty.elim := by
    intro S' _ _
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  constructor
  · intro hV j
    refine (hY j S c Empty.elim).mp fun S' _ _ t ϑ hW hD => ?_
    rw [hc] at hD ⊢
    exact (hN S' _ t ϑ).mp (hV S' t ϑ) j hW hD
  · intro h S' _ _ t ϑ
    refine (hN S' _ t ϑ).mpr fun j hW hD => ?_
    have := (hY j S c Empty.elim).mpr (h j) S' t ϑ hW
    rw [hc] at this
    exact this hD

private theorem bounded_sub_one {τ : Type} {n : ℕ} {F : MvPolynomial τ ℤ} (h : Bounded n F) :
    Bounded (n + 1) (F - 1) := by
  rw [sub_eq_add_neg, ← map_one C]
  exact bounded_add h (bounded_neg (bounded_C (by simp [Nat.one_le_two_pow])))

omit [DecidableEq σ] in
private theorem bounded_validEqns (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {a g : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G)
    (hσ : card σ + r ≤ a) (hsize : 𝒮.Size ρ g) (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (hY : ∀ j i, Bounded ((G g + 2) ^ 4) (Y j i))
    (i : (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ) : Bounded (G (G g)) (validEqns 𝒮 e Y i) := by
  have hW := bounded_atRoot e hsize.2.1
  have hB := bounded_atRoot e hsize.2.2.1
  have hA := fun l => bounded_atRoot e (hsize.2.2.2.1 l)
  have hGG := self_le_of_fair hG (G g)
  have hm : (card σ + r) * (6 * g + 2) ≤ a * (6 * g + 2) := Nat.mul_le_mul_right _ hσ
  rcases i with ⟨j, i⟩ | _ | _ | l
  · refine bounded_mono ?_ (bounded_rename (hY j i) parVar)
    refine le_trans ?_ (hG.2 (G g))
    unfold fair
    exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega)
      ((by omega : 4 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _)))
  · exact bounded_mono ((le_polyDominating_of_le_quadratic hG g _ (by nlinarith)).trans hGG) hW
  · have hprod := bounded_prod Finset.univ _ fun l _ => bounded_mul (hA l) hB
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hprod
    have h := bounded_sub_one (bounded_mul (bounded_X (.inr (.inr false)))
      (bounded_mul (bounded_atRoot e (boundedPoly_derivative hsize.2.1)) hprod))
    exact bounded_mono ((le_polyDominating_of_le_quadratic hG g _ (by nlinarith)).trans hGG) h
  · have h := bounded_mul hB (bounded_X (σ := σ ⊕ γ ⊕ Bool) (.inl l))
    rw [validEqns, sub_eq_add_neg]
    have h' := bounded_add h (bounded_neg (bounded_mono (Nat.le_succ _) (hA (.inl l))))
    exact bounded_mono ((le_polyDominating_of_le_quadratic hG g _ (by nlinarith)).trans hGG) h'

end Sheet

theorem validSystemOf : ValidSystemOf := by
  intro hRoot hNum a G G' hStep γ σ _ _ _ s r g 𝒮 ρ e hσ hsize
  obtain ⟨hG, hG'⟩ := hStep
  obtain ⟨J, _, D, P, hDP, hN⟩ := hNum a G hG γ σ s r g 𝒮 ρ e hσ hsize
  have hR : ∀ j, ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ Empty) ℤ),
      (∀ i, Bounded ((G g + 2) ^ 4) (Y i)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (u : Empty → S),
        ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
          evalRoot (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
            evalRoot (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0) :=
    fun j => hRoot γ Empty s (G g) 𝒮.W (D j) (P j) 𝒮.monic
      (boundedPoly_mono (self_le_of_fair hG g) hsize.2.1) (hDP j).1 (hDP j).2
  choose κ hκ Y hYb hY using hR
  refine ⟨(Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ, inferInstance, validEqns 𝒮 e Y,
    fun i => bounded_mono ((iterate_two_le hG g).trans (hG' g)) (bounded_validEqns 𝒮 ρ hG hσ hsize e Y hYb i),
    fun S _ _ x c ϑ => ?_⟩
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := (validEqns_iff 𝒮 e Y x c ϑ y).mp h
    have hreg : 𝒮.Regular c (x ∘ e) ϑ := (regular_iff 𝒮 c (x ∘ e) ϑ).mpr ⟨h2, right_ne_zero_of_mul_eq_one h3⟩
    refine ⟨(valid_iff 𝒮 ρ e hN Y hY c).mpr h1, hreg, funext fun l => ?_⟩
    have hB : evalRoot c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    simp only [Function.comp_apply, Sheet.coord]
    rw [div_eq_iff hB, ← h4 l, mul_comm]
  · rintro ⟨hV, hreg, hx⟩
    obtain ⟨h2, hD⟩ := (regular_iff 𝒮 c (x ∘ e) ϑ).mp hreg
    refine ⟨_, (validEqns_iff 𝒮 e Y x c ϑ _).mpr
      ⟨(valid_iff 𝒮 ρ e hN Y hY c).mp hV, h2, inv_mul_cancel₀ hD, fun l => ?_⟩⟩
    have hB : evalRoot c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    rw [← congrFun hx l]
    simp only [Function.comp_apply, Sheet.coord]
    field_simp

end AbcNumberFields.Extra.Towers.Normal.Systems
