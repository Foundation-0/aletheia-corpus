module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.TopWittComponent
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.TaylorBound
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.WittBall
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.HenselBall

@[expose] public section

noncomputable section

namespace AbcNumberFields.V.Four.InverseJetsAux

open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Aux.HenselBall
open AbcNumberFields.SharpDiscriminant.Rat (wittEval)

section Filtrations

variable {σ F : Type} [CommRing F]

def coeffSubgroup (G : ℤ → AddSubgroup F) (w : σ → ℕ) (lam : ℕ) (x : ℤ) :
    AddSubgroup (MvPolynomial σ F) where
  carrier := {Q | ∀ b, Q.coeff b ∈ G (x - lam * (Finsupp.weight w b : ℤ))}
  zero_mem' := by intro b; simp
  add_mem' := by intro Q₁ Q₂ h₁ h₂ b; simpa using add_mem (h₁ b) (h₂ b)
  neg_mem' := by intro Q h b; simpa using neg_mem (h b)

def coeffFil (G : Fil F) (w : σ → ℕ) (lam : ℕ) : Fil (MvPolynomial σ F) where
  F := coeffSubgroup G.F w lam
  one := by
    classical
    intro b
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using G.one
    · exact zero_mem _
  mul := by
    classical
    intro x y a c ha hc b
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    have e : x + y - (lam : ℤ) * (Finsupp.weight w b : ℤ) =
        (x - lam * (Finsupp.weight w q.1 : ℤ)) + (y - lam * (Finsupp.weight w q.2 : ℤ)) := by
      rw [← hq', map_add]; push_cast; ring
    rw [e]
    exact G.mul (ha q.1) (hc q.2)

theorem coeffFil_mono {G : Fil F} (hG : Monotone G.F) (w : σ → ℕ) (lam : ℕ) :
    Monotone (coeffFil G w lam).F := by
  intro x y hxy Q hQ b
  exact hG (by linarith) (hQ b)

theorem C_mem_coeffFil {G : Fil F} (w : σ → ℕ) (lam : ℕ) {x : ℤ} {r : F} (hr : r ∈ G.F x) :
    C r ∈ (coeffFil G w lam).F x := by
  classical
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hr
  · exact zero_mem _

theorem X_mem_coeffFil (G : Fil F) (w : σ → ℕ) (lam : ℕ) (v : σ) :
    X v ∈ (coeffFil G w lam).F (lam * w v) := by
  classical
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have hw : Finsupp.weight w (Finsupp.single v 1) = w v := by
      simp [Finsupp.weight_apply, Finsupp.sum_single_index]
    rw [hw, sub_self]
    exact G.one
  · exact zero_mem _

def signFil (F : Type) [CommRing F] : Fil F where
  F x :=
    { carrier := {r | x < 0 → r = 0}
      zero_mem' := fun _ => rfl
      add_mem' := by intro a b h₁ h₂ hx; rw [h₁ hx, h₂ hx, add_zero]
      neg_mem' := by intro a h hx; rw [h hx, neg_zero] }
  one := by intro h; exact absurd h (lt_irrefl 0)
  mul := by
    intro x y a b ha hb hxy
    by_cases hx : x < 0
    · rw [ha hx, zero_mul]
    · rw [hb (by omega), mul_zero]

theorem signFil_mono (F : Type) [CommRing F] : Monotone (signFil F).F := by
  intro x y hxy r hr hy
  exact hr (by omega)

variable {R : Type} [CommRing R] {L : Type} [Field L] [Algebra R L]

def poleFil (d : R) : Fil L where
  F x :=
    { carrier := {r | (x < 0 → r = 0) ∧ ∃ a : R, r * algebraMap R L d ^ x.toNat = algebraMap R L a}
      zero_mem' := ⟨fun _ => rfl, 0, by simp⟩
      add_mem' := by
        rintro r₁ r₂ ⟨h₁, a₁, e₁⟩ ⟨h₂, a₂, e₂⟩
        exact ⟨fun hx => by rw [h₁ hx, h₂ hx, add_zero], a₁ + a₂, by rw [add_mul, e₁, e₂, map_add]⟩
      neg_mem' := by
        rintro r ⟨h, a, e⟩
        exact ⟨fun hx => by rw [h hx, neg_zero], -a, by rw [neg_mul, e, map_neg]⟩ }
  one := ⟨fun h => absurd h (lt_irrefl 0), 1, by simp⟩
  mul := by
    rintro x y r₁ r₂ ⟨h₁, a₁, e₁⟩ ⟨h₂, a₂, e₂⟩
    by_cases hx : x < 0
    · have h0 : r₁ * r₂ = 0 := by rw [h₁ hx, zero_mul]
      exact ⟨fun _ => h0, 0, by rw [h0, zero_mul, map_zero]⟩
    by_cases hy : y < 0
    · have h0 : r₁ * r₂ = 0 := by rw [h₂ hy, mul_zero]
      exact ⟨fun _ => h0, 0, by rw [h0, zero_mul, map_zero]⟩
    refine ⟨fun h => absurd h (by omega), a₁ * a₂, ?_⟩
    rw [show (x + y).toNat = x.toNat + y.toNat by omega, pow_add, map_mul, ← e₁, ← e₂]
    ring

theorem poleFil_mono (d : R) : Monotone (poleFil (L := L) d).F := by
  rintro x y hxy r ⟨h, a, e⟩
  refine ⟨fun hy => h (by omega), ?_⟩
  by_cases hx : x < 0
  · exact ⟨0, by rw [h hx]; simp⟩
  · refine ⟨a * d ^ (y.toNat - x.toNat), ?_⟩
    rw [map_mul, ← e, map_pow, mul_assoc, ← pow_add]
    congr 2
    omega

end Filtrations

section Degree

variable {ι K : Type} [Field K] {L : Type} [Field L] [Algebra (MvPolynomial ι K) L]
  [IsFractionRing (MvPolynomial ι K) L]

theorem totalDegree_pow_eq {d : MvPolynomial ι K} (hd : d ≠ 0) (k : ℕ) :
    (d ^ k).totalDegree = k * d.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero k hd) hd, ih]
    ring

theorem algebraMap_ne_zero {d : MvPolynomial ι K} (hd : d ≠ 0) :
    algebraMap _ L d ≠ 0 := fun h =>
  hd (IsFractionRing.injective (MvPolynomial ι K) L (by rw [h, map_zero]))

def degFil (d : MvPolynomial ι K) (hd : d ≠ 0) : Fil L where
  F x :=
    { carrier := {r | ∃ (e : ℕ) (a : MvPolynomial ι K),
        r * algebraMap _ L d ^ e = algebraMap _ L a ∧
        ((a.totalDegree : ℤ) ≤ x + e * d.totalDegree ∨ a = 0)}
      zero_mem' := ⟨0, 0, by simp, Or.inr rfl⟩
      add_mem' := by
        rintro r₁ r₂ ⟨e₁, a₁, h₁, k₁⟩ ⟨e₂, a₂, h₂, k₂⟩
        by_cases hr₁ : r₁ = 0
        · rw [hr₁, zero_add]; exact ⟨e₂, a₂, h₂, k₂⟩
        by_cases hr₂ : r₂ = 0
        · rw [hr₂, add_zero]; exact ⟨e₁, a₁, h₁, k₁⟩
        have hD := algebraMap_ne_zero (L := L) hd
        have ha₁ : a₁ ≠ 0 := by
          rintro rfl
          rw [map_zero] at h₁
          exact hr₁ ((mul_eq_zero.1 h₁).resolve_right (pow_ne_zero _ hD))
        have ha₂ : a₂ ≠ 0 := by
          rintro rfl
          rw [map_zero] at h₂
          exact hr₂ ((mul_eq_zero.1 h₂).resolve_right (pow_ne_zero _ hD))
        have k₁' := k₁.resolve_right ha₁
        have k₂' := k₂.resolve_right ha₂
        refine ⟨e₁ + e₂, a₁ * d ^ e₂ + a₂ * d ^ e₁, ?_, Or.inl ?_⟩
        · rw [map_add, map_mul, map_mul, ← h₁, ← h₂, map_pow, map_pow, pow_add]
          ring
        · have m₁ : ((a₁ * d ^ e₂).totalDegree : ℤ) ≤ x + (e₁ + e₂ : ℕ) * d.totalDegree := by
            have := (totalDegree_mul a₁ (d ^ e₂)).trans
              (Nat.add_le_add_left (totalDegree_pow d e₂) _)
            zify at this
            push_cast
            linarith
          have m₂ : ((a₂ * d ^ e₁).totalDegree : ℤ) ≤ x + (e₁ + e₂ : ℕ) * d.totalDegree := by
            have := (totalDegree_mul a₂ (d ^ e₁)).trans
              (Nat.add_le_add_left (totalDegree_pow d e₁) _)
            zify at this
            push_cast
            linarith
          have hadd := totalDegree_add (a₁ * d ^ e₂) (a₂ * d ^ e₁)
          zify at hadd
          exact hadd.trans (max_le m₁ m₂)
      neg_mem' := by
        rintro r ⟨e, a, h, k⟩
        refine ⟨e, -a, by rw [neg_mul, h, map_neg], ?_⟩
        rcases k with k | k
        · left; rwa [totalDegree_neg]
        · right; rw [k, neg_zero] }
  one := ⟨0, 1, by simp, Or.inl (by simp)⟩
  mul := by
    rintro x y r₁ r₂ ⟨e₁, a₁, h₁, k₁⟩ ⟨e₂, a₂, h₂, k₂⟩
    refine ⟨e₁ + e₂, a₁ * a₂, by rw [map_mul, ← h₁, ← h₂, pow_add]; ring, ?_⟩
    rcases k₁ with k₁ | k₁
    · rcases k₂ with k₂ | k₂
      · left
        have := totalDegree_mul a₁ a₂
        zify at this
        push_cast
        linarith
      · right; rw [k₂, mul_zero]
    · right; rw [k₁, zero_mul]

theorem degFil_mono (d : MvPolynomial ι K) (hd : d ≠ 0) : Monotone (degFil (L := L) d hd).F := by
  rintro x y hxy r ⟨e, a, h, k⟩
  exact ⟨e, a, h, k.imp_left fun k => by linarith⟩

theorem totalDegree_le_of_degFil (d : MvPolynomial ι K) (hd : d ≠ 0) {n : ℤ} {r : L}
    (hr : r ∈ (degFil d hd).F n) {E : ℕ} {a : MvPolynomial ι K}
    (ha : r * algebraMap _ L d ^ E = algebraMap _ L a) :
    (a.totalDegree : ℤ) ≤ n + E * d.totalDegree ∨ a = 0 := by
  obtain ⟨e, a', h', k'⟩ := hr
  have inj := IsFractionRing.injective (MvPolynomial ι K) L
  rcases le_or_gt e E with heE | hEe
  · have hq : a = a' * d ^ (E - e) := by
      apply inj
      rw [map_mul, ← h', ← ha, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' heE]
    rcases k' with k' | k'
    · left
      have := (totalDegree_mul a' (d ^ (E - e))).trans (Nat.add_le_add_left (totalDegree_pow d _) _)
      rw [← hq] at this
      zify [heE] at this
      nlinarith
    · right; rw [hq, k', zero_mul]
  · have hq : a' = a * d ^ (e - E) := by
      apply inj
      rw [map_mul, ← h', ← ha, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hEe.le]
    by_cases ha0 : a = 0
    · exact Or.inr ha0
    have ha' : a' ≠ 0 := by rw [hq]; exact mul_ne_zero ha0 (pow_ne_zero _ hd)
    have k := k'.resolve_right ha'
    have hdeg : a'.totalDegree = a.totalDegree + (e - E) * d.totalDegree := by
      rw [hq, totalDegree_mul_of_isDomain ha0 (pow_ne_zero _ hd), totalDegree_pow_eq hd]
    rw [hdeg] at k
    zify [hEe.le] at k
    left
    nlinarith

theorem totalDegree_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial ι K)) (c : Fin n → ℕ)
    (hM : ∀ r l, (M r l).totalDegree ≤ c r) : M.det.totalDegree ≤ ∑ r, c r := by
  classical
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ => ?_)
  have hprod : (∏ i, M (τ i) i).totalDegree ≤ ∑ r, c r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ i, c (τ i) := Finset.sum_le_sum fun i _ => hM _ _
      _ = ∑ r, c r := Equiv.sum_comp τ c
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · rw [h, one_smul]; exact hprod
  · rw [h, Units.neg_smul, one_smul, totalDegree_neg]; exact hprod

theorem totalDegree_adjugate_le {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial ι K))
    (hM : ∀ r l, (M r l).totalDegree ≤ g) (i l : Fin n) :
    (M.adjugate i l).totalDegree ≤ (n - 1) * g := by
  classical
  rw [Matrix.adjugate_apply]
  have hrow : ∀ r l', ((M.updateRow l (Pi.single i 1)) r l').totalDegree ≤
      if r = l then 0 else g := by
    intro r l'
    by_cases hr : r = l
    · subst hr
      simp only [Matrix.updateRow_self, ↓reduceIte, Pi.single_apply]
      split_ifs
      · rw [totalDegree_one]
      · rw [totalDegree_zero]
    · simp only [Matrix.updateRow_ne hr, hr, ↓reduceIte]
      exact hM r l'
  refine (totalDegree_det_le _ _ hrow).trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Finset.filter_ne' Finset.univ l, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

end Degree

end AbcNumberFields.V.Four.InverseJetsAux
