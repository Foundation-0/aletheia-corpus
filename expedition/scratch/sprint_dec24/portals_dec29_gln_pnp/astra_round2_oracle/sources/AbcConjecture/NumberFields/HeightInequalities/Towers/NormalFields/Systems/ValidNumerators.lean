module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Statements
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.PolynomialSize
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Systems
open Polynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.Extra.Towers.Normal.ThetaSize
open Fintype (card)

namespace ValidNumerators

section Sizes
variable {ν : Type}

theorem sized_prod {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial ν ℤ)[X])
    (hf : ∀ i ∈ s, Sized d b (f i)) : Sized (s.card * d) (s.card * (b + d + 1)) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : Bounded 0 (1 : MvPolynomial ν ℤ) := by
      simpa using BoundedLaws.bounded_C (σ := ν) (g := 0) (m := 1) (by simp)
    simpa using sized_C h1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h := sized_mul (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact sized_mono h (by ring_nf; omega) (by ring_nf; omega)

theorem sized_pow_le {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : Sized d b F) (k : ℕ) :
    Sized (k * d) (k * (b + d + 1)) (F ^ k) := by
  have h := sized_prod (Finset.range k) (fun _ => F) fun _ _ => hF
  simpa using h

theorem sized_sum_C_mul {ι : Type} (s : Finset ι) (w : ι → ℤ) (M : ι → (MvPolynomial ν ℤ)[X]) {g d b : ℕ}
    (hw : ∑ i ∈ s, (w i).natAbs ≤ 2 ^ g) (hM : ∀ i ∈ s, Sized d b (M i)) :
    Sized d (g + b) (∑ i ∈ s, C (MvPolynomial.C (w i)) * M i) := by
  refine ⟨natDegree_sum_le_of_forall_le s _ fun i hi => (natDegree_C_mul_le _ _).trans (hM i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact ((hM i hi).2 k).1.trans (Nat.le_add_left _ _)
  · show BoundedLaws.l1Norm _ ≤ _
    refine (BoundedLaws.l1Norm_sum_le _ _).trans ?_
    calc ∑ i ∈ s, BoundedLaws.l1Norm (MvPolynomial.C (w i) * (M i).coeff k)
        ≤ ∑ i ∈ s, (w i).natAbs * 2 ^ b := Finset.sum_le_sum fun i hi => by
          refine (BoundedLaws.l1Norm_mul_le _ _).trans (Nat.mul_le_mul ?_ ((hM i hi).2 k).2)
          rw [← MvPolynomial.monomial_zero', BoundedLaws.l1Norm_monomial]
      _ = (∑ i ∈ s, (w i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ b := Nat.mul_le_mul_right _ hw
      _ = 2 ^ (g + b) := by rw [pow_add]

theorem sized_map_rename {ν' : Type} {d b : ℕ} {F : (MvPolynomial ν ℤ)[X]} (hF : Sized d b F) (f : ν → ν') :
    Sized d b (F.map (MvPolynomial.rename f).toRingHom) :=
  ⟨(natDegree_map_le).trans hF.1, fun k => by
    rw [coeff_map]; exact BoundedLaws.bounded_rename (hF.2 k) f⟩

end Sizes

section Sheet
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r))

def guard : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] := derivative 𝒮.W * ∏ l, (𝒮.A l * 𝒮.B)

omit [Fintype γ] [DecidableEq σ] in
theorem regular_iff {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.Regular c t ϑ ↔ evalRoot c t ϑ 𝒮.W = 0 ∧ evalRoot c t ϑ (guard 𝒮) ≠ 0 := by
  simp only [Sheet.Regular, Sheet.coord, guard, evalRoot, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, div_ne_zero_iff]

omit [Fintype γ] [DecidableEq σ] in
theorem evalRoot_B_ne_zero {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (l : σ ⊕ Fin r)
    (h : evalRoot c t ϑ (guard 𝒮) ≠ 0) : evalRoot c t ϑ 𝒮.B ≠ 0 := by
  simp only [guard, evalRoot, eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at h ⊢
  exact (h.2 l).2

def cleared (P : MvPolynomial (σ ⊕ Fin r) ℤ) (g : ℕ) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  ∑ α ∈ P.support, C (MvPolynomial.C (P.coeff α)) * ((∏ l, 𝒮.A l ^ α l) * 𝒮.B ^ (g - α.sum fun _ e => e))

omit [Fintype γ] [DecidableEq σ] in
theorem evalRoot_cleared {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (P : MvPolynomial (σ ⊕ Fin r) ℤ)
    {g : ℕ} (hP : P.totalDegree ≤ g) (hB : evalRoot c t ϑ 𝒮.B ≠ 0) :
    evalRoot c t ϑ (cleared 𝒮 P g) = MvPolynomial.aeval (𝒮.coord c t ϑ) P * evalRoot c t ϑ 𝒮.B ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  simp only [cleared, evalRoot, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_finsetProd, eval₂_pow]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : (α.sum fun _ e => e) ≤ g := (MvPolynomial.le_totalDegree hα).trans hP
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg ⊢
  simp only [evalRoot] at hB
  simp only [Sheet.coord, evalRoot, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    pow_sub₀ _ hB hdeg]
  simp [evalAt]
  field_simp

def coordEq (e : Fin s ↪ σ) (j : Fin s) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X] :=
  𝒮.A (.inl (e j)) - C (MvPolynomial.X (.inr j)) * 𝒮.B

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem evalRoot_coordEq {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (e : Fin s ↪ σ) (j : Fin s) :
    evalRoot c t ϑ (coordEq 𝒮 e j) = evalRoot c t ϑ (𝒮.A (.inl (e j))) - t j * evalRoot c t ϑ 𝒮.B := by
  simp [coordEq, evalRoot, evalAt]

def renameCoeffs (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) : (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)[X] :=
  F.map (MvPolynomial.rename (Sum.map Sum.inl id)).toRingHom

omit [Fintype γ] in
theorem evalRoot_renameCoeffs {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (F : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :
    evalRoot (Sum.elim c Empty.elim) t ϑ (renameCoeffs F) = evalRoot c t ϑ F := by
  unfold evalRoot renameCoeffs
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [evalAt]
  · rcases i with i | i <;> simp [evalAt]

end Sheet

section Bounds
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
theorem sized_guard {g : ℕ} (hW : Sized g g 𝒮.W) (hB : Sized g g 𝒮.B) (hA : ∀ l, Sized g g (𝒮.A l)) :
    Sized (g + (card σ + r) * (g + g)) (g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1))
      (guard 𝒮) := by
  have h := sized_mul (sized_derivative hW)
    (sized_prod Finset.univ (fun l => 𝒮.A l * 𝒮.B) fun l _ => sized_mul (hA l) hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [DecidableEq σ] in
theorem sized_cleared {g : ℕ} (hB : Sized g g 𝒮.B) (hA : ∀ l, Sized g g (𝒮.A l)) {P : MvPolynomial (σ ⊕ Fin r) ℤ}
    (hP : Bounded g P) :
    Sized ((card σ + r) * (g * g) + g * g)
      (g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1)))
      (cleared 𝒮 P g) := by
  refine sized_sum_C_mul _ _ _ hP.2 fun α hα => ?_
  have hle : ∀ l, α l ≤ g := fun l => (BoundedLaws.exponent_le_totalDegree P hα l).trans hP.1
  have hprod := sized_prod Finset.univ (fun l => 𝒮.A l ^ α l) fun l _ =>
    sized_mono (sized_pow_le (hA l) (α l)) (Nat.mul_le_mul_right _ (hle l)) (Nat.mul_le_mul_right _ (hle l))
  have hpow := sized_mono (sized_pow_le hB (g - α.sum fun _ e => e)) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have h := sized_mul hprod hpow
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h
  exact h

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem sized_coordEq {g : ℕ} (hB : Sized g g 𝒮.B) (hA : ∀ l, Sized g g (𝒮.A l)) (e : Fin s ↪ σ) (j : Fin s) :
    Sized g (g + 3) (coordEq 𝒮 e j) := by
  have hX : Sized 0 1 (C (MvPolynomial.X (.inr j)) : (MvPolynomial (γ ⊕ Fin s) ℤ)[X]) :=
    sized_C (BoundedLaws.bounded_X _)
  have h := sized_mul hX hB
  exact sized_sub (sized_mono (hA _) le_rfl (by omega)) (sized_mono h (by omega) (by omega))

theorem le_of_le_cube_of_fair {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (g : ℕ) {y : ℕ} (hy : y ≤ 16 * (a + g + 2) ^ 3) :
    y ≤ G g := by
  have hx : 2 ≤ a + g + 2 := by omega
  have h16 : 16 ≤ (a + g + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left hx 4
  have h7 : (a + g + 2) ^ 7 ≤ (a + g + 2) ^ ((a + 10) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc y ≤ 16 * (a + g + 2) ^ 3 := hy
    _ ≤ (a + g + 2) ^ 4 * (a + g + 2) ^ 3 := Nat.mul_le_mul_right _ h16
    _ = (a + g + 2) ^ 7 := by ring
    _ ≤ fair a g := h7
    _ ≤ G g := hG.2 g

end Bounds

end ValidNumerators

open ValidNumerators in
theorem validNumerator : ValidNumerator := by
  intro a G hG γ σ _ _ _ s r g 𝒮 ρ e ha hS
  obtain ⟨-, hW, hB, hA, hρ⟩ := hS
  have hW' : Sized g g 𝒮.W := hW
  have hB' : Sized g g 𝒮.B := hB
  have hA' : ∀ l, Sized g g (𝒮.A l) := hA
  set x := a + g + 2 with hxdef
  have hL : card σ + r ≤ x := by omega
  have hg : g ≤ x := by omega
  have h1 : 1 ≤ x := by omega
  have hx2 : x * x ≤ x * x * x := Nat.le_mul_of_pos_right _ h1
  have hx1 : x ≤ x * x * x := by nlinarith
  have hx0 : 1 ≤ x * x * x := by nlinarith
  have hcube : x ^ 3 = x * x * x := by ring
  refine ⟨Fin r ⊕ Fin s, inferInstance, fun _ => renameCoeffs (guard 𝒮),
    Sum.elim (fun i => renameCoeffs (cleared 𝒮 (ρ i) g)) (fun j => renameCoeffs (coordEq 𝒮 e j)), fun j => ⟨?_, ?_⟩, ?_⟩
  · refine sized_mono (sized_map_rename (sized_guard 𝒮 hW' hB' hA') _) (le_of_le_cube_of_fair hG g ?_) (le_of_le_cube_of_fair hG g ?_)
    · rw [← hxdef, hcube]
      calc g + (card σ + r) * (g + g) ≤ x + x * (x + x) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
    · rw [← hxdef, hcube]
      calc g + g + (card σ + r) * (g + g + (g + 1) + (g + g) + 1) + (g + 1)
          ≤ x + x + x * (x + x + (x + 1) + (x + x) + 1) + (x + 1) := by gcongr
        _ ≤ 16 * (x * x * x) := by nlinarith
  · rcases j with i | j
    · refine sized_mono (sized_map_rename (sized_cleared 𝒮 hB' hA' (hρ i)) _) (le_of_le_cube_of_fair hG g ?_)
        (le_of_le_cube_of_fair hG g ?_)
      · rw [← hxdef, hcube]
        calc (card σ + r) * (g * g) + g * g ≤ x * (x * x) + x * x := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
      · rw [← hxdef, hcube]
        calc g + ((card σ + r) * (g * (g + g + 1) + g * g + 1) + g * (g + g + 1) + ((card σ + r) * (g * g) + 1))
            ≤ x + (x * (x * (x + x + 1) + x * x + 1) + x * (x + x + 1) + (x * (x * x) + 1)) := by gcongr
          _ ≤ 16 * (x * x * x) := by nlinarith
    · refine sized_mono (sized_map_rename (sized_coordEq 𝒮 hB' hA' e j) _) (le_of_le_cube_of_fair hG g ?_)
        (le_of_le_cube_of_fair hG g ?_)
      · rw [← hxdef, hcube]; nlinarith
      · rw [← hxdef, hcube]; nlinarith
  · intro S _ c t ϑ
    constructor
    · intro h j hW0 hD
      rw [evalRoot_renameCoeffs] at hD
      obtain ⟨hρ0, ht⟩ := h ((regular_iff 𝒮 c t ϑ).2 ⟨hW0, hD⟩)
      rcases j with i | j
      · simp only [Sum.elim_inl]
        rw [evalRoot_renameCoeffs, evalRoot_cleared 𝒮 c t ϑ _ (hρ i).1 (evalRoot_B_ne_zero 𝒮 (.inr i) hD), hρ0 i, zero_mul]
      · simp only [Sum.elim_inr]
        rw [evalRoot_renameCoeffs, evalRoot_coordEq]
        have hB0 := evalRoot_B_ne_zero 𝒮 (.inl (e j)) hD
        have h2 := ht j
        simp only [Sheet.coord] at h2
        rw [div_eq_iff hB0] at h2
        rw [h2, sub_self]
    · intro h hreg
      obtain ⟨hW0, hD⟩ := (regular_iff 𝒮 c t ϑ).1 hreg
      have hD' : evalRoot (Sum.elim c Empty.elim) t ϑ (renameCoeffs (guard 𝒮)) ≠ 0 := by rwa [evalRoot_renameCoeffs]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hB0 := evalRoot_B_ne_zero 𝒮 (.inr i) hD
        have h2 := h (.inl i) hW0 hD'
        simp only [Sum.elim_inl] at h2
        rw [evalRoot_renameCoeffs, evalRoot_cleared 𝒮 c t ϑ _ (hρ i).1 hB0] at h2
        exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB0)
      · have hB0 := evalRoot_B_ne_zero 𝒮 (.inl (e j)) hD
        have h2 := h (.inr j) hW0 hD'
        simp only [Sum.elim_inr] at h2
        rw [evalRoot_renameCoeffs, evalRoot_coordEq, sub_eq_zero] at h2
        simp only [Sheet.coord]
        rw [div_eq_iff hB0, h2]
end AbcNumberFields.Extra.Towers.Normal.Systems
