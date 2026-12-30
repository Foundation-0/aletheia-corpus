import AbcConjecture.NumberFields.Calculus.SubmoduleDegrees
import AbcConjecture.NumberFields.Calculus.PlaceFormDegrees

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open Claim

namespace Place
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def bottom (l : L) (h : 0 < dep l) : Var dep := ⟨(l, 0), h⟩

theorem uni_coeff_zero (l : L) (h : 0 < dep l) : (uni p dep K l).coeff 0 = X (bottom l h) := by
  simp only [uni, WittVector.coeff_mk]
  exact dif_pos h

theorem tr_X_zero (y : L → ℤ) (l : L) (h : 0 < dep l) :
    tr dep K (auxiliaryPoint p K y) (X (bottom l h)) = (y l : O K dep) + X (bottom l h) := by
  rw [tr, Pt.map_integerPoint, ev_X]
  show ((auxiliaryPoint p (O K dep) y + uni p dep K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, coeff_zero_integerPoint, uni_coeff_zero l h]

theorem sub_eval_mem {ι : Type} (hω : ∀ l, 0 ≤ ω l) (ψ : MvPolynomial ι ℤ →+* O K dep) (g : ι → ℤ)
    (h : ∀ l, ψ (X l) - (g l : O K dep) ∈ weightedDegreeGE p dep K ω 1) (F : MvPolynomial ι ℤ) :
    ψ F - ((eval g F : ℤ) : O K dep) ∈ weightedDegreeGE p dep K ω 1 := by
  have mul : ∀ {Q : O K dep} (R : O K dep), Q ∈ weightedDegreeGE p dep K ω 1 → Q * R ∈ weightedDegreeGE p dep K ω 1 := fun R hQ => by
    simpa using dGe_mul hQ (mem_dGe.2 fun a _ => deg_nonneg hω a : R ∈ weightedDegreeGE p dep K ω 0)
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG =>
    rw [map_add, map_add, Int.cast_add, add_sub_add_comm]
    exact Submodule.add_mem _ hF hG
  | mul_X F l hF =>
    have e : ψ (F * X l) - ((eval g (F * X l) : ℤ) : O K dep) =
        (ψ F - ((eval g F : ℤ) : O K dep)) * ψ (X l) + (ψ (X l) - (g l : O K dep)) * ((eval g F : ℤ) : O K dep) := by
      rw [map_mul, map_mul, eval_X, Int.cast_mul]
      ring
    rw [e]
    exact Submodule.add_mem _ (mul _ hF) (mul _ (h l))

theorem X_pow_mem {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (bottom l h) ^ p ^ m) ^ j : O K dep) ∈ dEq p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := PowerLocus.X_pow_dEq (p := p) (K := K) (ω := ω) (bottom l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * dv p (bottom l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact dEq_pow (e ▸ h1) j

theorem mul_pow_mul_mem [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : Pt p L K} {Q : O K dep} (h : tr dep K y Q ∈ weightedDegreeGE p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : O K dep) : R * Q ^ a * R' ∈ indGt dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine indGt_mul hω ?_ _
  rw [indGt, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact PowerLocus.dGt_of_dGe (dGe_pow h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

theorem tr_bar_sub_mem {T : Finset (TemplateTower ι κ φ s)} (hT : ∀ l, Sum.inl l ∈ T) (y : TemplateTower ι κ φ s → ℤ)
    (F : MvPolynomial ι ℤ) :
    tr (templateDepth ι κ φ (m + 1) s) _ (auxiliaryPoint p _ y) (emb p (m + 1) (bar p _ _ (MvPolynomial.map (Int.castRingHom _) F))) -
      ((eval (fun l => y (.inl l)) F : ℤ) : O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) ∈ weightedDegreeGE p _ _ (towerIndicator T) 1 := by
  refine sub_eval_mem (PowerLocus.zero_le_towerIndicator T)
    ((((tr (templateDepth ι κ φ (m + 1) s) _ (auxiliaryPoint p _ y)).comp ((emb p (m + 1)).comp
      (bar p (fun _ : ι => m + 1) (JetTheory.Kb p)))).toRingHom).comp (MvPolynomial.map (Int.castRingHom _))) _
    (fun l => ?_) F
  have h0 : 0 < templateDepth ι κ φ (m + 1) s (.inl l) := Nat.succ_pos m
  have e2 : emb (κ := κ) (φ := φ) (s := s) p (m + 1) ((uni p (fun _ : ι => m + 1) (JetTheory.Kb p) l).coeff 0) =
      X (bottom _ h0) := by
    rw [uni_coeff_zero l (Nat.succ_pos m)]
    exact rename_X _ _
  have e3 : ((y (.inl l) : ℤ) : O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) ^ p ^ m = y (.inl l) :=
    map_intCast (iterateFrobenius (O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) p m) _
  show tr (templateDepth ι κ φ (m + 1) s) _ (auxiliaryPoint p _ y) (emb p (m + 1) (bar p (fun _ : ι => m + 1) (JetTheory.Kb p)
    (MvPolynomial.map (Int.castRingHom _) (X l)))) - _ ∈ _
  rw [map_X, bar, aeval_X, map_pow, map_pow, e2, tr_X_zero, Nat.add_sub_cancel, add_pow_char_pow, e3,
    add_sub_cancel_left]
  have := PowerLocus.dGe_of_dEq (X_pow_mem (p := p) (K := JetTheory.Kb p) (ω := towerIndicator T) h0 rfl 1)
  rwa [pow_one, Nat.cast_one, one_mul, towerIndicator, if_pos (hT l)] at this
end Place
open Place

theorem uniformizerPowMem_holds : UniformizerPowMem := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ c4 c5 _ z ρ u p _ N y' hu _ _ hy i f gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have cong : ∀ v l, yv (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ templateDepth ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold templateDepth; split <;> omega))
  have dU := (c9d ι κ φ (m + 1) s k (fun _ => 0) u p c4 (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : TemplateTower ι κ φ s → ℤ => tr_bar_sub_mem (p := p) (m := m) (T := StageTowers (ι := ι) (φ := φ) κ i)
    (fun l => by simp [StageTowers]) y (u i f)
  generalize emb (κ := κ) (φ := φ) (s := s) p (m + 1) (bar p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at dU iU ⊢
  have h0 : 0 < templateDepth ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have tπ := fun y => tr_X_zero (p := p) (K := JetTheory.Kb p) y _ h0
  have dπ := fun ω j => X_pow_mem (p := p) (K := JetTheory.Kb p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at dπ
  generalize (X (bottom _ h0) : O (JetTheory.Kb p) (templateDepth ι κ φ (m + 1) s)) = π at tπ dπ
  have dπ1 : π ∈ weightedDegreeLE p _ _ 1 k := by
    have := PowerLocus.dLe_of_dEq (dπ 1 1)
    rw [pow_one] at this
    exact weightedDegreeLE_mono (by simpa using hk) this
  refine mem_wordSubmodule_iff.1 ?_
  have eU : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [wordSubmodule_inf_eq_sup, eU, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ PolynomialsDegreeLT p (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) N :=
    PowerLocus.dLt_of_dLe (dLe_mul (dLe_mul (dLe_pow dπ1 j) (dLe_pow (Submodule.sub_mem _ dU dπ1) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + thC k s) * N < j
  · refine Submodule.mem_sup_right (mem_wordSubmodule_iff.2 ⟨hOT, h1f p _ _ _ _ _ _ (fun l _ => cong (.inl ()) l) subset_rfl ?_⟩)
    have e : auxiliaryPoint p (JetTheory.Kb p) (yv (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, indGt_zero, mul_assoc]
    refine PowerLocus.dGt_mul (PowerLocus.zero_le_towerIndicator _)
      (PowerLocus.dGt_of_dGe (PowerLocus.dGe_of_dEq (dπ _ j)) ?_) _
    rwa [towerIndicator, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : TemplateTower ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ indGt (templateDepth ι κ φ (m + 1) s) (JetTheory.Kb p) (auxiliaryPoint p (JetTheory.Kb p) y)
          (towerIndicator (StageTowers κ i)) (2 * thC k s * N) := fun y e => by
      have h1 := PowerLocus.dGe_of_dEq (dπ (towerIndicator (StageTowers κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, towerIndicator, if_pos (by simp [StageTowers])] at h1
      refine mul_pow_mul_mem (PowerLocus.zero_le_towerIndicator _) ?_ ?_ _ _
      · rw [map_sub, tπ, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub hjE]
        linarith
    have grid : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ AA p (templateDepth ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (StageTowers κ i) (2 * thC k s))) := fun g =>
      mem_wordSubmodule_iff.2 ⟨hOT, h1f p _ _ _ _ _ _ (fun l _ => cong (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [yv]))⟩
    refine Submodule.mem_sup_left (mem_wordSubmodule_sups (grid _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact grid g

end AbcNumberFields.BlockC
