import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Calculus.Statement
import AbcConjecture.NumberFields.Calculus.PlaceFormPowers

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded.Over
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Calc BlockC.Place BlockC.Claim
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

section words
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → Witt p}

variable (p dep N y) in
private def wordSpace (w : AbcFoundations.WittJets.LatticeWord (Letter L V)) : Submodule (JetTheory.Kb p) (O (JetTheory.Kb p) dep) :=
  (aWord p dep N y w).map (PolynomialsDegreeLT p dep (JetTheory.Kb p) N).subtype

private theorem mem_wordSpace {w : AbcFoundations.WittJets.LatticeWord (Letter L V)} {Q : O (JetTheory.Kb p) dep} :
    Q ∈ wordSpace p dep N y w ↔ InWord p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem wordSpace_inf (w w' : AbcFoundations.WittJets.LatticeWord (Letter L V)) :
    wordSpace p dep N y (w ⊓ w') = wordSpace p dep N y w ⊔ wordSpace p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem mem_wordSpace_sups {w : AbcFoundations.WittJets.LatticeWord (Letter L V)} {l : List (AbcFoundations.WittJets.LatticeWord (Letter L V))}
    {Q : O (JetTheory.Kb p) dep} (h : Q ∈ wordSpace p dep N y w) (hl : ∀ x ∈ l, Q ∈ wordSpace p dep N y x) :
    Q ∈ wordSpace p dep N y (.sups w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := mem_wordSpace.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := mem_wordSpace.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_wordSpace.2 ⟨h1, h2, h3⟩

private theorem mem_wordSpace_atom {v : V} {T : Finset L} {θ : ℝ} {Q : O (JetTheory.Kb p) dep}
    (h : Q ∈ PolynomialsDegreeLT p dep (JetTheory.Kb p) N) (hQ : Q ∈ indGt dep (JetTheory.Kb p) (y v) (towerIndicator T) (θ * N)) :
    Q ∈ wordSpace p dep N y (.atom (.t v T θ)) :=
  mem_wordSpace.2 ⟨h, hQ⟩
end words

private theorem tr_X_bottom {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime] (y : Pt p L (JetTheory.Kb p)) (l : L)
    (h : 0 < dep l) : tr dep (JetTheory.Kb p) y (X (bottom l h)) = C ((y l).coeff 0) + X (bottom l h) := by
  rw [tr, ev, aeval_X]
  show ((Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) dep) y + uni p dep (JetTheory.Kb p) : Pt p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, uni_coeff_zero l h]
  rfl

private theorem coeff_zero_pow_pow {p : ℕ} [Fact p.Prime] {w : Witt p} (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem placeStage [Size] : PlaceStage := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < templateDepth ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < templateDepth ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have eU : emb (κ := κ) (φ := Unit) (s := s) p (m + 1) (bar p _ _ (X (pl i))) = X (bottom _ hm0) ^ p ^ m := by
    rw [bar, aeval_X, map_pow, uni_coeff_zero (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [eU]
  have dU := fun ω j => X_pow_mem (p := p) (K := JetTheory.Kb p) (ω := ω) hm0 rfl j
  have dπ := fun ω j => X_pow_mem (p := p) (K := JetTheory.Kb p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at dπ
  have dπ1 : (X (bottom _ h0) : O (JetTheory.Kb p) (templateDepth ι κ Unit (m + 1) s)) ∈ weightedDegreeLE p _ _ 1 k := by
    have := PowerLocus.dLe_of_dEq (dπ 1 1)
    rw [pow_one] at this
    exact weightedDegreeLE_mono (by simpa using hk) this
  have dU1 : (X (bottom _ hm0) ^ p ^ m : O (JetTheory.Kb p) (templateDepth ι κ Unit (m + 1) s)) ∈ weightedDegreeLE p _ _ 1 k := by
    have := PowerLocus.dLe_of_dEq (dU 1 1)
    rw [pow_one] at this
    exact weightedDegreeLE_mono (by simpa using hk) this
  have iU : ∀ g : ι → Fin (bT ι (m + 1) s k + 1), tr (templateDepth ι κ Unit (m + 1) s) (JetTheory.Kb p)
      (pointVal (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (bottom _ hm0) ^ p ^ m - X (bottom _ h0)) ∈ weightedDegreeGE p _ _ (towerIndicator (StageTowers κ i)) 1 := fun g => by
    have yM : pointVal (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : Witt p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have yP : pointVal (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : Witt p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : Witt p) = ((g (pl i) : ℕ) : Witt p) := map_natCast _ _
    rw [map_sub, map_pow, tr_X_bottom, tr_X_bottom, yM, yP, add_pow_char_pow, ← map_pow, coeff_zero_pow_pow hw,
      add_sub_add_left_eq_sub]
    have h1 := PowerLocus.dGe_of_dEq (dU (towerIndicator (StageTowers κ i)) 1)
    have h2 := PowerLocus.dGe_of_dEq (dπ (towerIndicator (StageTowers κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, towerIndicator, ite_eq_left (by simp [StageTowers])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have y0 : pointVal (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (bottom _ hm0) ^ p ^ m : O (JetTheory.Kb p) (templateDepth ι κ Unit (m + 1) s)) = U at dU1 iU ⊢
  generalize (X (bottom _ h0) : O (JetTheory.Kb p) (templateDepth ι κ Unit (m + 1) s)) = π at dπ dπ1 iU ⊢
  refine mem_wordSpace.1 ?_
  have eU : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [wordSpace_inf, eU, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ PolynomialsDegreeLT p (templateDepth ι κ Unit (m + 1) s) (JetTheory.Kb p) N :=
    PowerLocus.dLt_of_dLe (dLe_mul (dLe_mul (dLe_pow dπ1 j) (dLe_pow (Submodule.sub_mem _ dU1 dπ1) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + thC k s) * N < j
  · refine Submodule.mem_sup_right (mem_wordSpace_atom hOT ?_)
    rw [y0, indGt_zero, mul_assoc]
    refine PowerLocus.dGt_mul (PowerLocus.zero_le_towerIndicator _)
      (PowerLocus.dGt_of_dGe (PowerLocus.dGe_of_dEq (dπ _ j)) ?_) _
    rwa [towerIndicator, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have grid : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ wordSpace p _ N (pointVal (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (StageTowers κ i) (2 * thC k s))) := fun g =>
      mem_wordSpace_atom hOT (mul_pow_mul_mem (PowerLocus.zero_le_towerIndicator _) (iU g) (by
        rw [Nat.cast_sub hjE]
        linarith) _ _)
    refine Submodule.mem_sup_left (mem_wordSpace_sups (grid _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact grid _

end AbcNumberFields.BlockC.Gridded.Over
