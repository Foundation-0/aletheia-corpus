/- Reading edition
Defines a recursive Newton iteration for higher Witt coordinates using the inverse reduced
Jacobian raised to p powers, and proves its defining equation, filtration membership and
evaluation correctness.
-/

import P.ExplicitBounds.W.WeightedWittPerturbationAndAuxiliaryBounds
import P.ExplicitBounds.I.ImplicitWittExpansionRecursion
import P.ExplicitBounds.S.SlopedWittVectorFiltration
import P.ExplicitBounds.W.WittPolynomialEvaluationLinearization

section

noncomputable section

namespace ArithBounds.ProjectiveEstimates.OrderedLevels.FiltrationTools

open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ProjectiveEstimates.WittDegree
  ProjectiveEstimates.WittDegree.DegreeBounds2

section CombinationSystem

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

def reducedJacobian (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i l => (pderiv l (f i)).map (WittVector.constantCoeff (p := p) (R := K))

variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
  [IsScalarTower K (MvPolynomial (Fin s) K) F]

def coordinateVariable (m k : ℕ) (l : Fin s) : Construction6.WittChartPoly F s m := if h : k < m then X (l, ⟨k, h⟩)
    else 0

def wittLiftVector (m : ℕ) (e : ℕ → Fin s → Construction6.WittChartPoly F s m) (l : Fin s) : WittVector p
    (Construction6.WittChartPoly F s m) :=
  Construction6.wittOfInitialCoeffs p (C (algebraMap _ F (X l : MvPolynomial (Fin s) K)))
      fun k : Fin m => e k l

def inverseJacobianPower (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (k : ℕ) (i l : Fin s) : F :=
  ((algebraMap _ F (reducedJacobian p f).det)⁻¹ * algebraMap _ F ((reducedJacobian p f).adjugate i l)) ^ p ^ (k + 1)

def newtonStep (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ)
    (e : ℕ → Fin s → Construction6.WittChartPoly F s m) (k : ℕ) (i : Fin s) : Construction6.WittChartPoly F
        s m :=
  ∑ l, C (inverseJacobianPower p f k i l) * (coordinateVariable m k l -
    (eval₂ (constantLift p K (Construction6.WittChartPoly F s m))
        (fun l' => FilteredWittAux.truncWitt k (wittLiftVector (K := K) p m e l')) (f l)).coeff (k + 1))

def newtonSolution (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ) : ℕ → Fin s →
    Construction6.WittChartPoly F s m :=
  WittDegree.DegreeBounds2.recursiveSeq (newtonStep p f m)

omit [Fact p.Prime] [CharP K p] [Algebra K F] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem translate_lift_congr (m : ℕ) {e e' : ℕ → Fin s → Construction6.WittChartPoly F s m} {k : ℕ}
    (h : ∀ n < k, e n = e' n) (l : Fin s) :
    FilteredWittAux.truncWitt k (wittLiftVector (K := K) p m e l) =
        FilteredWittAux.truncWitt k (wittLiftVector (K := K) p m e' l) := by
  refine WittVector.ext fun n => ?_
  rw [WittDegree.DegreeBounds2.coeff_translateWitt, WittDegree.DegreeBounds2.coeff_translateWitt]
  split_ifs with hn
  · rcases n with _ | n
    · rfl
    · change (if h : n < m then e (⟨n, h⟩ : Fin m) l else 0) =
        (if h : n < m then e' (⟨n, h⟩ : Fin m) l else 0)
      split_ifs with hm
      · exact congrFun (h n (by omega)) l
      · rfl
  · rfl

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem newtonSolution_eq (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m k : ℕ) :
    newtonSolution (F := F) p f m k = newtonStep p f m (newtonSolution p f m) k := by
  unfold newtonSolution
  refine WittDegree.DegreeBounds2.recursiveSeq_eq _ (fun e e' k h => ?_) k
  unfold newtonStep
  have ht : (fun l' => FilteredWittAux.truncWitt k (wittLiftVector (K := K) p m e l')) =
      fun l' => FilteredWittAux.truncWitt k (wittLiftVector (K := K) p m e' l') :=
    funext (translate_lift_congr p m h)
  rw [ht]

omit [CharP K p] in
theorem eval2_coeff_succ_mem_filtration {S : Type} [CommRing S] [CharP S p] [Algebra K S] (Ψ : Filtration2 S)
    (hMono14 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K S r ∈ Ψ.F 0) (κ α β g : ℕ)
    (P : MvPolynomial (Fin s) (WittVector p K)) (hP : P.totalDegree ≤ g)
    (b : Fin s → WittVector p S)
    (j : ℕ) (hConstMem : ∀ l, (b l).coeff 0 ∈ Ψ.F κ)
    (hb : ∀ l n, 1 ≤ n → n ≤ j → (b l).coeff n ∈ Ψ.F ((α * n - β : ℤ) * (p : ℤ) ^ n))
    (hbz : ∀ l n, j < n → (b l).coeff n = 0) (μ : ℤ) (h1 : (κ * g : ℤ) ≤ μ)
    (h2 : (κ * g - α + α * (j + 1) : ℤ) ≤ μ) (h3 : (κ * g - 2 * β + α * (j + 1) : ℤ) ≤ μ) :
    (eval₂ (constantLift p K S) b P).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
  classical
  have ball : ∀ a : ℕ, ∃ Φ : Filtration2 (WittVector p S), Monotone Φ.F ∧
      ∀ γ w, w ∈ Φ.F γ ↔ CoeffFiltrationBound p Ψ a γ (j + 1) w := fun a =>
    ⟨slopedWittFiltration p hMono14 a (j + 1), sloped_witt_filtration_mono hMono14, fun _ _ => mem_sloped_witt_filtration_iff hMono14⟩
  obtain ⟨Ψ₁, hPsiOneProp, hPsiOneLift⟩ := ball α
  obtain ⟨psiPrime, hPsiPrimeMonic, hPsiLift⟩ := ball 0
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hSubsetPsiOne : ∀ (γ : ℤ) w, HasWittDegreeBound Ψ γ (j + 1) w → w ∈ Ψ₁.F γ :=
    fun γ w h => (hPsiOneLift γ w).2 (CoeffFiltrationBound.of_hasWittDegreeBound hMono14 h)
  have hSubsetPsiPrime : ∀ (γ : ℤ) w, HasWittDegreeBound Ψ γ (j + 1) w → w ∈ psiPrime.F γ :=
    fun γ w h => (hPsiLift γ w).2 (CoeffFiltrationBound.of_hasWittDegreeBound hMono14 h)
  have shift : ∀ (γ : ℤ) w, HasWittDegreeBound Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (hPsiOneLift _ w).2 (CoeffFiltrationBound.of_hasWittDegreeBound_coeff_zero hMono14 h h0)
  have hPsiPrimeSubset : ∀ (γ : ℤ) w, w ∈ psiPrime.F γ → HasWittDegreeBound Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (hPsiLift γ w).1 h k hk
  have hTeichmuller : ∀ (γ : ℤ) (t : S), t ∈ Ψ.F γ → HasWittDegreeBound Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, HasWittDegreeBound Ψ 0 (j + 1) (constantLift p K S r) := by
    intro r k _
    rw [zero_mul, constantLift, WittVector.map_coeff]
    exact hc _
  set c := constantLift p K S with hcDef
  have hc₁ : ∀ r, c r ∈ Ψ₁.F 0 := fun r => hSubsetPsiOne 0 _ (hcst r)
  have hc₀ : ∀ r, c r ∈ psiPrime.F 0 := fun r => hSubsetPsiPrime 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Fin s → WittVector p S,
      ∀ o, a o = WittVector.teichmuller p ((b o).coeff 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin s → WittVector p S, ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (b o).coeff k := ⟨_, fun _ => rfl⟩
  have hbEq : ∀ o, b o = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hSubsetPsiOne _ _ (hTeichmuller _ _ (hConstMem o))
  have ha₀ : ∀ o, a o ∈ psiPrime.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hSubsetPsiPrime _ _ (hTeichmuller _ _ (hConstMem o))
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((β : ℕ) : ℤ)) := by
    intro o
    refine (hPsiOneLift _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with hkNonneg
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      by_cases hnj : n + 1 ≤ j
      · convert hb o (n + 1) (by omega) hnj using 2
        push_cast; ring
      · rw [hbz o (n + 1) (by omega)]
        exact zero_mem _
  obtain ⟨hPa, hPDegree⟩ := filtered_eval_and_taylor_remainder c Ψ₁ κ β g a h P hPsiOneProp hc₁
    (fun o => ⟨ha₁ o, hh₁ o⟩) hP
  have hDegreeBound : ∀ Q : MvPolynomial (Fin s) (WittVector p K), Q.totalDegree ≤ g →
      eval₂ c a Q ∈ psiPrime.F ((κ * g : ℕ) : ℤ) := fun Q hQ =>
    (filtered_eval_and_taylor_remainder c psiPrime κ 0 g a 0 Q
      hPsiPrimeMonic hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
  obtain ⟨tt, httProp⟩ : ∃ tt : Fin s → WittVector p S, ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have hPderivDeg : ∀ o, (pderiv o P).totalDegree ≤ g :=
      fun o => (WittDegree.DegreeBounds2.totalDegree_pderiv_le3 o P).trans hP
  have httBound : ∀ o, HasWittDegreeBound Ψ ((κ * g : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [httProp]; exact hTeichmuller _ _ (by simpa using hPsiPrimeSubset _ _ (hDegreeBound _ (hPderivDeg o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o P) - tt o ∈ Ψ₁.F (((κ * g : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (hPsiPrimeSubset _ _ (sub_mem (hDegreeBound _ (hPderivDeg o)) (hSubsetPsiPrime _ _ (httBound o)))) ?_
    change WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o P) - tt o) = 0
    rw [map_sub, httProp]
    exact sub_eq_zero.2 rfl
  obtain ⟨gradedPiece, hp1, hp2, hp3, hGradedSum⟩ : ∃ gradedPiece : Bool × Option (Fin s) → WittVector p S,
      gradedPiece (false, none) = eval₂ c a P ∧
      gradedPiece (true, none) = eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o ∧
      (∀ o, gradedPiece (false, some o) = tt o * h o) ∧
      (∀ o, gradedPiece (true, some o) = (eval₂ c a (pderiv o P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o)
        (eval₂ c a P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) P = ∑ x, gradedPiece x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun index2 => gradedPiece (true, index2)),
      Fintype.sum_option (fun index2 => gradedPiece (false, index2)), hp1, hp2]
    simp only [hp3, hGradedSum]
    have e1 : ∑ o, eval₂ c a (pderiv o P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hCastMul : (((κ * g : ℕ) : ℤ)) = (κ * g : ℤ) := by push_cast; ring
  have hBetaNonneg : (0 : ℤ) ≤ β := Int.natCast_nonneg β
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Fin s))),
      ArithBounds.CoeffFiltrationBound p Ψ α ((κ * g : ℕ) : ℤ) (j + 1) (gradedPiece x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (hPsiOneLift _ _).1 hPa
    · rw [hp3]
      exact (hPsiOneLift _ _).1 (hPsiOneProp (by linarith) (Ψ₁.mul (hSubsetPsiOne _ _ (httBound o)) (hh₁ o)))
    · rw [hp2]; exact (hPsiOneLift _ _).1 (hPsiOneProp (by linarith) hPDegree)
    · rw [hGradedSum]; exact (hPsiOneLift _ _).1 (hPsiOneProp (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have hSumBound := CoeffFiltrationBound.sum_coeff_sub_mem hMono14 Finset.univ gradedPiece hball le_rfl
  have hLevelShift : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ + α * ((j + 1 : ℕ) : ℤ) ≤ μ →
      w.coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    exact hMono14 (mul_le_mul_of_nonneg_right hγ (pow_nonneg hp _)) ((hPsiOneLift γ w).1 hw (j + 1) le_rfl)
  have hCoeffMem : ∀ x, (gradedPiece x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]
      have h0 := hPsiPrimeSubset _ _ (hDegreeBound P hP) (j + 1) le_rfl
      exact hMono14 (mul_le_mul_of_nonneg_right (by rw [hCastMul]; exact h1) (pow_nonneg hp _)) h0
    · rw [hp3, httProp, WittAuxiliary.teichmuller_mul_coeff2, hh]
      simp [hbz o (j + 1) (by omega)]
    · rw [hp2]; exact hLevelShift _ _ hPDegree (by push_cast at h3 ⊢; linarith)
    · rw [hGradedSum]; exact hLevelShift _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by push_cast at h2 ⊢; linarith)
  have hle : (((κ * g : ℕ) : ℤ) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      μ * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast at h2 ⊢; linarith) (pow_nonneg hp _)
  have hCoeffSub : (∑ x, gradedPiece x).coeff (j + 1) - ∑ x, (gradedPiece x).coeff (j + 1) +
      ∑ x, (gradedPiece x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) :=
    add_mem (hMono14 hle hSumBound) (sum_mem fun x _ => hCoeffMem x)
  rw [sub_add_cancel] at hCoeffSub
  rw [show b = a + h from funext hbEq, hsum]
  exact hCoeffSub

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem newtonSolution_mem_filtration (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (g : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) [CharP (Construction6.WittChartPoly F s m) p] (Ψ : Filtration2
        (Construction6.WittChartPoly F s m))
    (hMono14 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K (Construction6.WittChartPoly F s m) r ∈ Ψ.F 0) (κ α
        β τ : ℕ)
    (h0 : ∀ l, C (algebraMap _ F (X l : MvPolynomial (Fin s) K)) ∈ Ψ.F κ)
    (hM : ∀ k i l, C (inverseJacobianPower p f k i l) ∈ Ψ.F (τ * (p : ℤ) ^ (k + 1)))
    (hY : ∀ k l, k < m → coordinateVariable m k l ∈ Ψ.F ((α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1)))
    (hα : κ * g + β + τ ≤ α) (hβ : κ * g + τ ≤ β) :
    ∀ k < m, ∀ i, newtonSolution p f m k i ∈ Ψ.F ((α * (k + 1) - β : ℤ) * (p : ℤ) ^ (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  have hAlphaGe : (κ * g + β + τ : ℤ) ≤ α := by exact_mod_cast hα
  have hBetaGe : (κ * g + τ : ℤ) ≤ β := by exact_mod_cast hβ
  have hkNonneg : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  rw [newtonSolution_eq, newtonStep]
  have hsplit : ((α * (k + 1) - β : ℤ)) * (p : ℤ) ^ (k + 1) =
      (τ : ℤ) * (p : ℤ) ^ (k + 1) + (α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1) := by ring
  rw [hsplit]
  refine sum_mem fun l _ => Ψ.mul (hM k i l) (sub_mem (hY k l hk) ?_)
  refine eval2_coeff_succ_mem_filtration p Ψ hMono14 hc κ α β g (f l) (hf l) _ k ?_ ?_ ?_ _ ?_ ?_ ?_
  · intro l'
    rw [WittDegree.DegreeBounds2.coeff_translateWitt, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k))]
    exact h0 l'
  · intro l' n hn1 hnk
    rw [WittDegree.DegreeBounds2.coeff_translateWitt, ite_eq_left_of_eq_true _ _ (eq_true hnk)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hnLt : n' < m := by omega
    have e : (wittLiftVector (K := K) p m (newtonSolution (F := F) p f m) l').coeff (n' + 1) =
        newtonSolution (F := F) p f m n' l' := by
      change (if h : n' < m then newtonSolution p f m ((⟨n', h⟩ : Fin m) : ℕ) l' else 0) = _
      simp only [hnLt, dite_true]
    rw [e]
    convert ih n' (by omega) hnLt l' using 2
    push_cast
    ring
  · intro l' n hn
    rw [WittDegree.DegreeBounds2.coeff_translateWitt, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · nlinarith
  · linarith
  · linarith

end CombinationSystem

section Universal

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

omit [CharP K p] in
theorem coeff_zero_witt_eval {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    (Construction6.wittEval p K x P).coeff 0 =
      aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) := by
  change WittVector.constantCoeff (p := p) (eval₂ (WittVector.map (algebraMap K A)) x P) = _
  rw [eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

omit [CharP K p] in
theorem map_witt_eval3 {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ψ : A →ₐ[K] B) (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map (ψ : A →+* B) (Construction6.wittEval p K x P) =
      Construction6.wittEval p K (fun l => WittVector.map (ψ : A →+* B) (x l)) P := by
  change WittVector.map _ (eval₂ _ x P) = eval₂ _ _ P
  rw [eval₂_comp_left]
  congr 1
  refine RingHom.ext fun r => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff]

theorem adjugate_frobenius_solve {L : Type} [Field L] [CharP L p] (n : ℕ) (d : L) (hd : d ≠ 0)
    (A J : Matrix (Fin s) (Fin s) L) (hAdjugate : A * J = d • 1) (z : Fin s → L) (i : Fin s) :
    ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l' = z i := by
  classical
  have key : ∀ l', ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n = if i = l' then 1 else 0 := by
    intro l'
    have e1 : ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n =
        (∑ l, d⁻¹ * A i l * J l l') ^ p ^ n := by
      rw [sum_pow_char_pow]
      exact Finset.sum_congr rfl fun l _ => (mul_pow _ _ _).symm
    have e2 : ∑ l, d⁻¹ * A i l * J l l' = d⁻¹ * (A * J) i l' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, hAdjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, inv_mul_cancel₀ hd, one_pow]
    · rw [mul_zero, mul_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  calc ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l'
      = ∑ l', (∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n) * z l' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = z i := by simp [key]

theorem newtonSolution_eval_spec (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
    [IsScalarTower K (MvPolynomial (Fin s) K) F]
    {L : Type} [Field L] [Algebra K L] (liftHom4 : F →+* L) (x : Fin s → WittVector p L)
    (hLiftEval3 : ∀ a : MvPolynomial (Fin s) K, liftHom4 (algebraMap _ F a) = aeval (fun l => (x l).coeff 0) a)
    (hΔ : aeval (fun l => (x l).coeff 0) (reducedJacobian p f).det ≠ 0) (m : ℕ) :
    ∀ k < m, ∀ i, eval₂ liftHom4
        (fun v : Fin s × Fin m => (Construction6.wittEval p K x (f v.1)).coeff (v.2 + 1))
      (newtonSolution (F := F) p f m k i) = (x i).coeff (k + 1) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set y : Fin s × Fin m → L := fun v => (Construction6.wittEval p K x (f v.1)).coeff (v.2 + 1) with hy
  set φ : Construction6.WittChartPoly F s m →+* L := eval₂Hom liftHom4 y with hφ
  have hEvalEq : ∀ Q, eval₂ liftHom4 y Q = φ Q := fun Q => rfl
  have hPhiC : ∀ r, φ (C r) = liftHom4 r := fun r => eval₂_C _ _ _
  have hPhiX : ∀ v, φ (X v) = y v := fun v => eval₂_X _ _ _
  have hAlgebraMap : ∀ r : K, liftHom4 (algebraMap K F r) = algebraMap K L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) F, hLiftEval3,
      MvPolynomial.algebraMap_eq, aeval_C]
  have hMapLift : ∀ w : WittVector p K, WittVector.map φ (constantLift p K (Construction6.WittChartPoly F s m) w) =
      constantLift p K L w := by
    intro w
    refine WittVector.ext fun n => ?_
    rw [constantLift, constantLift, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, hPhiC, hAlgebraMap]
  set phiAlg2 : MvPolynomial (Fin s) K →+* L := (aeval fun l => (x l).coeff 0).toRingHom with hPsiNonneg
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  rw [hEvalEq]
  have hTranslate : ∀ l', FilteredWittAux.truncWitt k (x l') =
      WittVector.map φ (FilteredWittAux.truncWitt k (wittLiftVector (K := K) p m (newtonSolution (F := F) p f m) l')) := by
    intro l'
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, WittDegree.DegreeBounds2.coeff_translateWitt, WittDegree.DegreeBounds2.coeff_translateWitt]
    split_ifs with hn
    · rcases n with _ | n
      · change (x l').coeff 0 = φ (C (algebraMap _ F (X l' : MvPolynomial (Fin s) K)))
        rw [hPhiC, hLiftEval3, aeval_X]
      · have hnm : n < m := by omega
        change (x l').coeff (n + 1) = φ (if h : n < m then newtonSolution (F := F) p f m n l' else 0)
        simp only [hnm, ↓reduceDIte]
        rw [← hEvalEq, ih n (by omega) hnm l']
    · rw [map_zero]
  have hL := witt_eval_coeff_succ_expansion p (constantLift p K L) x
  have hPhiEval : ∀ l, φ ((eval₂ (constantLift p K (Construction6.WittChartPoly F s m))
      (fun l' => FilteredWittAux.truncWitt k (wittLiftVector (K := K) p m (newtonSolution (F :=
          F) p f m) l')) (f l)).coeff (k + 1)) =
      (eval₂ (constantLift p K L) (fun l' => FilteredWittAux.truncWitt k (x l')) (f l)).coeff (k + 1) := by
    intro l
    rw [← WittVector.map_coeff, eval₂_comp_left]
    congr 2
    · exact RingHom.ext hMapLift
    · funext l'
      exact (hTranslate l').symm
  have hCoeffZero : ∀ l l', (eval₂ (constantLift p K L) x (pderiv l' (f l))).coeff 0 = phiAlg2 (reducedJacobian p f l l') :=
    fun l l' => coeff_zero_witt_eval p x _
  have hCoeffDiff : ∀ l, y (l, ⟨k, hk⟩) -
      (eval₂ (constantLift p K L) (fun l' => FilteredWittAux.truncWitt k (x l')) (f l)).coeff (k + 1) =
      ∑ l', phiAlg2 (reducedJacobian p f l l') ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    have h := hL (f l) k
    simp only [hCoeffZero] at h
    change (eval₂ (constantLift p K L) x (f l)).coeff (k + 1) - _ = _
    rw [h]
    ring
  have hAdjugate : ((reducedJacobian p f).adjugate.map phiAlg2) * ((reducedJacobian p f).map phiAlg2) =
      phiAlg2 (reducedJacobian p f).det • 1 := by
    have h := congrArg (RingHom.mapMatrix phiAlg2) (Matrix.adjugate_mul (reducedJacobian p f))
    rw [map_mul] at h
    refine h.trans ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [newtonSolution_eq, newtonStep, map_sum]
  have hPhiTerm : ∀ l, φ (C (inverseJacobianPower p f k i l) * (coordinateVariable m k l -
      (eval₂ (constantLift p K (Construction6.WittChartPoly F s m))
        (fun l' => FilteredWittAux.truncWitt k (wittLiftVector (K := K) p m (newtonSolution (F := F) p f m) l'))
        (f l)).coeff (k + 1))) =
      ((phiAlg2 (reducedJacobian p f).det)⁻¹ * ((reducedJacobian p f).adjugate.map phiAlg2) i l) ^ p ^ (k + 1) *
        ∑ l', ((reducedJacobian p f).map phiAlg2) l l' ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    rw [map_mul, map_sub, hPhiEval, hPhiC, coordinateVariable]
    simp only [hk, ↓reduceDIte]
    rw [hPhiX, hCoeffDiff, inverseJacobianPower, map_pow, map_mul, map_inv₀, hLiftEval3, hLiftEval3]
    rfl
  simp only [hPhiTerm]
  exact adjugate_frobenius_solve p (k + 1) _ hΔ _ _ hAdjugate _ i

def genericWittVector (s : ℕ) : Fin s → WittVector p (MvPolynomial (Fin s × ℕ) K) :=
  fun l => WittVector.mk p fun n => X (l, n)

theorem newtonSolution_lift_spec (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hΔ : (reducedJacobian p f).det ≠ 0) (m : ℕ) (k : ℕ) (hk : k < m) (i : Fin s) :
    letI U := MvPolynomial (Fin s × ℕ) K
    letI F := FractionRing (MvPolynomial (Fin s) K)
    letI L := FractionRing U
    letI ι₀ : MvPolynomial (Fin s) K →+* L :=
      (algebraMap U L).comp (rename fun l : Fin s => (l, 0)).toRingHom
    ∃ hι : Function.Injective ι₀,
      eval₂ (IsFractionRing.lift hι) (fun v : Fin s × Fin m =>
          algebraMap U L ((Construction6.wittEval p K (genericWittVector p s) (f v.1)).coeff (v.2 + 1)))
        (newtonSolution (F := F) p f m k i) = algebraMap U L (X (i, k + 1)) := by
  classical
  have hRenameInj : Function.Injective (rename fun l : Fin s => ((l, 0) : Fin s × ℕ) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s × ℕ) K) :=
    rename_injective _ fun a b h => by simpa using congrArg Prod.fst h
  have hι : Function.Injective ((algebraMap (MvPolynomial (Fin s × ℕ) K)
      (FractionRing (MvPolynomial (Fin s × ℕ) K))).comp
      (rename fun l : Fin s => ((l, 0) : Fin s × ℕ)).toRingHom) :=
    (IsFractionRing.injective _ _).comp hRenameInj
  refine ⟨hι, ?_⟩
  set U := MvPolynomial (Fin s × ℕ) K
  set L := FractionRing U
  let genericPoint : Fin s → WittVector p L := fun l => WittVector.map (algebraMap U L) (genericWittVector p s l)
  have hx0 : ∀ l, (genericPoint l).coeff 0 = algebraMap U L (X (l, 0)) := fun l => by
    simp [genericPoint, genericWittVector, WittVector.map_coeff]
  have hAevalEq : ∀ a : MvPolynomial (Fin s) K, aeval (fun l => (genericPoint l).coeff 0) a =
      algebraMap U L (rename (fun l : Fin s => ((l, 0) : Fin s × ℕ)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [aeval_C, rename_C, IsScalarTower.algebraMap_apply K U L]; rfl
    | add a b ha hb => simp [ha, hb]
    | mul_X a l ha =>
      simp only [map_mul, aeval_X, rename_X]
      rw [ha, hx0]
  have hLiftEval3 : ∀ a : MvPolynomial (Fin s) K,
      IsFractionRing.lift hι (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)) a) =
      aeval (fun l => (genericPoint l).coeff 0) a := by
    intro a
    rw [IsFractionRing.lift_algebraMap, hAevalEq]
    rfl
  have hDetNeZero : aeval (fun l => (genericPoint l).coeff 0) (reducedJacobian p f).det ≠ 0 := by
    rw [← hLiftEval3]
    exact fun h => hΔ ((injective_iff_map_eq_zero
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)))).1
      (IsFractionRing.injective _ _) _ ((map_eq_zero _).1 h))
  have hy : (fun v : Fin s × Fin m =>
      algebraMap U L ((Construction6.wittEval p K (genericWittVector p s) (f v.1)).coeff (v.2 + 1)))
      = fun v => (Construction6.wittEval p K genericPoint (f v.1)).coeff (v.2 + 1) := by
    funext v
    change _ = (Construction6.wittEval p K
        (fun l => WittVector.map ((IsScalarTower.toAlgHom K U L : U →ₐ[K] L) :
      U →+* L) (genericWittVector p s l)) (f v.1)).coeff _
    rw [← map_witt_eval3, WittVector.map_coeff]
    rfl
  rw [hy, newtonSolution_eval_spec p f _ genericPoint hLiftEval3 hDetNeZero m k hk i]
  change (WittVector.map (algebraMap U L) (genericWittVector p s i)).coeff (k + 1) = _
  rw [WittVector.map_coeff]
  rfl

end Universal

end ArithBounds.ProjectiveEstimates.OrderedLevels.FiltrationTools
