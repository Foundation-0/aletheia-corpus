/- Reading edition
Constructs successive implicit Witt coordinates by recursion on earlier coefficients and
proves their evaluation identities and filtration bounds under the stated Witt and Taylor
estimates.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialChartRequirementsPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformSelection.AuxVar

namespace WittRootCoefficientRepresentation

open MvPolynomial WittAuxiliary

section SeqSection

def prefixRecursion {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then prefixRecursion step k else 0) j
termination_by j

theorem prefix_recursion_eq {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (hStepCongr : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    prefixRecursion step j = step (prefixRecursion step) j := by
  rw [prefixRecursion]
  exact hStepCongr _ _ _ fun k hk => by simp [hk]

end SeqSection

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem pow_mem_mul (Φ : filtrationScore K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) :
    x ^ n ∈ Φ.F (n * a) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact Φ.mul ih hx

theorem eval_mem_filtration_of_totalDegree_le (Φ : filtrationScore K R s H) {Λ σ : Type} [CommRing Λ] (c : Λ →+* R)
    (hc : ∀ r, c r ∈ Φ.F 0) (x : σ → R) (hx : ∀ v, x v ∈ Φ.F 1) {Q : MvPolynomial σ Λ} {d : ℕ}
    (hQ : Q.totalDegree ≤ d) : eval₂ c x Q ∈ Φ.F d := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hMonomialMem : ∀ t : Finset σ, ∏ v ∈ t, x v ^ b v ∈ Φ.F (∑ v ∈ t, b v) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert v t hWitness ih =>
      rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
      simpa using Φ.mul (pow_mem_mul Φ (hx v) (b v)) ih
  have hle : ∑ v ∈ b.support, b v ≤ d := (le_totalDegree hb).trans hQ
  exact Φ.mono hle (by simpa using Φ.mul (hc (Q.coeff b)) (hMonomialMem b.support))

theorem totalDegree_pderiv_le13 {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem coeff_zero_evalWittVector (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {R : Type} [CommRing R]
    [Algebra K R] {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (b : σ → WittVector p A) (x : σ → R) (hb : ∀ v, (b v).coeff 0 = f (x v))
    (Q : MvPolynomial σ (WittVector p K)) : (evalWittPolynomial2 p K b Q).coeff 0 = f (evalConstantCoeff2 p K x Q) := by
  change WittVector.constantCoeff (eval₂ (constantLift p K A) b Q) = f.toRingHom (eval₂ _ x Q)
  rw [eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext r
    show (WittVector.map (algebraMap K A) r).coeff 0 = f (algebraMap K R (r.coeff 0))
    rw [WittVector.map_coeff, AlgHom.commutes]
  · funext v
    exact hb v

theorem truncate_through_coeff {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (EquivariantBasisChanges.translateWitt j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

def chartWittInput (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → ChartPolynomial R s m) (o : Option (Fin s)) :
    WittVector p (ChartPolynomial R s m) :=
  o.elim (zeroPaddedWittVector p (C y) fun k : Fin m => e k) fun i => zeroPaddedWittVector p (C (ξ i)) fun k => X (i, k)

theorem lifted_coords_coeff_zero (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → ChartPolynomial R s m) (o : Option (Fin s)) :
    (chartWittInput p y ξ m e o).coeff 0 = C (o.elim y ξ) := by
  rcases o with _ | i <;> rfl

theorem lifted_coords_none_coeff_succ (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → ChartPolynomial R s m) {n : ℕ}
    (hn : n < m) : (chartWittInput p y ξ m e none).coeff (n + 1) = e n := by
  show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) = e n
  simp [hn]

theorem lifted_coords_some_coeff_succ (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → ChartPolynomial R s m) (i : Fin s)
    {n : ℕ} (hn : n < m) : (chartWittInput p y ξ m e (some i)).coeff (n + 1) = X (i, ⟨n, hn⟩) := by
  show (if h : n < m then (X (i, ⟨n, h⟩) : ChartPolynomial R s m) else 0) = _
  simp [hn]

theorem truncate_lifted_coords_congr (y : R) (ξ : Fin s → R) {m : ℕ} {e e' : ℕ → ChartPolynomial R s m} {j : ℕ}
    (h : ∀ k < j, e k = e' k) (o : Option (Fin s)) :
    EquivariantBasisChanges.translateWitt j (chartWittInput p y ξ m e o) = EquivariantBasisChanges.translateWitt j (chartWittInput p y ξ m e' o) := by
  rcases o with _ | i
  · refine WittVector.ext fun n => ?_
    rw [truncate_through_coeff, truncate_through_coeff]
    split_ifs with hn
    · rcases n with _ | n
      · rfl
      · show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) =
          (if h : n < m then e' (⟨n, h⟩ : Fin m) else 0)
        split_ifs with hm
        · exact h n (by omega)
        · rfl
    · rfl
  · rfl

variable [Fact p.Prime] {H g : ℕ} {Φ : filtrationScore K R s H} {y : R} {ξ : Fin s → R}

def implicitCoeffStep (E : ImplicitChartRelation p K Φ g y ξ) (m : ℕ) (e : ℕ → ChartPolynomial R s m) (j : ℕ) : ChartPolynomial R s m :=
  -C (E.u ^ p ^ (j + 1)) *
    (∑ i, C (evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ^ p ^ (j + 1)) *
        (chartWittInput p y ξ m e (some i)).coeff (j + 1) +
      (evalWittPolynomial2 p K (fun o => EquivariantBasisChanges.translateWitt j (chartWittInput p y ξ m e o)) E.P).coeff (j + 1))

def implicitCoeffPolynomial (E : ImplicitChartRelation p K Φ g y ξ) (m : ℕ) : ℕ → ChartPolynomial R s m :=
  prefixRecursion (implicitCoeffStep p E m)

theorem implicit_coeff_step_congr (E : ImplicitChartRelation p K Φ g y ξ) (m : ℕ) (e e' : ℕ → ChartPolynomial R s m) (j : ℕ)
    (h : ∀ k < j, e k = e' k) : implicitCoeffStep p E m e j = implicitCoeffStep p E m e' j := by
  unfold implicitCoeffStep
  have ht : (fun o => EquivariantBasisChanges.translateWitt j (chartWittInput p y ξ m e o)) = fun o => EquivariantBasisChanges.translateWitt j (chartWittInput p y ξ m e' o) :=
    funext (truncate_lifted_coords_congr p y ξ h)
  rw [ht]
  rfl

theorem implicit_coeff_polynomial_eq_step (E : ImplicitChartRelation p K Φ g y ξ) (m j : ℕ) :
    implicitCoeffPolynomial p E m j = implicitCoeffStep p E m (implicitCoeffPolynomial p E m) j :=
  prefix_recursion_eq _ (implicit_coeff_step_congr p E m) j

theorem coeff_eval_mem_filtration (hW : SlopedWittFiltrationProperties p) (hT : FilteredTaylorEstimate) [CharP R p] (E : ImplicitChartRelation p K Φ g y ξ)
    {α : ℕ} (hα : 8 * g ≤ α) (hg : 0 < g) {m : ℕ} (Ψ : Filtration2 (ChartPolynomial R s m)) (hMono22 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - chartRowPenalty g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (e : ℕ → ChartPolynomial R s m) {j : ℕ} (hj : j < m)
    (he : ∀ k < j, e k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (evalWittPolynomial2 p K (fun o => EquivariantBasisChanges.translateWitt j (chartWittInput p y ξ m e o)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, hPsiOneMon, hPsiOneMemIff⟩, hI₁, hCompatible⟩ := hW (ChartPolynomial R s m) Ψ α (j + 1) hMono22
  obtain ⟨⟨psiPrime, hPsiPrimeMon, hPsiPrimeMemIff⟩, hI₀, -⟩ := hW (ChartPolynomial R s m) Ψ 0 (j + 1) hMono22
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hDegreeBoundMemPsiOne : ∀ (γ : ℤ) w, HasWittDegreeBound Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (hPsiOneMemIff γ w).2 (hI₁ γ w h).1
  have hDegreeBoundMemPsiPrime : ∀ (γ : ℤ) w, HasWittDegreeBound Ψ γ (j + 1) w → w ∈ psiPrime.F γ := fun γ w h => (hPsiPrimeMemIff γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, HasWittDegreeBound Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (hPsiOneMemIff _ w).2 ((hI₁ γ w h).2 h0)
  have hPsiPrimeSubset : ∀ (γ : ℤ) w, w ∈ psiPrime.F γ → HasWittDegreeBound Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (hPsiPrimeMemIff γ w).1 h k hk
  have hPsiMemTransfer : ∀ (γ : ℤ) (t : ChartPolynomial R s m), t ∈ Ψ.F γ →
      HasWittDegreeBound Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, HasWittDegreeBound Ψ 0 (j + 1) (constantLift p K (ChartPolynomial R s m) r) := by
    intro r k _
    rw [zero_mul, constantLift, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    have hr : algebraMap K R (r.coeff k) ∈ Φ.F 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
    simpa using hC 0 _ hr
  have hc₁ : ∀ r, constantLift p K (ChartPolynomial R s m) r ∈ Ψ₁.F 0 := fun r => hDegreeBoundMemPsiOne 0 _ (hcst r)
  have hc₀ : ∀ r, constantLift p K (ChartPolynomial R s m) r ∈ psiPrime.F 0 := fun r => hDegreeBoundMemPsiPrime 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Option (Fin s) → WittVector p (ChartPolynomial R s m),
      ∀ o, a o = WittVector.teichmuller p (C (o.elim y ξ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Option (Fin s) → WittVector p (ChartPolynomial R s m), ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (EquivariantBasisChanges.translateWitt j (chartWittInput p y ξ m e o)).coeff k :=
    ⟨_, fun _ => rfl⟩
  have hTranslateEqAdd : ∀ o, EquivariantBasisChanges.translateWitt j (chartWittInput p y ξ m e o) = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh, truncate_through_coeff, lifted_coords_coeff_zero]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have hConstantMemOne : ∀ o : Option (Fin s), C (o.elim y ξ) ∈ Ψ.F ((1 : ℕ) : ℤ) := by
    rintro (_ | i)
    · exact hC 1 y E.mem.1
    · exact hC 1 (ξ i) (E.mem.2.1 i)
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hDegreeBoundMemPsiOne _ _ (hPsiMemTransfer _ _ (hConstantMemOne o))
  have ha₀ : ∀ o, a o ∈ psiPrime.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hDegreeBoundMemPsiPrime _ _ (hPsiMemTransfer _ _ (hConstantMemOne o))
  have hVariableMem : ∀ (i : Fin s) (n : ℕ) (hn : n < m), (X (i, ⟨n, hn⟩) : ChartPolynomial R s m) ∈
      Ψ.F ((α * (n + 1) - 3 * g : ℤ) * (p : ℤ) ^ (n + 1)) := by
    intro i n hn
    have hx := hX (i, ⟨n, hn⟩)
    dsimp only at hx
    refine hMono22 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) hx
    have : (3 * g : ℤ) ≤ (chartRowPenalty g E.i₀ i : ℤ) := by
      unfold chartRowPenalty; split_ifs <;> push_cast <;> omega
    linarith
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((3 * g : ℕ) : ℤ)) := by
    intro o
    refine (hPsiOneMemIff _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with hkReal
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [truncate_through_coeff]
      split_ifs with hnj
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [lifted_coords_none_coeff_succ           p y ξ e hnm]
          convert he n (by omega) using 2
          push_cast; ring
        · rw [lifted_coords_some_coeff_succ           p y ξ e i hnm]
          convert hVariableMem i n hnm using 2
          push_cast; ring
      · exact zero_mem _
  set c := constantLift p K (ChartPolynomial R s m) with hcEq8
  have hEightGLeAlpha : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hOneLeG : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hg1 : ((g - 1 : ℕ) : ℤ) = g - 1 := by omega
  have hCastOneMulGSubOne : ((1 * (g - 1) : ℕ) : ℤ) = g - 1 := by omega
  have h3g : ((3 * g : ℕ) : ℤ) = 3 * g := by push_cast; ring
  have hDegLe32 : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  obtain ⟨-, hTranslationBound⟩ := hT (WittVector p K) (WittVector p (ChartPolynomial R s m)) (Option (Fin s)) c Ψ₁ 1 (3 * g)
    (g - 1) a h E.P hPsiOneMon hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) hDegLe32
  have hLowDegreeEval : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g - 1 →
      eval₂ c a Q ∈ psiPrime.F ((g - 1 : ℕ) : ℤ) := by
    intro Q hQ
    have h1 := (hT (WittVector p K) (WittVector p (ChartPolynomial R s m)) (Option (Fin s)) c psiPrime 1 0 (g - 1) a 0 Q
      hPsiPrimeMon hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
    rwa [one_mul] at h1
  have hP0 : (eval₂ c a E.P).coeff 0 = 0 := by
    have h1 := coeff_zero_evalWittVector p (IsScalarTower.toAlgHom K R (ChartPolynomial R s m)) a (fun o => o.elim y ξ)
      (fun o => by rw [ha]; simp [MvPolynomial.algebraMap_eq]) E.P
    rw [E.zero, map_zero] at h1
    exact h1
  have hPa : eval₂ c a E.P ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) :=
    shift _ _ (hPsiPrimeSubset _ _ (hLowDegreeEval E.P hDegLe32)) hP0
  obtain ⟨tt, hTermSpec⟩ : ∃ tt : Option (Fin s) → WittVector p (ChartPolynomial R s m), ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o E.P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have hPderivDegreeBound : ∀ o, (pderiv o E.P).totalDegree ≤ g - 1 := fun o =>
    (totalDegree_pderiv_le13 o E.P).trans hDegLe32
  have hTermWittDegreeBound : ∀ o, HasWittDegreeBound Ψ ((g - 1 : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [hTermSpec]; exact hPsiMemTransfer _ _ (by simpa using hPsiPrimeSubset _ _ (hLowDegreeEval _ (hPderivDegreeBound o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o E.P) - tt o ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (hPsiPrimeSubset _ _ (sub_mem (hLowDegreeEval _ (hPderivDegreeBound o)) (hDegreeBoundMemPsiPrime _ _ (hTermWittDegreeBound o)))) ?_
    show WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o E.P) - tt o) = 0
    rw [map_sub, hTermSpec]
    exact sub_eq_zero.2 rfl
  obtain ⟨gradedPiece, hp1, hp2, hp3, hPieceSum⟩ : ∃ gradedPiece : Bool × Option (Option (Fin s)) → WittVector p (ChartPolynomial R s m),
      gradedPiece (false, none) = eval₂ c a E.P ∧
      gradedPiece (true, none) = eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o ∧
      (∀ o, gradedPiece (false, some o) = tt o * h o) ∧
      (∀ o, gradedPiece (true, some o) = (eval₂ c a (pderiv o E.P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o)
        (eval₂ c a E.P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o E.P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) E.P = ∑ x, gradedPiece x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun index2 => gradedPiece (true, index2)),
      Fintype.sum_option (fun index2 => gradedPiece (false, index2)), hp1, hp2]
    simp only [hp3, hPieceSum]
    have e1 : ∑ o, eval₂ c a (pderiv o E.P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o E.P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Option (Fin s)))),
      WittCoeffFiltrationBound2 p Ψ α (-(2 * g : ℤ)) (j + 1) (gradedPiece x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (hPsiOneMemIff _ _).1 (hPsiOneMon (by linarith) hPa)
    · rw [hp3]
      exact (hPsiOneMemIff _ _).1 (hPsiOneMon (by linarith) (Ψ₁.mul (hDegreeBoundMemPsiOne _ _ (hTermWittDegreeBound o)) (hh₁ o)))
    · rw [hp2]; exact (hPsiOneMemIff _ _).1 (hPsiOneMon (by linarith) hTranslationBound)
    · rw [hPieceSum]; exact (hPsiOneMemIff _ _).1 (hPsiOneMon (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have hSumCompatibility := hCompatible (-(2 * g : ℤ)) _ Finset.univ gradedPiece hball (j + 1) (by omega) le_rfl
  have hLowDegreeCoeffMem : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ ≤ -(4 * g : ℤ) - 1 →
      w.coeff (j + 1) ∈ Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    refine hMono22 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) ((hPsiOneMemIff γ w).1 hw (j + 1) le_rfl)
    push_cast; linarith
  have hPieceCoeffMem : ∀ x, (gradedPiece x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]; exact hLowDegreeCoeffMem _ _ hPa (by linarith)
    · rw [hp3, hTermSpec, WittAuxiliary.teichmuller_mul_coeff2]
      simp [hh, truncate_through_coeff]
    · rw [hp2]; exact hLowDegreeCoeffMem _ _ hTranslationBound (by linarith)
    · rw [hPieceSum]; exact hLowDegreeCoeffMem _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by linarith)
  have hle : ((-(2 * g : ℤ)) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      (α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) (pow_nonneg hp _)
  have hCorrectedSumMem : (∑ x, gradedPiece x).coeff (j + 1) - ∑ x, (gradedPiece x).coeff (j + 1) + ∑ x, (gradedPiece x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) :=
    add_mem (hMono22 hle hSumCompatibility) (sum_mem fun x _ => hPieceCoeffMem x)
  rw [sub_add_cancel] at hCorrectedSumMem
  show (eval₂ c (fun o => EquivariantBasisChanges.translateWitt j (chartWittInput p y ξ m e o)) E.P).coeff (j + 1) ∈ _
  rw [show (fun o => EquivariantBasisChanges.translateWitt j (chartWittInput p y ξ m e o)) = a + h from funext hTranslateEqAdd, hsum]
  exact hCorrectedSumMem

theorem scaled_implicit_coeff_mem_filtration (hW : SlopedWittFiltrationProperties p) (hT : FilteredTaylorEstimate) [CharP R p] (E : ImplicitChartRelation p K Φ g y ξ)
    (hg : 0 < g) {α : ℕ} (hα : 8 * g ≤ α) {m : ℕ} (Ψ : Filtration2 (ChartPolynomial R s m)) (hMono22 : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - chartRowPenalty g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * implicitCoeffPolynomial p E m j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hc0 : ∀ r, ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) r ∈ Φ.F 0 := by
    intro r
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ Φ.one
  have hInputMemOne : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i)
    exacts [E.mem.1, E.mem.2.1 i]
  have hDegLe32 : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  have hPderivEvalMem : ∀ o, evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) :=
    fun o => eval_mem_filtration_of_totalDegree_le Φ _ hc0 _ hInputMemOne ((totalDegree_pderiv_le13 o E.P).trans hDegLe32)
  have hg' : 1 + (g - 1) = g := by omega
  have hM : E.M ∈ Φ.F g := by
    have := Φ.mul E.mem.2.2.1 (hPderivEvalMem (some E.i₀))
    rw [hg'] at this
    exact neg_mem this
  have hMMPrimeEqOne : E.M * E.M' = 1 := by
    simp only [ImplicitChartRelation.M, ImplicitChartRelation.M']
    linear_combination
      (E.u' * evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.hu + E.hu'
  have he : ∀ k < j, implicitCoeffPolynomial p E m k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1)) := by
    intro k hk
    have h3 := Ψ.mul (hC _ _ (pow_mem_mul Φ hM (p ^ (k + 1)))) (ih k hk (by omega))
    rw [← mul_assoc, ← map_mul, ← mul_pow, hMMPrimeEqOne, one_pow, map_one, one_mul] at h3
    refine hMono22 (le_of_eq ?_) h3
    push_cast; ring
  have hr := coeff_eval_mem_filtration p hW hT E hα hg Ψ hMono22 hC hX (implicitCoeffPolynomial p E m) hj he
  have hPowMulEqNegUPow : E.M' ^ p ^ (j + 1) * E.u ^ p ^ (j + 1) = (-E.u') ^ p ^ (j + 1) := by
    rw [← mul_pow]
    congr 1
    simp only [ImplicitChartRelation.M']
    linear_combination (-E.u') * E.hu
  rw [implicit_coeff_polynomial_eq_step, implicitCoeffStep, ← mul_assoc, mul_neg, ← map_mul, hPowMulEqNegUPow,
    mul_add (-C ((-E.u') ^ p ^ (j + 1))), Finset.mul_sum]
  refine add_mem (sum_mem fun i _ => ?_) ?_
  · rw [lifted_coords_some_coeff_succ p y ξ _ i hj, neg_mul, ← mul_assoc, ← map_mul, ← mul_pow]
    refine neg_mem ?_
    have hx := hX (i, ⟨j, hj⟩)
    dsimp only at hx
    by_cases hi : i = E.i₀
    · have h1 : -E.u' * evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) = -1 := by
        rw [hi, neg_mul, E.hu']
      rw [h1]
      have hRowPenaltyFourG : chartRowPenalty g E.i₀ i = 4 * g := by simp [chartRowPenalty, hi]
      rw [hRowPenaltyFourG] at hx
      refine hMono22 (le_of_eq ?_) (Ψ.mul (hC _ _ (pow_mem_mul Φ (neg_mem Φ.one) (p ^ (j + 1)))) hx)
      push_cast; ring
    · have h1 : -E.u' * evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ∈ Φ.F g := by
        have := Φ.mul (neg_mem E.mem.2.2.2) (hPderivEvalMem (some i))
        rwa [hg'] at this
      have hRowPenaltyEightG : chartRowPenalty g E.i₀ i = 8 * g := by simp [chartRowPenalty, hi]
      rw [hRowPenaltyEightG] at hx
      refine hMono22 ?_ (Ψ.mul (hC _ _ (pow_mem_mul Φ h1 (p ^ (j + 1)))) hx)
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (pow_nonneg hp (j + 1))]
  · rw [neg_mul]
    refine neg_mem (hMono22 (le_of_eq ?_)
      (Ψ.mul (hC _ _ (pow_mem_mul Φ (neg_mem E.mem.2.2.2) (p ^ (j + 1)))) hr))
    push_cast; ring

theorem coeff_succ_eq_eval_implicit_coeff [CharP K p] (hL : WittSuccessorCoeffFormula p) (E : ImplicitChartRelation p K Φ g y ξ) {m : ℕ} {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hrel : ∀ j ≤ m, (evalWittPolynomial2 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0)
    (j : ℕ) (hj : j < m) :
    Y.coeff (j + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (implicitCoeffPolynomial p E m j) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨φ, hφ⟩ : ∃ φ : ChartPolynomial R s m →+* A,
      φ = eval₂Hom f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) := ⟨_, rfl⟩
  have hEvalEqPhi : ∀ Q, eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) Q = φ Q := by
    intro Q; rw [hφ, coe_eval₂Hom]
  have hPhiConstant : ∀ r, φ (C r) = f r := fun r => by rw [← hEvalEqPhi, eval₂_C]; rfl
  have hPhiVariable : ∀ v, φ (X v) = (x v.1).coeff ((v.2 : ℕ) + 1) := fun v => by rw [← hEvalEqPhi, eval₂_X]
  have hMapConstantLift : ∀ w : WittVector p K, WittVector.map φ (constantLift p K (ChartPolynomial R s m) w) = constantLift p K A w := by
    intro w; refine WittVector.ext fun n => ?_
    rw [constantLift, constantLift, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, hPhiConstant, AlgHom.commutes]
  have hCoeffZeroEq : ∀ o : Option (Fin s), (o.elim Y x).coeff 0 = f (o.elim y ξ) := by
    rintro (_ | i)
    exacts [hY, hx i]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hTranslateEqMap : ∀ o, EquivariantBasisChanges.translateWitt j (o.elim Y x) =
      WittVector.map φ (EquivariantBasisChanges.translateWitt j (chartWittInput p y ξ m (implicitCoeffPolynomial p E m) o)) := by
    intro o; refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, truncate_through_coeff, truncate_through_coeff]
    split_ifs with hn
    · rcases n with _ | n
      · rw [lifted_coords_coeff_zero, hPhiConstant, hCoeffZeroEq]
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [lifted_coords_none_coeff_succ           p y ξ _ hnm, ← hEvalEqPhi]
          exact ih n (by omega) hnm
        · rw [lifted_coords_some_coeff_succ           p y ξ _ i hnm, hPhiVariable]
          rfl
    · rw [map_zero]
  have hLiftEval := hL (WittVector p K) A (Option (Fin s)) (constantLift p K A) (fun o => o.elim Y x) E.P j
  beta_reduce at hLiftEval
  rw [show (eval₂ (constantLift p K A) (fun o => o.elim Y x) E.P).coeff (j + 1) = 0 from hrel (j + 1) hj] at hLiftEval
  have hTranslatedEvalEqMap : eval₂ (constantLift p K A) (fun o => EquivariantBasisChanges.translateWitt j (o.elim Y x)) E.P = WittVector.map φ
      (eval₂ (constantLift p K (ChartPolynomial R s m)) (fun o => EquivariantBasisChanges.translateWitt j (chartWittInput p y ξ m (implicitCoeffPolynomial p E m) o)) E.P) := by
    rw [eval₂_comp_left]
    congr 1
    · exact (RingHom.ext hMapConstantLift).symm
    · funext o; exact hTranslateEqMap o
  have hPderivCoeffZero : ∀ o, (eval₂ (constantLift p K A) (fun o => o.elim Y x) (pderiv o E.P)).coeff 0 =
      f (evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)) := fun o =>
    coeff_zero_evalWittVector p f _ _ hCoeffZeroEq _
  rw [hTranslatedEvalEqMap, WittVector.map_coeff, Fintype.sum_option] at hLiftEval
  simp only [hPderivCoeffZero, Option.elim_none, Option.elim_some] at hLiftEval
  have hq : (f E.u * f (evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))) ^
      p ^ (j + 1) = 1 := by
    rw [← map_mul, E.hu, map_one, one_pow]
  rw [implicit_coeff_polynomial_eq_step, implicitCoeffStep, hEvalEqPhi]
  unfold evalWittPolynomial2
  simp only [map_mul, map_neg, map_add, map_sum, map_pow, hPhiConstant]
  simp only [lifted_coords_some_coeff_succ p y ξ _ _ hj, hPhiVariable]
  linear_combination (-(f E.u) ^ p ^ (j + 1)) * hLiftEval + (-Y.coeff (j + 1)) * hq

end Witt

end WittRootCoefficientRepresentation

open MvPolynomial WittRootCoefficientRepresentation in
theorem implicit_expansion_of_filtration2 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ImplicitExpansionOfFiltrationInputs p K := by
  intro p _ K _ _ hW hT hL hC s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => implicitCoeffPolynomial p E m j, fun α hα j => ?_, fun A _ _ f Y x hY hx hrel j =>
    coeff_succ_eq_eval_implicit_coeff p hL E f Y x hY hx hrel j j.2⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b
    refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    convert zero_mem (Φ.F _) using 2
  have : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  obtain ⟨Ψ, hMono22, hΨ, hPsiVariables, hPsiBound⟩ := hC s H m g α R Φ E.i₀
  exact (hΨ _ _).1 (scaled_implicit_coeff_mem_filtration p hW hT E hg hα Ψ hMono22 hPsiVariables hPsiBound j j.2)

end ArithmeticCore.UniformSelection.AuxVar
