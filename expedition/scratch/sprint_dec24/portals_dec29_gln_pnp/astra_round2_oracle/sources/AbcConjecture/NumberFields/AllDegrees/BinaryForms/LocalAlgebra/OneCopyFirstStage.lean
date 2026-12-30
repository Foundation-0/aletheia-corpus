import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.FirstStageStatement
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.RootExpansion
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.PointSplit
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.HighPart
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.LowPartDivisibility
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.DerivativeDivisibility
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.BarDivisionDegree
import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.ProductDivisibility
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.InverseTower
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.WittDegree
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorLowPartDegree
import AbcConjecture.NumberFields.BinaryForm.PartialFractions
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.EvaluationDegree
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.InductionStep
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.FirstStageOneCopy

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm (formClass formClassO aExp betaExp leadExp leadPow degBound sizeBound)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (levelWeight oneCap twist)
open AbcNumberFields.BinaryForm.AlgebraAtPrime.OneCopyFirstOf (dLe_of_le algebraMap_mem_dLe mul_dLe_mono mem_sup_mul mul_mem_mul_dLe
  geomCofactor_mem cofactor_le_oneCap)

namespace OneCopyFirst

section Exchange
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem add_pow_split {u v : O K dep} {c : ℝ} (hu : u ∈ weightedDegreeLE p dep K 1 c) (hv : v ∈ weightedDegreeLE p dep K 1 c) (g G : ℕ) :
    ∃ A B : O K dep, (u + v) ^ (g + G) = u ^ g * A + v ^ G * B ∧ A ∈ weightedDegreeLE p dep K 1 (G * c) ∧
      B ∈ weightedDegreeLE p dep K 1 (g * c) := by
  set n := g + G with hn
  refine ⟨∑ i ∈ (Finset.range (n + 1)).filter (fun i => g ≤ i), (n.choose i) • (u ^ (i - g) * v ^ (n - i)),
    ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬g ≤ i), (n.choose i) • (u ^ i * v ^ (n - i - G)), ?_, ?_, ?_⟩
  · rw [add_pow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => g ≤ i)]
    simp only [Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.1 hi).2
      have e : u ^ i = u ^ g * u ^ (i - g) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      have hi1' := Finset.mem_range.1 hi1
      have e : v ^ (n - i) = v ^ G * v ^ (n - i - G) := by rw [← pow_add]; congr 1; omega
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (dLe_of_le (le_of_eq ?_)
      (dLe_mul (dLe_pow hu (i - g)) (dLe_pow hv (n - i))))
    have hi' := (Finset.mem_filter.1 hi).2
    have hi1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    rw [← add_mul, ← Nat.cast_add, show i - g + (n - i) = G by omega]
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (dLe_of_le (le_of_eq ?_)
      (dLe_mul (dLe_pow hu i) (dLe_pow hv (n - i - G))))
    have hi' := (Finset.mem_filter.1 hi).2
    rw [← add_mul, ← Nat.cast_add, show i + (n - i - G) = g by omega]

theorem mem_lead_of_exchange {N : Submodule K (O K dep)} {a z b ρ φ ψ Pt E : O K dep} {s : K} (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ weightedDegreeLE p dep K 1 1) (hz : z ∈ weightedDegreeLE p dep K 1 1) (hb : b ∈ weightedDegreeLE p dep K 1 1)
    (hρ : ρ ∈ weightedDegreeLE p dep K 1 1) (hφ : φ ∈ weightedDegreeLE p dep K 1 1) (hψ : ψ ∈ weightedDegreeLE p dep K 1 Ψ) (hPt : Pt ∈ weightedDegreeLE p dep K 1 c)
    (hzb : z * b + ρ * φ - algebraMap K (O K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * Pt ∈ N * weightedDegreeLE p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * weightedDegreeLE p dep K 1 c) :
    Pt ∈ (Submodule.span K {φ ^ G} ⊔ N) *
      weightedDegreeLE p dep K 1 (c + 2 * g + 2 * G + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (O K dep) s with hxs
  have hK'G : (0 : ℝ) ≤ K' * G := by positivity
  have hGΨ : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hu : z * b ∈ weightedDegreeLE p dep K 1 2 := by
    have := dLe_mul hz hb
    norm_num at this
    exact this
  have hv : ρ * φ ∈ weightedDegreeLE p dep K 1 2 := by
    have := dLe_mul hρ hφ
    norm_num at this
    exact this
  obtain ⟨A, B, hAB, hA, hB⟩ := add_pow_split hu hv g G
  have hG1 := geom_sum₂_mul x (z * b + ρ * φ) (g + G)
  have hG2 := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range (g + G), x ^ i * (z * b + ρ * φ) ^ (g + G - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ (g + G) * Pt = (z * b + ρ * φ - x) * -(S₁ * Pt) +
      -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * Pt) * (z ^ g * A)) + e * (a ^ (K' * G) * (z ^ g * A)) +
      (φ - a ^ K' * ψ) * -(S₂ * (d * (z ^ g * A))) + φ ^ G * (d * (z ^ g * A) + ρ ^ G * (B * Pt)) := by
    rw [pow_mul]
    linear_combination (-Pt) * hG1 - (d * (z ^ g * A)) * hG2 + Pt * hAB
  have hPt' : Pt = (s ^ (g + G))⁻¹ • (x ^ (g + G) * Pt) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hs), map_one,
      one_mul]
  have hx0 : x ∈ weightedDegreeLE p dep K 1 2 := dLe_of_le (by norm_num) (algebraMap_mem_dLe 1 s)
  have hw : z * b + ρ * φ ∈ weightedDegreeLE p dep K 1 2 := add_mem hu hv
  have hzA : z ^ g * A ∈ weightedDegreeLE p dep K 1 (g + G * 2) := by simpa using dLe_mul (dLe_pow hz g) hA
  have haK : a ^ (K' * G) ∈ weightedDegreeLE p dep K 1 (K' * G) := by simpa using dLe_pow ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have haψ : a ^ K' * ψ ∈ weightedDegreeLE p dep K 1 (K' + Ψ + 1) := by
    have h1 : a ^ K' ∈ weightedDegreeLE p dep K 1 K' := by simpa using dLe_pow ha K'
    exact dLe_of_le (by linarith) (dLe_mul h1 hψ)
  have hφ' : φ ∈ weightedDegreeLE p dep K 1 (K' + Ψ + 1) := dLe_of_le (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  have hρB : ρ ^ G * (B * Pt) ∈ weightedDegreeLE p dep K 1 (G * 1 + (g * 2 + c)) := dLe_mul (dLe_pow hρ G) (dLe_mul hB hPt)
  rw [hPt', hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine mem_sup_mul _ _ (Submodule.mul_mem_mul hzb (dLe_of_le ?_ (neg_mem (dLe_mul
      (geomCofactor_mem (by norm_num) hx0 hw (g + G)) hPt))))
    push_cast
    linarith
  · exact mem_sup_mul _ _ (neg_mem (mul_dLe_mono _ (by linarith) (mul_mem_mul_dLe _ hx hzA)))
  · exact mem_sup_mul _ _ (mul_dLe_mono _ (by linarith) (mul_mem_mul_dLe _ he (dLe_mul haK hzA)))
  · refine mem_sup_mul _ _ (Submodule.mul_mem_mul hφψ (dLe_of_le ?_ (neg_mem (dLe_mul
      (geomCofactor_mem hC haψ hφ' G) (dLe_mul hd hzA)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (add_mem (dLe_of_le (by linarith) (dLe_mul hd hzA)) (dLe_of_le (by linarith) hρB))

end Exchange

section Letters
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

omit [Fact p.Prime] in
theorem ev_pointAB_bar (h : MvPolynomial (Fin 2) K) :
    ev K _ (pointAB p K r m) (bar p (constDepth 2 (m + 1)) K h) =
      bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] h) := by
  have e : (ev K _ (pointAB p K r m)).comp (bar p (constDepth 2 (m + 1)) K) =
      (bar p (depOne r m) K).comp (aeval ![(X Letter.numer : MvPolynomial (Letter r) K), X Letter.denom]) := by
    have hu : ∀ l : Fin 2, (uni p (constDepth 2 (m + 1)) K l).coeff 0 = X ⟨(l, 0), Nat.succ_pos m⟩ := fun l => by
      simp only [uni, WittVector.coeff_mk, Nat.succ_pos, dite_true]
    refine algHom_ext fun i => ?_
    fin_cases i <;>
    · simp only [AlgHom.comp_apply, bar, aeval_X, map_pow, hu]
      rw [ev]
      erw [aeval_X, aeval_X]
      rfl
  exact DFunLike.congr_fun e h

theorem pointAB_coeff_mem (i : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (pointAB p K r m i).coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (1 * (p : ℝ) ^ j / (p : ℝ) ^ m) := by
  have hv : j < m + 1 := Nat.lt_succ_of_le hj
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (pointAB p K r m i).coeff j =
      X (⟨(![Letter.numer, Letter.denom] i, j), hv⟩ : Var (depOne r m)) := by
    fin_cases i <;> simp [pointAB, uni, hj] <;> rfl
  rw [e]
  refine mem_dLe.2 fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  show deg p 1 (Finsupp.single _ 1) ≤ _
  simp only [deg, Finsupp.weight_apply, Pi.one_apply, one_mul]
  erw [Finsupp.sum_single_index (by simp)]
  simp only [dv, one_smul, depOne, pow_succ]
  field_simp
  rfl

theorem ev_pointAB_mem {γ : ℝ} {Q : O K (constDepth 2 (m + 1))} (hQ : Q ∈ weightedDegreeLE p _ K 1 γ) :
    ev K _ (pointAB p K r m) Q ∈ weightedDegreeLE p (depOne r m) K 1 γ := by
  simpa using AbcNumberFields.BinaryForm.AlgebraAtPrime.evalDegree p K (depOne r m) m 1 2 (pointAB p K r m) 1 γ Q zero_le_one
    (fun _ => zero_le_one) (fun i j hj => pointAB_coeff_mem i hj) hQ

theorem barVar_mem (y : Letter r) : barVar p K r m y ∈ weightedDegreeLE p (depOne r m) K 1 1 := by
  have h := AbcNumberFields.BinaryForm.AlgebraAtPrime.StepOfLevelZero.bar_mem_dLe (p := p) (dep := depOne r m)
    (fun _ => Nat.succ_pos m) (X y : MvPolynomial (Letter r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

theorem bar_partGain_mem :
    bar p (depOne r m) K (partGain K r) ∈ weightedDegreeLE p (depOne r m) K 1 (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine AbcNumberFields.BinaryForm.AlgebraAtPrime.StepOfLevelZero.bar_mem_dLe (fun _ => Nat.succ_pos m) _ ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ j : Fin (r ^ 2 + 1), (X (Letter.part j) ^ (AbcFoundations.WittJets.PrimeClasses.ex r j - 1) :
      MvPolynomial (Letter r) K).totalDegree ≤ r ^ 2 := by
    intro j
    rw [totalDegree_X_pow]
    have hj := j.2
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    unfold AbcFoundations.WittJets.PrimeClasses.ex
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  simp

end Letters

section Relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {r m q : ℕ}

theorem bar_relation_zeta (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    bar p (depOne r m) K (map (twist p K m) (oneRelations p K r K' g₀ θ s₀ n₀ M 2)) =
      barVar p K r m Letter.zeta * barVar p K r m Letter.beta +
          barVar p K r m Letter.remainder * barVar p K r m Letter.lead -
        algebraMap K _ (twist p K m s₀) := by
  simp [oneRelations, formRelation, barVar]

theorem bar_relation_lead (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    bar p (depOne r m) K (map (twist p K m) (oneRelations p K r K' g₀ θ s₀ n₀ M 3)) =
      barVar p K r m Letter.lead - barVar p K r m Letter.numer ^ K' * bar p (depOne r m) K (partGain K r) := by
  simp [oneRelations, formRelation, barVar, partGain]

end Relations

end OneCopyFirst

open OneCopyFirst in
theorem oneCopyFirst : OneCopyFirst := by
  intro hIso hBeta hPsi hRel q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ _ hδ hO
  classical
  set I := relIdealOne p K r m k (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M)
  set cap := oneCap q r s l m κ
  set w := levelWeight p (constDepth 2 (m + 1))
  have hcap := cofactor_le_oneCap (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hcapR : (cap : ℝ) + 2 * (betaExp r s l m : ℕ) + 2 * (leadExp s l m : ℕ) +
      (leadPow q m : ℕ) * (leadExp s l m : ℕ) +
      (leadExp s l m : ℕ) * ((leadPow q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) ≤ 4 * cap := by
    have h1 := (Nat.cast_le (α := ℝ)).2 hcap
    have h2 : (leadExp s l m : ℝ) ≤ (leadExp s l m : ℕ) * ((leadPow q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [Nat.cast_nonneg (α := ℝ) (leadPow q m), Nat.cast_nonneg (α := ℝ) ((r ^ 2 + 1) * r ^ 2)])
    push_cast at h1 h2 ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) κ, Nat.cast_nonneg (α := ℝ) (betaExp r s l m),
      Nat.cast_nonneg (α := ℝ) (leadPow q m * leadExp s l m)]
  have hk1 : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold sizeBound leadPow
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : barVar p K r m Letter.zeta * barVar p K r m Letter.beta +
      barVar p K r m Letter.remainder * barVar p K r m Letter.lead - algebraMap K _ (twist p K m s₀) ∈ I := by
    rw [← bar_relation_zeta (leadPow q m) g₀ θ s₀ n₀ M]
    exact hRel p K r m k _ 2 hk1
  have hφψ : barVar p K r m Letter.lead -
      barVar p K r m Letter.numer ^ leadPow q m * bar p (depOne r m) K (partGain K r) ∈ I := by
    rw [← bar_relation_lead (leadPow q m) g₀ θ s₀ n₀ M]
    exact hRel p K r m k _ 3 hk1
  have hs : twist p K m s₀ ≠ 0 := (hs₀.map (twist p K m)).ne_zero
  have hRoot := rootExpansion pointSplit highPart
  have hLow := lowDiv frameSubstDiv
  have hpart : ∀ P' : O K (constDepth 2 (m + 1)), P' ∈ formClass p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ Pt : O K (depOne r m),
        barVar p K r m Letter.numer ^ aExp q s l m * ev K _ (pointAB p K r m) P' -
            barVar p K r m Letter.beta ^ betaExp r s l m * Pt ∈ I * weightedDegreeLE p (depOne r m) K 1 (cap : ℝ) ∧
          Pt ∈ weightedDegreeLE p (depOne r m) K 1 (2 * cap : ℝ) ∧
          (∀ τ : Letter r → ℝ, (∀ x, 0 ≤ τ x) →
            Pt ∈ weightedDegreeLE p (depOne r m) K τ
              ((aExp q s l m + degBound s l m) * pointWeight q r τ - betaExp r s l m * τ Letter.beta)) ∧
          Pt ∈ (Submodule.span K {barVar p K r m Letter.lead ^ leadExp s l m} ⊔ I) *
            weightedDegreeLE p (depOne r m) K 1 (4 * cap : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨Pt, hx, hPt, hτ⟩ := hBeta AbcNumberFields.BinaryForm.AlgebraAtPrime.inverseTower AbcNumberFields.BinaryForm.AlgebraAtPrime.wittDegree hRoot hLow
      AbcNumberFields.BinaryForm.AlgebraAtPrime.lowSumDegree barDivDegree AbcNumberFields.BinaryForm.partialFractions q s l m κ r k hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := hPsi AbcNumberFields.BinaryForm.AlgebraAtPrime.inverseTower AbcNumberFields.BinaryForm.AlgebraAtPrime.wittDegree hRoot hLow productDiv
      AbcNumberFields.BinaryForm.partialFractions q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ cap := Nat.cast_nonneg _
    refine ⟨Pt, hx, dLe_of_le (by linarith) hPt, hτ, ?_⟩
    exact mul_dLe_mono _ (by linarith) (mem_lead_of_exchange (K' := leadPow q m) (G := leadExp s l m)
      (g := betaExp r s l m) hs (Nat.cast_nonneg _) (barVar_mem _) (barVar_mem _) (barVar_mem _) (barVar_mem _)
      (barVar_mem _) bar_partGain_mem hPt hzb hφψ hx hE)
  obtain ⟨n, f, gS, hsum⟩ := Submodule.mem_span_set'.1 hO
  choose P hP A hA hPA using fun i => (gS i).2
  set S : Finset ℕ := Finset.univ.biUnion fun i => (P i).support.image (Finsupp.weight w)
  have hPS : ∀ i, ∑ N ∈ S, weightedHomogeneousComponent w N (P i) = P i := by
    intro i
    conv_rhs => rw [← finsum_weightedHomogeneousComponent w (P i)]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra hNS
    refine hN (weightedHomogeneousComponent_eq_zero_of_notMem w (P i) N fun h' => hNS ?_)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h'⟩
  choose Pt hPt using fun x : Fin n × S => hpart _ (hIso _ _ _ _ _ _ _ _ _ _ (x.2 : ℕ) (hP x.1)) _
    (weightedHomogeneousComponent_isWeightedHomogeneous (x.2 : ℕ) (P x.1))
  set A' : Fin n × S → O K (depOne r m) := fun x => f x.1 • ev K _ (pointAB p K r m) (A x.1) with hA'def
  have hA' : ∀ x, A' x ∈ weightedDegreeLE p (depOne r m) K 1 κ := fun x =>
    Submodule.smul_mem _ _ (ev_pointAB_mem (dLe_of_le (Nat.cast_le.2 hδ) (hA x.1)))
  have hbar : barVar p K r m Letter.numer ^ aExp q s l m *
      bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] h) =
      ∑ x : Fin n × S, barVar p K r m Letter.numer ^ aExp q s l m *
        ev K _ (pointAB p K r m) (weightedHomogeneousComponent w (x.2 : ℕ) (P x.1)) * A' x := by
    rw [← ev_pointAB_bar, ← hsum, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hPA i, map_mul]
    conv_lhs => rw [← hPS i]
    rw [map_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [hA'def, Algebra.smul_def]
    ring
  have hdiff : barVar p K r m Letter.numer ^ aExp q s l m *
      bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] h) -
      ∑ x : Fin n × S, barVar p K r m Letter.beta ^ betaExp r s l m * Pt x * A' x ∈
        I * weightedDegreeLE p (depOne r m) K 1 (2 * cap : ℝ) := by
    rw [hbar, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← sub_mul]
    have hκ := (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_left κ _) hcap)
    exact mul_dLe_mono _ (by linarith) (mul_mem_mul_dLe _ (hPt x).1 (hA' x))
  set e := (Fintype.equivFin (Fin n × S)).symm
  refine ⟨Fintype.card (Fin n × S), fun j => Pt (e j), fun j => A' (e j), ?_, fun j =>
    ⟨hA' (e j), (hPt (e j)).2.1, (hPt (e j)).2.2.1, (hPt (e j)).2.2.2⟩⟩
  convert hdiff using 2
  exact Equiv.sum_comp e (fun x => barVar p K r m Letter.beta ^ betaExp r s l m * Pt x * A' x)

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
