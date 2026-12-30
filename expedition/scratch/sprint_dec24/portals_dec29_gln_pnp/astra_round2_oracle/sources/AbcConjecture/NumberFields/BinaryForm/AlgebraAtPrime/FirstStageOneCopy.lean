module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.FirstStageHypotheses
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.EvaluationDegree
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.InductionStep

public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

namespace OneCopyFirstOf

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem dLe_of_le {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω γ) :
    Q ∈ weightedDegreeLE p dep K ω γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem algebraMap_mem_dLe (ω : ι → ℝ) (c : K) : algebraMap K (O K dep) c ∈ weightedDegreeLE p dep K ω 0 := by
  have h := dLe_pow (Submodule.zero_mem (weightedDegreeLE p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem mul_dLe_mono (N : Submodule K (O K dep)) {c c' : ℝ} (h : c ≤ c') {x : O K dep}
    (hx : x ∈ N * weightedDegreeLE p dep K 1 c) : x ∈ N * weightedDegreeLE p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ hv => Submodule.mul_mem_mul hu (dLe_of_le h hv)) hx

omit [Fact p.Prime] in
theorem mem_sup_mul (N N' : Submodule K (O K dep)) {c : ℝ} {x : O K dep} (hx : x ∈ N * weightedDegreeLE p dep K 1 c) :
    x ∈ (N' ⊔ N) * weightedDegreeLE p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ hv => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) hv) hx

theorem mul_mem_mul_dLe (N : Submodule K (O K dep)) {c c' : ℝ} {x y : O K dep}
    (hx : x ∈ N * weightedDegreeLE p dep K 1 c) (hy : y ∈ weightedDegreeLE p dep K 1 c') : x * y ∈ N * weightedDegreeLE p dep K 1 (c + c') := by
  have h : N * weightedDegreeLE p dep K 1 c * weightedDegreeLE p dep K 1 c' ≤ N * weightedDegreeLE p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v hv =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => dLe_mul hf hg) hv)
  exact h (Submodule.mul_mem_mul hx hy)

theorem geomCofactor_mem {x y : O K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weightedDegreeLE p dep K 1 c)
    (hy : y ∈ weightedDegreeLE p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ weightedDegreeLE p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine dLe_of_le ?_ (dLe_mul (dLe_pow hx i) (dLe_pow hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end General

section Exchange
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem mem_lead_of_exchange {N : Submodule K (O K dep)} {a z b φ ψ Pt E : O K dep} {s : K} (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ weightedDegreeLE p dep K 1 1) (hz : z ∈ weightedDegreeLE p dep K 1 1) (hb : b ∈ weightedDegreeLE p dep K 1 1)
    (hφ : φ ∈ weightedDegreeLE p dep K 1 1) (hψ : ψ ∈ weightedDegreeLE p dep K 1 Ψ) (hPt : Pt ∈ weightedDegreeLE p dep K 1 c)
    (hzb : z * b - algebraMap K (O K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * Pt ∈ N * weightedDegreeLE p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * weightedDegreeLE p dep K 1 c) :
    Pt ∈ (Submodule.span K {φ ^ G} ⊔ N) * weightedDegreeLE p dep K 1 (c + 2 * g + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (O K dep) s with hxs
  set B : ℝ := c + 2 * g + K' * G + G * (K' + Ψ + 1) with hB
  have hK'G : (0 : ℝ) ≤ K' * G := by positivity
  have hGΨ : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hG1 := geom_sum₂_mul x (z * b) g
  have hG2 := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range g, x ^ i * (z * b) ^ (g - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ g * Pt = (z * b - x) * -(S₁ * Pt) + -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * Pt) * z ^ g) +
      e * (z ^ g * a ^ (K' * G)) + (φ - a ^ K' * ψ) * -(S₂ * (z ^ g * d)) + φ ^ G * (z ^ g * d) := by
    rw [pow_mul]
    linear_combination (-Pt) * hG1 - (z ^ g * d) * hG2
  have hPt' : Pt = (s ^ g)⁻¹ • (x ^ g * Pt) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero g hs), map_one,
      one_mul]
  have hx0 : x ∈ weightedDegreeLE p dep K 1 2 := dLe_of_le (by norm_num) (algebraMap_mem_dLe 1 s)
  have hzb2 : z * b ∈ weightedDegreeLE p dep K 1 2 := by
    have := dLe_mul hz hb
    norm_num at this
    exact this
  have hzg : z ^ g ∈ weightedDegreeLE p dep K 1 g := by simpa using dLe_pow hz g
  have haK : a ^ (K' * G) ∈ weightedDegreeLE p dep K 1 (K' * G) := by simpa using dLe_pow ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have haψ : a ^ K' * ψ ∈ weightedDegreeLE p dep K 1 (K' + Ψ + 1) :=
    by
    have h1 : a ^ K' ∈ weightedDegreeLE p dep K 1 K' := by simpa using dLe_pow ha K'
    exact dLe_of_le (by linarith) (dLe_mul h1 hψ)
  have hφ' : φ ∈ weightedDegreeLE p dep K 1 (K' + Ψ + 1) := dLe_of_le (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  rw [hPt', hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine mem_sup_mul _ _ (Submodule.mul_mem_mul hzb (dLe_of_le ?_ (neg_mem (dLe_mul
      (geomCofactor_mem (by norm_num) hx0 hzb2 g) hPt))))
    linarith
  · exact mem_sup_mul _ _ (neg_mem (mul_dLe_mono _ (by linarith) (mul_mem_mul_dLe _ hx hzg)))
  · exact mem_sup_mul _ _ (mul_dLe_mono _ (by linarith) (mul_mem_mul_dLe _ he (dLe_mul hzg haK)))
  · refine mem_sup_mul _ _ (Submodule.mul_mem_mul hφψ (dLe_of_le ?_ (neg_mem (dLe_mul
      (geomCofactor_mem hC haψ hφ' G) (dLe_mul hzg hd)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (dLe_of_le (by linarith) (dLe_mul hzg hd))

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
  simpa using evalDegree p K (depOne r m) m 1 2 (pointAB p K r m) 1 γ Q zero_le_one (fun _ => zero_le_one)
    (fun i j hj => pointAB_coeff_mem i hj) hQ

theorem barVar_mem (y : Letter r) : barVar p K r m y ∈ weightedDegreeLE p (depOne r m) K 1 1 := by
  have h := StepOfLevelZero.bar_mem_dLe (p := p) (dep := depOne r m) (fun _ => Nat.succ_pos m)
    (X y : MvPolynomial (Letter r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

theorem bar_partGain_mem :
    bar p (depOne r m) K (partGain K r) ∈ weightedDegreeLE p (depOne r m) K 1 (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine StepOfLevelZero.bar_mem_dLe (fun _ => Nat.succ_pos m) _ ?_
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
      barVar p K r m Letter.zeta * barVar p K r m Letter.beta - algebraMap K _ (twist p K m s₀) := by
  simp [oneRelations, relation, barVar]

theorem bar_relation_lead (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    bar p (depOne r m) K (map (twist p K m) (oneRelations p K r K' g₀ θ s₀ n₀ M 3)) =
      barVar p K r m Letter.lead - barVar p K r m Letter.numer ^ K' * bar p (depOne r m) K (partGain K r) := by
  simp [oneRelations, relation, barVar, partGain]

end Relations

theorem cofactor_le_oneCap {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * betaExp r s l m + leadPow q m * leadExp s l m +
        leadExp s l m * (leadPow q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ oneCap q r s l m κ := by
  unfold oneCap
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : betaExp r s l m ≤ TT m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : leadExp s l m ≤ TT m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (TT m * l) ≤ clearExp s l m := by
    unfold clearExp degBound
    nlinarith [Nat.zero_le (TT m * s)]
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hr4' : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * betaExp r s l m ≤ r ^ 4 * clearExp s l m := by
    calc 2 * betaExp r s l m ≤ r * (2 * (TT m * l)) := by nlinarith
      _ ≤ r ^ 4 * clearExp s l m := Nat.mul_le_mul hr4 hC
  have h2 : leadExp s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * clearExp s l m := by
    calc leadExp s l m * ((r ^ 2 + 1) * r ^ 2) ≤ TT m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (TT m * l)) := by ring
      _ ≤ r ^ 4 * clearExp s l m := Nat.mul_le_mul_left _ hC
  have h3 : leadExp s l m ≤ r ^ 4 * clearExp s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ hr4')
  set Y := leadPow q m + clearExp s l m + aExp q s l m + stageExp 1 q s l m κ (1 + 1) with hY
  have hY' : stageExp 1 q s l m κ (1 + 1) = 64 * (aExp q s l m + κ + 1) := by
    simp [stageExp, stepBase]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hY1 : r ^ 4 * clearExp s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * clearExp s l m ≤ q * r ^ 4 * clearExp s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have hY2 : aExp q s l m + κ ≤ q * r ^ 4 * Y := (show aExp q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : leadPow q m * leadExp s l m = aExp q s l m := rfl
  have e : leadExp s l m * (leadPow q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      aExp q s l m + leadExp s l m * ((r ^ 2 + 1) * r ^ 2) + leadExp s l m := by
    rw [← hA]; ring
  rw [hA, e, show sizeBound 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold sizeBound; ring]
  omega

end OneCopyFirstOf

open OneCopyFirstOf in
theorem oneCopyFirstOf : OneCopyFirstOf := by
  intro hApproximatingTowers hWitt hRoot hLowDiv hLowSum hBarDiv hPartsDef24 hPF hIso hBeta hPsi hRel q s l m κ r k hq hr hl hk
    p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ _ hδ hO
  classical
  set I := relIdealOne p K r m k (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M)
  set cap := oneCap q r s l m κ
  set w := levelWeight p (constDepth 2 (m + 1))
  have hcap := cofactor_le_oneCap (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hcapR : (cap : ℝ) + 2 * (betaExp r s l m : ℕ) + (leadPow q m : ℕ) * (leadExp s l m : ℕ) +
      (leadExp s l m : ℕ) * ((leadPow q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) + κ ≤ 2 * cap := by
    have h := (Nat.cast_le (α := ℝ)).2 hcap
    push_cast at h ⊢
    linarith
  have hk1 : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold sizeBound leadPow
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : barVar p K r m Letter.zeta * barVar p K r m Letter.beta - algebraMap K _ (twist p K m s₀) ∈ I := by
    rw [← bar_relation_zeta (leadPow q m) g₀ θ s₀ n₀ M]
    exact hRel p K r m k _ 2 hk1
  have hφψ : barVar p K r m Letter.lead -
      barVar p K r m Letter.numer ^ leadPow q m * bar p (depOne r m) K (partGain K r) ∈ I := by
    rw [← bar_relation_lead (leadPow q m) g₀ θ s₀ n₀ M]
    exact hRel p K r m k _ 3 hk1
  have hs : twist p K m s₀ ≠ 0 := (hs₀.map (twist p K m)).ne_zero
  have hpart : ∀ P' : O K (constDepth 2 (m + 1)), P' ∈ formClass p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ Pt : O K (depOne r m),
        barVar p K r m Letter.numer ^ aExp q s l m * ev K _ (pointAB p K r m) P' -
            barVar p K r m Letter.beta ^ betaExp r s l m * Pt ∈ I * weightedDegreeLE p (depOne r m) K 1 (cap : ℝ) ∧
          Pt ∈ weightedDegreeLE p (depOne r m) K 1 (2 * cap : ℝ) ∧
          (∀ τ : Letter r → ℝ, (∀ x, 0 ≤ τ x) →
            Pt ∈ weightedDegreeLE p (depOne r m) K τ
              ((aExp q s l m + degBound s l m) * pointWeight q r τ - betaExp r s l m * τ Letter.beta)) ∧
          Pt ∈ (Submodule.span K {barVar p K r m Letter.lead ^ leadExp s l m} ⊔ I) *
            weightedDegreeLE p (depOne r m) K 1 (2 * cap : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨Pt, hx, hPt, hτ⟩ := hBeta hApproximatingTowers hWitt hRoot hLowDiv hLowSum hBarDiv hPF q s l m κ r k hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := hPsi hApproximatingTowers hWitt hRoot hLowDiv hPartsDef24 hPF q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀
      hM P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ cap := Nat.cast_nonneg _
    refine ⟨Pt, hx, dLe_of_le (by linarith) hPt, hτ, ?_⟩
    exact mul_dLe_mono _ (by linarith) (mem_lead_of_exchange (K' := leadPow q m) (G := leadExp s l m)
      (g := betaExp r s l m) hs (Nat.cast_nonneg _) (barVar_mem _) (barVar_mem _) (barVar_mem _) (barVar_mem _)
      bar_partGain_mem hPt hzb hφψ hx hE)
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

end AbcNumberFields.BinaryForm.AlgebraAtPrime
