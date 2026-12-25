import Mathlib.Analysis.Convex.StrictCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import Conjectures.JeffriesDiceTournaments.TiesIntegral

/-!
# Jeffries dice ties: characteristic function and the tail estimate

Namespace `JeffriesDiceTournaments.Ties`.
* `Ec`, `Ec_succ`, `Ec_exp`: complex expectation; `Ec S p n (e^{i θ m}) = phi S p θ ^ n`.
* `E_sin_eq_im`: `E S p n (sin (m θ)) = Im (phi S p θ ^ n)`, so with `E_Z_eq` the imbalance is
  `(1/π) ∫_0^π cot (θ/2) Im φ(θ)^n dθ`.
* `norm_phi_le_one`, `norm_phi_lt_one`: `‖φ‖ ≤ 1`, with strict inequality when two support phases
  differ.
* `exists_phi_bound`: a uniform `ρ < 1` on `[δ, π]` when every `θ` there separates two phases.
* `Aperiodic` (gcd of support differences is 1) and `sep_of_aperiodic`: every `θ ∈ (0, 2π)`
  separates two phases. Hence the tail of the integral is `O(ρ^n)` in the aperiodic case.
The periodic (lattice span `> 1`) case and the local analysis near `θ = 0` are handled in `TiesPeriodic.lean`, `TiesGen.lean` and the later modules.
-/

namespace JeffriesDiceTournaments.Ties

section
variable {S : Finset ℤ} {p : ℤ → ℝ}

/-- Complex-valued expectation `𝔼 g(S_n)`. -/
noncomputable def Ec (S : Finset ℤ) (p : ℤ → ℝ) (n : ℕ) (g : ℤ → ℂ) : ℂ :=
  ∑ f : Fin n → ↥S, ((∏ i, p (f i) : ℝ) : ℂ) * g (∑ i, (f i : ℤ))

theorem Ec_succ (n : ℕ) (g : ℤ → ℂ) :
    Ec S p (n + 1) g = ∑ z ∈ S, (p z : ℂ) * Ec S p n (fun m => g (z + m)) := by
  unfold Ec
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ↥S)).sum_comp, Fintype.sum_prod_type]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc]

/-- Characteristic function `φ(θ) = 𝔼 e^{i θ X}`. -/
noncomputable def phi (S : Finset ℤ) (p : ℤ → ℝ) (θ : ℝ) : ℂ :=
  ∑ z ∈ S, (p z : ℂ) * Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I)

theorem Ec_exp (θ : ℝ) (n : ℕ) :
    Ec S p n (fun m => Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I)) = phi S p θ ^ n := by
  induction n with
  | zero => simp [Ec]
  | succ n ih =>
    rw [Ec_succ]
    have h : ∀ z ∈ S, (p z : ℂ) * Ec S p n (fun m => Complex.exp ((((z + m : ℤ) : ℝ) * θ : ℝ) *
        Complex.I)) = ((p z : ℂ) * Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I)) * phi S p θ ^ n := by
      intro z _
      have : (fun m : ℤ => Complex.exp ((((z + m : ℤ) : ℝ) * θ : ℝ) * Complex.I)) =
          fun m : ℤ => Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I) *
            Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) := by
        funext m; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]
      have hmul : ∀ (c : ℂ) (g : ℤ → ℂ), Ec S p n (fun m => c * g m) = c * Ec S p n g := by
        intro c g; unfold Ec; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [hmul, ih]; ring
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul, pow_succ, mul_comm]
    rfl

theorem Ec_im (n : ℕ) (g : ℤ → ℂ) : (Ec S p n g).im = E S p n (fun m => (g m).im) := by
  unfold Ec E
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Complex.im_ofReal_mul]

theorem E_sin_eq_im (n : ℕ) (θ : ℝ) :
    E S p n (fun m => Real.sin (m * θ)) = (phi S p θ ^ n).im := by
  rw [← Ec_exp, Ec_im]
  refine congrArg (E S p n) (funext fun m => ?_)
  exact (Complex.exp_ofReal_mul_I_im _).symm

theorem norm_phi_le_one (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) (θ : ℝ) :
    ‖phi S p θ‖ ≤ 1 := by
  unfold phi
  refine (norm_sum_le _ _).trans ?_
  have : ∀ z ∈ S, ‖(p z : ℂ) * Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I)‖ = p z := by
    intro z _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hn z)]
  rw [Finset.sum_congr rfl this, hsum]

theorem norm_phi_lt_one (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) (θ : ℝ)
    {z z' : ℤ} (hz : z ∈ S) (hz' : z' ∈ S) (hpz : p z ≠ 0) (hpz' : p z' ≠ 0)
    (hne : Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I) ≠
      Complex.exp (((z' : ℝ) * θ : ℝ) * Complex.I)) :
    ‖phi S p θ‖ < 1 := by
  unfold phi
  have := norm_sum_lt_of_strictConvexSpace (t := S) (w := p)
    (z := fun z => Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I)) (r := 1)
    (fun i _ => hn i) hsum hz hz' hne hpz hpz'
    (fun i _ => (Complex.norm_exp_ofReal_mul_I _).le)
  simpa [Complex.real_smul] using this


theorem continuous_phi : Continuous (phi S p) := by
  unfold phi; fun_prop

/-- Uniform bound on a compact `θ`-interval away from the points where all phases agree. -/
theorem exists_phi_bound (hn : ∀ z, 0 ≤ p z) (hsum : ∑ z ∈ S, p z = 1) {δ : ℝ}
    (hδ : δ ≤ Real.pi)
    (hsep : ∀ θ ∈ Set.Icc δ Real.pi, ∃ z ∈ S, ∃ z' ∈ S, p z ≠ 0 ∧ p z' ≠ 0 ∧
      Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I) ≠ Complex.exp (((z' : ℝ) * θ : ℝ) * Complex.I)) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ θ ∈ Set.Icc δ Real.pi, ‖phi S p θ‖ ≤ ρ := by
  obtain ⟨θ0, hθ0, hmax⟩ := (isCompact_Icc (a := δ) (b := Real.pi)).exists_isMaxOn
    (Set.nonempty_Icc.mpr hδ) (continuous_phi (S := S) (p := p)).norm.continuousOn
  obtain ⟨z, hz, z', hz', h1, h2, h3⟩ := hsep θ0 hθ0
  exact ⟨‖phi S p θ0‖, norm_phi_lt_one hn hsum θ0 hz hz' h1 h2 h3, fun θ hθ => hmax hθ⟩

/-- Aperiodicity: the differences of support points have greatest common divisor `1`. -/
def Aperiodic (S : Finset ℤ) (p : ℤ → ℝ) : Prop :=
  ∀ d : ℤ, (∀ z ∈ S, p z ≠ 0 → ∀ z' ∈ S, p z' ≠ 0 → d ∣ z - z') → IsUnit d

theorem sep_of_aperiodic (hsum : ∑ z ∈ S, p z = 1) (hap : Aperiodic S p)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) :
    ∃ z ∈ S, ∃ z' ∈ S, p z ≠ 0 ∧ p z' ≠ 0 ∧
      Complex.exp (((z : ℝ) * θ : ℝ) * Complex.I) ≠ Complex.exp (((z' : ℝ) * θ : ℝ) * Complex.I) := by
  classical
  by_contra hcon
  push Not at hcon
  set T := S.filter (fun z => p z ≠ 0) with hT
  have hTne : T.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have : ∑ z ∈ S, p z = 0 := Finset.sum_eq_zero fun z hz => by
      by_contra hpz
      have : z ∈ T := by simp [hT, hz, hpz]
      simp [hE] at this
    linarith
  obtain ⟨z0, hz0⟩ := hTne
  have hz0' := Finset.mem_filter.mp hz0
  have hper : ∀ z ∈ T, ∃ k : ℤ, ((z : ℝ) - z0) * θ = k * (2 * Real.pi) := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    have := hcon z hz'.1 z0 hz0'.1 hz'.2 hz0'.2
    have hexp : Complex.exp ((((z:ℝ) - z0) * θ : ℝ) * Complex.I) = 1 := by
      have e : (((z:ℝ) - z0) * θ : ℝ) * Complex.I =
          (((z:ℝ) * θ : ℝ) * Complex.I) - (((z0:ℝ) * θ : ℝ) * Complex.I) := by push_cast; ring
      rw [e, Complex.exp_sub, this, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simpa using this
  choose! k hk using hper
  obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul T (fun z => z - z0)
  set g := T.gcd (fun z => z - z0) with hg
  have hgd : ∀ z ∈ T, g ∣ z - z0 := fun z hz => Finset.gcd_dvd hz
  have hunit : IsUnit g := hap g fun z hz hpz z' hz' hpz' => by
    have a := hgd z (by simp [hT, hz, hpz])
    have b := hgd z' (by simp [hT, hz', hpz'])
    have := dvd_sub a b
    simpa using this
  have hgθ : (g : ℝ) * θ = ((∑ z ∈ T, c z * k z : ℤ) : ℝ) * (2 * Real.pi) := by
    have : (g : ℝ) = ∑ z ∈ T, (((z:ℝ) - z0) * c z) := by
      rw [hc]; push_cast; rfl
    rw [this, Finset.sum_mul]; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [mul_assoc, mul_comm (c z : ℝ) θ, ← mul_assoc, hk z hz]; ring
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (g : ℝ) * θ = m * (2 * Real.pi) := ⟨_, hgθ⟩
  have hpi := Real.pi_pos
  rcases Int.isUnit_iff.mp hunit with hg1 | hg1
  · rw [hg1] at hm
    simp only [Int.cast_one, one_mul] at hm
    have a : (0:ℝ) < m := by nlinarith
    have b : (m:ℝ) < 1 := by nlinarith
    have a' : 0 < m := by exact_mod_cast a
    have b' : m < 1 := by exact_mod_cast b
    omega
  · rw [hg1] at hm
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hm
    have a : (0:ℝ) < -m := by nlinarith
    have b : -(m:ℝ) < 1 := by nlinarith
    have a' : 0 < -m := by exact_mod_cast a
    have b' : -m < 1 := by exact_mod_cast b
    omega

end
end JeffriesDiceTournaments.Ties
