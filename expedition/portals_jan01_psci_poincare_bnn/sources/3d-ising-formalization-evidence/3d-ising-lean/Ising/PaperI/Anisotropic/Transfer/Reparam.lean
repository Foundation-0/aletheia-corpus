import Ising.PaperI.Anisotropic.Transfer.Artanh
import Ising.Shared.Strips.Bonds.InversionLog
import Ising.Shared.Anisotropic.NormalForms.Residue

/-!
# The change of variables `c → w` and the factor `C_G` do not affect the first residue
(audit entry RFp4)

`manuscript/ising_obstructions_combined.tex`, l.789-796 (end of the proof of Lemma
`aniso:residue-formula`). The normal-form calculation is carried out in the variables
`c_e = artanh w_e`; `combQA_toW` is the substitution `c_b ↦ artanh(w_b)`, which expresses a
series in the variables `c` in the variables `w`.

* `combQA_toW_coeff` (l.790-793): for every multidegree `ν`, the coefficient of `w^ν` in the
  substituted series is the coefficient of `c^ν` plus a rational combination of coefficients of
  smaller total degree; `combQA_toW_coeff_squarefree`: squarefree coefficients are unchanged.
* `combQA_log_CGw` (l.794-796): `log C_G = ½ Σ_e log(1 - w_e²)`, with rational numbers as
  coefficients (regular and independent of `q`), and no squarefree term.
* `combQA_bondLam_eq_toW`: the vacuum eigenvalue of the transfer matrix in the variables `w`
  (`bondLam`) is `C_G(w)` times the substituted vacuum eigenvalue of `D exp W₀`.
* `combQA_residue_invariance` (l.793-794): through degree `2m`, `m = 2r - 1`, the coefficients
  of `log λ` in the two sets of variables differ by functions regular at `ζ`, and coincide at
  squarefree monomials; in degree `2m` the first residues coincide.

Proof. The family `artanh(w_b)` is substitutable although there are infinitely many bonds: a
monomial `w^d` occurs in `artanh(w_b)` only for `b` in the support of `d`
(`combQA_hasSubst_artanh`). The image `∏_b artanh(w_b)^{d_b}` of a monomial `c^d` has rational
coefficients, all its monomials are multiples of `w^d` in the variables of `w^d`, and the
coefficient of `w^d` is `1` (`combQA_rep_low`, a property stable under products,
`combQA_rep_low_monomial`). Hence `[w^e] f(artanh w) = Σ_{d ≤ e} [c^d] f · [w^e] (c^d)(artanh w)`
is a finite sum (`combQA_rep_coeff_toW`) whose term `d = e` is `[c^e] f`; for squarefree `e` the
other terms vanish. For `C_G`: `2 log (1 - w_b²)^{1/2} = log(1 - w_b²)` (`combQA_rep_log_sqrt`).
For the eigenvalue: the substitution is a ring homomorphism (`combQA_rep_hom`) that does not
lower degrees (`combQA_rep_toW_congr`), so it maps `exp(Σ c_b X_b)` to `exp(Σ artanh(w_b) X_b)`
(`combQA_rep_toW_exp`) and the eigen-equation of `D exp W₀` to an eigen-equation of the transfer
matrix `D Π = C_G D exp W₀` (`combQA_transfer_eq_w`) with eigenvalue `C_G · λ₀(artanh w)`;
pairing with the left eigenvector `ξ` of `D Π` (`combAN_DPi_transpose_mulVec`), whose product
with the substituted eigenvector has constant coefficient `1`, identifies this eigenvalue with
`bondLam`. The normalisation `λ₀ = 1 + O(c)` is not needed for this step; it is used for the
logarithm in `combQA_residue_invariance`, which is an induction on the degree with the
regularity statement `combA_logLam_residue_formula` of the library.
-/

set_option autoImplicit false

open Finset
open scoped Matrix

namespace Ising3D

/-- The substitution `c_b ↦ artanh(w_b)`: a series in the variables `c` expressed in the
variables `w`. -/
noncomputable def combQA_toW (f : BondSeries) : BondSeries :=
  MvPowerSeries.subst (fun b : Bond ↦ combQA_artanh b) f

/-! ### The family `artanh(w_b)` can be substituted -/

/-- The coefficients of `artanh w_b`: only the monomials `w_b^n` with `n` odd occur, with
coefficient `1/n`. -/
theorem combQA_rep_coeff_artanh (b : Bond) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (combQA_artanh b) =
      if μ = Finsupp.single b (μ b) ∧ Odd (μ b) then ((μ b : RatFunc ℚ))⁻¹ else 0 := by
  rw [combQA_artanh, combQA_coeff_subst_X, combQA_artanhS, PowerSeries.coeff_mk]
  by_cases h1 : μ = Finsupp.single b (μ b)
  · by_cases h2 : Odd (μ b)
    · simp only [← h1, h2, and_self, ↓reduceIte]
    · simp only [← h1, h2, and_false, ↓reduceIte]
  · simp only [h1, false_and, ↓reduceIte]

/-- The family `b ↦ artanh(w_b)` can be substituted (no constant terms, and each monomial occurs
in finitely many members). -/
theorem combQA_hasSubst_artanh :
    MvPowerSeries.HasSubst (fun b : Bond ↦ combQA_artanh b) where
  const_coeff b := by
    rw [combQA_art_constantCoeff_artanh]
    exact IsNilpotent.zero
  coeff_zero d := by
    refine d.support.finite_toSet.subset fun b hb ↦ ?_
    have hb' : MvPowerSeries.coeff d (combQA_artanh b) ≠ 0 := hb
    rw [combQA_rep_coeff_artanh] at hb'
    by_contra hbd
    rw [Finset.mem_coe, Finsupp.notMem_support_iff] at hbd
    apply hb'
    have h : ¬ (d = Finsupp.single b (d b) ∧ Odd (d b)) := by
      rintro ⟨-, h⟩
      rw [hbd] at h
      exact Nat.not_odd_zero h
    simp only [h, ↓reduceIte]

/-- `combQA_rep_low d f`: the series `f` has rational numbers as coefficients, every monomial
`w^e` of `f` is divisible by `w^d` and involves only the variables of `w^d`, and the coefficient
of `w^d` is `1`. -/
def combQA_rep_low (d : Bond →₀ ℕ) (f : BondSeries) : Prop :=
  (∀ e, MvPowerSeries.coeff e f ∈ (algebraMap ℚ (RatFunc ℚ)).range) ∧
    (∀ e, MvPowerSeries.coeff e f ≠ 0 → d ≤ e ∧ ∀ b, d b = 0 → e b = 0) ∧
    MvPowerSeries.coeff d f = 1

/-- The constant series `1` has lowest monomial `1`. -/
theorem combQA_rep_low_one : combQA_rep_low 0 1 := by
  classical
  refine ⟨fun e ↦ ?_, fun e he ↦ ?_, ?_⟩
  · rw [MvPowerSeries.coeff_one]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  · rw [MvPowerSeries.coeff_one] at he
    have h0 : e = 0 := by
      by_contra h
      simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at he
    subst h0
    exact ⟨le_rfl, fun _ _ ↦ rfl⟩
  · simp only [MvPowerSeries.coeff_one, ↓reduceIte]

/-- Lowest monomials multiply. -/
theorem combQA_rep_low_mul {d₁ d₂ : Bond →₀ ℕ} {f g : BondSeries}
    (hf : combQA_rep_low d₁ f) (hg : combQA_rep_low d₂ g) :
    combQA_rep_low (d₁ + d₂) (f * g) := by
  classical
  refine ⟨fun e ↦ ?_, fun e he ↦ ?_, ?_⟩
  · rw [MvPowerSeries.coeff_mul]
    exact Subring.sum_mem _ fun p _ ↦ Subring.mul_mem _ (hf.1 p.1) (hg.1 p.2)
  · rw [MvPowerSeries.coeff_mul] at he
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨h1, h1'⟩ := hf.2.1 p.1 (left_ne_zero_of_mul hne)
    obtain ⟨h2, h2'⟩ := hg.2.1 p.2 (right_ne_zero_of_mul hne)
    rw [← hp]
    refine ⟨add_le_add h1 h2, fun b hb ↦ ?_⟩
    rw [Finsupp.add_apply, Nat.add_eq_zero_iff] at hb
    rw [Finsupp.add_apply, h1' b hb.1, h2' b hb.2]
  · rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
    · rw [hf.2.2, hg.2.2, mul_one]
    · intro p hp hne
      by_contra h
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h1 := (hf.2.1 p.1 (left_ne_zero_of_mul h)).1
      have h2 := (hg.2.1 p.2 (right_ne_zero_of_mul h)).1
      apply hne
      have key : ∀ b, p.1 b = d₁ b ∧ p.2 b = d₂ b := fun b ↦ by
        have h3 := DFunLike.congr_fun hp b
        rw [Finsupp.add_apply, Finsupp.add_apply] at h3
        have h4 := h1 b
        have h5 := h2 b
        omega
      exact Prod.ext (Finsupp.ext fun b ↦ (key b).1) (Finsupp.ext fun b ↦ (key b).2)
    · intro h
      have hmem : (d₁, d₂) ∈ Finset.HasAntidiagonal.antidiagonal (d₁ + d₂) := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
      exact absurd hmem h

/-- Lowest monomials of powers. -/
theorem combQA_rep_low_pow {d : Bond →₀ ℕ} {f : BondSeries} (hf : combQA_rep_low d f) (n : ℕ) :
    combQA_rep_low (n • d) (f ^ n) := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero]
    exact combQA_rep_low_one
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact combQA_rep_low_mul ih hf

/-- Lowest monomials of finite products. -/
theorem combQA_rep_low_prod {ι : Type*} (s : Finset ι) (δ : ι → Bond →₀ ℕ) (f : ι → BondSeries)
    (h : ∀ i ∈ s, combQA_rep_low (δ i) (f i)) :
    combQA_rep_low (∑ i ∈ s, δ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact combQA_rep_low_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact combQA_rep_low_mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- `artanh w_b = w_b + O(w_b³)` has lowest monomial `w_b`. -/
theorem combQA_rep_low_artanh (b : Bond) :
    combQA_rep_low (Finsupp.single b 1) (combQA_artanh b) := by
  classical
  refine ⟨fun e ↦ ?_, fun e he ↦ ?_, ?_⟩
  · rw [combQA_rep_coeff_artanh]
    split_ifs
    · exact ⟨((e b : ℚ))⁻¹, by rw [map_inv₀, map_natCast]⟩
    · exact Subring.zero_mem _
  · rw [combQA_rep_coeff_artanh] at he
    have h : e = Finsupp.single b (e b) ∧ Odd (e b) := by
      by_contra h
      simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at he
    refine ⟨fun c ↦ ?_, fun c hc ↦ ?_⟩
    · by_cases hcb : c = b
      · subst hcb
        rw [Finsupp.single_eq_same]
        exact h.2.pos
      · rw [Finsupp.single_eq_of_ne hcb]
        exact Nat.zero_le _
    · have hcb : c ≠ b := by
        rintro rfl
        rw [Finsupp.single_eq_same] at hc
        exact one_ne_zero hc
      rw [h.1, Finsupp.single_eq_of_ne hcb]
  · rw [combQA_rep_coeff_artanh]
    simp only [Finsupp.single_eq_same, odd_one, and_self, ↓reduceIte, Nat.cast_one, inv_one]

/-- The image of the monomial `c^d` under the substitution, `∏_b artanh(w_b)^{d_b}`, has lowest
monomial `w^d`. -/
theorem combQA_rep_low_monomial (d : Bond →₀ ℕ) :
    combQA_rep_low d (d.prod fun b n ↦ combQA_artanh b ^ n) := by
  have h := combQA_rep_low_prod d.support (fun b ↦ d b • Finsupp.single b 1)
    (fun b ↦ combQA_artanh b ^ d b) fun b _ ↦ combQA_rep_low_pow (combQA_rep_low_artanh b) (d b)
  have hd : ∑ b ∈ d.support, d b • Finsupp.single b 1 = d := by
    conv_rhs => rw [← Finsupp.sum_single d]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hd] at h
  exact h

/-- The coefficients of the substituted series: a finite sum over the multidegrees `d ≤ e`. -/
theorem combQA_rep_coeff_toW (f : BondSeries) (e : Bond →₀ ℕ) :
    MvPowerSeries.coeff e (combQA_toW f) = ∑ d ∈ Finset.Icc 0 e, MvPowerSeries.coeff d f *
      MvPowerSeries.coeff e (d.prod fun b n ↦ combQA_artanh b ^ n) := by
  rw [combQA_toW, MvPowerSeries.coeff_subst combQA_hasSubst_artanh,
    finsum_eq_sum_of_support_subset (s := Finset.Icc 0 e)]
  · simp only [smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    have h := (combQA_rep_low_monomial d).2.1 e (right_ne_zero_of_smul hd)
    rw [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨zero_le, h.1⟩

/-- The substitution does not lower degrees: two series that agree through degree `n` have
substituted series that agree through degree `n`. -/
theorem combQA_rep_toW_congr {f g : BondSeries} {n : ℕ}
    (h : ∀ μ : Bond →₀ ℕ, μ.degree ≤ n → MvPowerSeries.coeff μ f = MvPowerSeries.coeff μ g)
    {ν : Bond →₀ ℕ} (hν : ν.degree ≤ n) :
    MvPowerSeries.coeff ν (combQA_toW f) = MvPowerSeries.coeff ν (combQA_toW g) := by
  rw [combQA_rep_coeff_toW, combQA_rep_coeff_toW]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [h d ((Finsupp.degree_mono (Finset.mem_Icc.mp hd).2).trans hν)]

/-! ### The coefficients of the substituted series -/

/-- **RFp4** (l.790-793): replacing `c_e` by `artanh w_e = w_e + O(w_e³)` modifies the
coefficient of a multidegree `ν` only by a rational combination of coefficients of smaller total
degree: there are a finite set `s` of multidegrees of degree `< |ν|` and rational numbers `κ`,
independent of the series, with `[w^ν] f(artanh w) = [c^ν] f + Σ_{μ ∈ s} κ_μ [c^μ] f`. -/
theorem combQA_toW_coeff (ν : Bond →₀ ℕ) :
    ∃ (s : Finset (Bond →₀ ℕ)) (κ : (Bond →₀ ℕ) → ℚ), (∀ μ ∈ s, μ.degree < ν.degree) ∧
      ∀ f : BondSeries, MvPowerSeries.coeff ν (combQA_toW f) =
        MvPowerSeries.coeff ν f +
          ∑ μ ∈ s, algebraMap ℚ (RatFunc ℚ) (κ μ) * MvPowerSeries.coeff μ f := by
  classical
  have hκ : ∀ μ : Bond →₀ ℕ, ∃ c : ℚ, algebraMap ℚ (RatFunc ℚ) c =
      MvPowerSeries.coeff ν (μ.prod fun b n ↦ combQA_artanh b ^ n) := fun μ ↦
    (combQA_rep_low_monomial μ).1 ν
  choose κ hκ using hκ
  have hmem : ν ∈ Finset.Icc 0 ν := Finset.mem_Icc.mpr ⟨zero_le, le_rfl⟩
  refine ⟨(Finset.Icc 0 ν).erase ν, κ, fun μ hμ ↦ ?_, fun f ↦ ?_⟩
  · rw [Finset.mem_erase, Finset.mem_Icc] at hμ
    exact Finsupp.degree_strictMono (lt_of_le_of_ne hμ.2.2 hμ.1)
  · rw [combQA_rep_coeff_toW, ← Finset.add_sum_erase _ _ hmem, (combQA_rep_low_monomial ν).2.2,
      mul_one]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hκ, mul_comm]

/-- **RFp4** (l.793): the change of variables leaves squarefree coefficients unchanged. -/
theorem combQA_toW_coeff_squarefree (f : BondSeries) (E : Finset Bond) :
    MvPowerSeries.coeff (bondExp E) (combQA_toW f) = MvPowerSeries.coeff (bondExp E) f := by
  classical
  rw [combQA_rep_coeff_toW, Finset.sum_eq_single (bondExp E)]
  · rw [(combQA_rep_low_monomial _).2.2, mul_one]
  · intro d _ hne
    by_contra h
    obtain ⟨h1, h2⟩ := (combQA_rep_low_monomial d).2.1 _ (right_ne_zero_of_mul h)
    apply hne
    ext b
    have h3 := h1 b
    have h4 := h2 b
    rw [bondExp_apply] at h3 h4 ⊢
    by_cases hb : b ∈ E
    · simp only [hb, ↓reduceIte] at h3 h4 ⊢
      omega
    · simp only [hb, ↓reduceIte] at h3 ⊢
      omega
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨zero_le, le_rfl⟩) h

/-- The substitution preserves constant coefficients. -/
theorem combQA_rep_constantCoeff_toW (f : BondSeries) :
    MvPowerSeries.constantCoeff (combQA_toW f) = MvPowerSeries.constantCoeff f := by
  have h := combQA_toW_coeff_squarefree f ∅
  rwa [bondExp_empty, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h

/-! ### The logarithm of `C_G` -/

/-- `log (1 - w_b²)^{1/2} = ½ log(1 - w_b²)`. -/
theorem combQA_rep_log_sqrt (b : Bond) :
    (PowerSeries.log ℚ).subst (combQA_sqrt b - 1) = (2 : RatFunc ℚ)⁻¹ • bondInvLog b := by
  have h1 := (combQA_sqrt_sq b).2
  have h := inversion_log_subst_mul (combQA_sqrt b) (combQA_sqrt b) h1 h1
  have e : combQA_sqrt b * combQA_sqrt b - 1 = -(MvPowerSeries.X b : BondSeries) ^ 2 := by
    rw [← pow_two, (combQA_sqrt_sq b).1]
    ring
  rw [e] at h
  rw [bondInvLog, h, ← two_smul (RatFunc ℚ), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- The coefficients of `log(1 - w_b²)` are rational numbers. -/
theorem combQA_rep_coeff_bondInvLog_rat (b : Bond) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (bondInvLog b) ∈ (algebraMap ℚ (RatFunc ℚ)).range := by
  by_cases h : ∃ m : ℕ, μ = Finsupp.single b (2 * m)
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_bondInvLog_single]
    exact ⟨-(1 / (m : ℚ)), by rw [map_neg, map_div₀, map_one, map_natCast]⟩
  · rw [coeff_bondInvLog_of_ne b fun m hm ↦ h ⟨m, hm⟩]
    exact Subring.zero_mem _

/-- The series `log(1 - w_b²)` has no squarefree monomial. -/
theorem combQA_rep_coeff_bondInvLog_bondExp (b : Bond) (E : Finset Bond) :
    MvPowerSeries.coeff (bondExp E) (bondInvLog b) = 0 := by
  by_cases h : ∃ m : ℕ, bondExp E = Finsupp.single b (2 * m)
  · obtain ⟨m, hm⟩ := h
    have h1 := DFunLike.congr_fun hm b
    rw [bondExp_apply, Finsupp.single_eq_same] at h1
    have hm0 : m = 0 := by
      split_ifs at h1 <;> omega
    subst hm0
    rw [hm, coeff_bondInvLog_single, Nat.cast_zero, div_zero, neg_zero]
  · exact coeff_bondInvLog_of_ne b fun m hm ↦ h ⟨m, hm⟩

/-- **RFp4** (l.794-796): the scalar factor contributes `log C_G = ½ Σ_e log(1 - w_e²)`, whose
coefficients are rational numbers (independent of `q`, regular at every point) and vanish at the
squarefree monomials. -/
theorem combQA_log_CGw (𝔅 : Finset Bond) :
    (PowerSeries.log ℚ).subst (combQA_CGw 𝔅 - 1) =
        (2 : RatFunc ℚ)⁻¹ • ∑ b ∈ 𝔅, bondInvLog b ∧
      (∀ μ : Bond →₀ ℕ, ∃ c : ℚ, MvPowerSeries.coeff μ
        ((PowerSeries.log ℚ).subst (combQA_CGw 𝔅 - 1) : BondSeries) =
          algebraMap ℚ (RatFunc ℚ) c) ∧
      ∀ E : Finset Bond, MvPowerSeries.coeff (bondExp E)
        ((PowerSeries.log ℚ).subst (combQA_CGw 𝔅 - 1) : BondSeries) = 0 := by
  have hmain : ((PowerSeries.log ℚ).subst (combQA_CGw 𝔅 - 1) : BondSeries) =
      (2 : RatFunc ℚ)⁻¹ • ∑ b ∈ 𝔅, bondInvLog b := by
    rw [combQA_CGw, inversion_log_subst_prod 𝔅 _ fun b _ ↦ (combQA_sqrt_sq b).2,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ combQA_rep_log_sqrt b
  have hcoef : ∀ μ : Bond →₀ ℕ, MvPowerSeries.coeff μ
      ((PowerSeries.log ℚ).subst (combQA_CGw 𝔅 - 1) : BondSeries) =
      (2 : RatFunc ℚ)⁻¹ * ∑ b ∈ 𝔅, MvPowerSeries.coeff μ (bondInvLog b) := by
    intro μ
    rw [hmain, MvPowerSeries.coeff_smul, map_sum]
  refine ⟨hmain, fun μ ↦ ?_, fun E ↦ ?_⟩
  · have hr : MvPowerSeries.coeff μ
        ((PowerSeries.log ℚ).subst (combQA_CGw 𝔅 - 1) : BondSeries) ∈
        (algebraMap ℚ (RatFunc ℚ)).range := by
      rw [hcoef]
      exact Subring.mul_mem _ ⟨(2 : ℚ)⁻¹, by rw [map_inv₀, map_ofNat]⟩
        (Subring.sum_mem _ fun b _ ↦ combQA_rep_coeff_bondInvLog_rat b μ)
    obtain ⟨c, hc⟩ := hr
    exact ⟨c, hc.symm⟩
  · rw [hcoef, Finset.sum_eq_zero fun b _ ↦ combQA_rep_coeff_bondInvLog_bondExp b E, mul_zero]

/-! ### The substitution as a ring homomorphism -/

/-- The substitution `c_b ↦ artanh(w_b)` as a ring homomorphism. -/
noncomputable def combQA_rep_hom : BondSeries →+* BondSeries :=
  (MvPowerSeries.substAlgHom (R := RatFunc ℚ) combQA_hasSubst_artanh).toRingHom

/-- The ring homomorphism is the substitution. -/
theorem combQA_rep_hom_apply (f : BondSeries) : combQA_rep_hom f = combQA_toW f := by
  rw [combQA_toW, ← MvPowerSeries.substAlgHom_apply combQA_hasSubst_artanh]
  rfl

/-- The substitution fixes the constants. -/
theorem combQA_rep_hom_C (c : RatFunc ℚ) :
    combQA_rep_hom (MvPowerSeries.C c) = MvPowerSeries.C c := by
  rw [combQA_rep_hom_apply, combQA_toW, MvPowerSeries.subst_C]

/-- The substitution maps `c_b` to `artanh(w_b)`. -/
theorem combQA_rep_hom_X (b : Bond) :
    combQA_rep_hom (MvPowerSeries.X b) = combQA_artanh b := by
  rw [combQA_rep_hom_apply, combQA_toW, MvPowerSeries.subst_X combQA_hasSubst_artanh]

/-- The substitution maps the exponent `W₀ = Σ_b c_b X_b` to `Σ_b artanh(w_b) X_b`. -/
theorem combQA_rep_map_W0 (Ω : Finset Site) (𝔅 : Finset Bond) :
    (combA_W0 Ω 𝔅).map combQA_rep_hom = combQA_W0w Ω 𝔅 := by
  refine Matrix.ext fun S' S ↦ ?_
  rw [Matrix.map_apply, combA_W0, combQA_W0w, Matrix.sum_apply, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
    combQA_rep_hom_X, combA_flip]
  split_ifs
  · rw [map_one]
  · rw [map_zero]

/-- The truncated exponential commutes with the substitution. -/
theorem combQA_rep_map_expTrunc {Ω : Finset Site} (W : combA_Mat Ω) (d : ℕ) :
    (combA_expTrunc W d).map combQA_rep_hom = combA_expTrunc (W.map combQA_rep_hom) d := by
  have h : ∀ M : combA_Mat Ω, M.map combQA_rep_hom = combQA_rep_hom.mapMatrix M := fun _ ↦ rfl
  rw [combA_expTrunc, combA_expTrunc, h, h, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_pow]
  refine Matrix.ext fun S' S ↦ ?_
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, combQA_rep_hom_C, Matrix.map_apply]

/-- The coefficientwise exponential commutes with the substitution: `exp(Σ_b c_b X_b)` becomes
`exp(Σ_b artanh(w_b) X_b)`. -/
theorem combQA_rep_toW_exp (Ω : Finset Site) (𝔅 : Finset Bond) (S' S : combA_State Ω) :
    combQA_toW (combQA_exp (combA_W0 Ω 𝔅) S' S) = combQA_exp (combQA_W0w Ω 𝔅) S' S := by
  refine MvPowerSeries.ext fun ν ↦ ?_
  have e : MvPowerSeries.coeff ν (combQA_exp (combQA_W0w Ω 𝔅) S' S) =
      MvPowerSeries.coeff ν (combA_expTrunc (combQA_W0w Ω 𝔅) ν.degree S' S) := rfl
  rw [e, combQA_rep_toW_congr (combQA_exp_eqModDeg (combAN_noConst_W0 Ω 𝔅) ν.degree S' S) le_rfl,
    ← combQA_rep_hom_apply, ← combQA_rep_map_W0, ← combQA_rep_map_expTrunc, Matrix.map_apply]

/-! ### The vacuum eigenvalue -/

/-- The vacuum eigenvalues in the two sets of variables: if `(λ₀, ψ₀)` is a formal vacuum
eigenpair of `D exp W₀` (variables `c`), then the vacuum eigenvalue `bondLam` of the transfer
matrix `D ∏_b (I + w_b X_b)` is `C_G(w) · λ₀(artanh w)`. Only the normalisation of the vacuum
component of `ψ₀` is used (the constant coefficient of `λ₀` is then `1` automatically). -/
theorem combQA_bondLam_eq_toW {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    {lam₀ : BondSeries} {ψ₀ : combA_State Ω → BondSeries}
    (hψ : MvPowerSeries.constantCoeff (ψ₀ (combA_vac Ω)) = 1)
    (heig : (combA_diagD Ω * combQA_exp (combA_W0 Ω 𝔅)) *ᵥ ψ₀ = lam₀ • ψ₀) :
    bondLam Ω 𝔅 = combQA_CGw 𝔅 * combQA_toW lam₀ := by
  classical
  obtain ⟨χ, hχ⟩ : ∃ χ : combA_State Ω → BondSeries, χ = fun S ↦ combQA_toW (ψ₀ S) := ⟨_, rfl⟩
  have h1 : (combA_diagD Ω * combQA_exp (combQA_W0w Ω 𝔅)) *ᵥ χ = combQA_toW lam₀ • χ := by
    funext S'
    have h := congrArg combQA_rep_hom (congrFun heig S')
    simp only [Matrix.mulVec, dotProduct, combA_diagD, Matrix.diagonal_mul, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, combQA_rep_hom_C] at h ⊢
    simp only [combQA_rep_hom_apply, combQA_rep_toW_exp] at h
    rw [hχ]
    exact h
  have h2 : (combA_diagD Ω * combAN_Pi Ω 𝔅) *ᵥ χ = (combQA_CGw 𝔅 * combQA_toW lam₀) • χ := by
    have h := combQA_transfer_eq_w (Ω := Ω) h𝔅
    rw [combQA_Tw] at h
    rw [h, Matrix.smul_mulVec, h1, smul_smul]
  have h3 := combAN_DPi_transpose_mulVec Ω 𝔅
  have h4 : bondLam Ω 𝔅 * (combAN_phi Ω 𝔅 ⬝ᵥ χ) =
      (combQA_CGw 𝔅 * combQA_toW lam₀) * (combAN_phi Ω 𝔅 ⬝ᵥ χ) := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← h3, Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, h2, dotProduct_smul, smul_eq_mul]
  have h5 : MvPowerSeries.constantCoeff (combAN_phi Ω 𝔅 ⬝ᵥ χ) = 1 := by
    rw [dotProduct, map_sum, Finset.sum_eq_single (combA_vac Ω)]
    · have e : combAN_phi Ω 𝔅 (combA_vac Ω) = bondXi Ω 𝔅 ∅ := rfl
      rw [map_mul, e, bondXi_empty, map_one, one_mul, hχ, combQA_rep_constantCoeff_toW, hψ]
    · intro S _ hS
      have e : combAN_phi Ω 𝔅 S = bondXi Ω 𝔅 S := rfl
      rw [map_mul, e, constantCoeff_bondXi Ω 𝔅 fun h ↦ hS (Subtype.ext h), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hu : IsUnit (combAN_phi Ω 𝔅 ⬝ᵥ χ) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, h5]
    exact isUnit_one
  exact hu.mul_left_injective h4

/-! ### The first residue -/

/-- The substitution commutes with the formal logarithm. -/
theorem combQA_rep_toW_log {f : BondSeries} (hf : MvPowerSeries.constantCoeff f = 1) :
    combQA_toW ((PowerSeries.log ℚ).subst (f - 1)) =
      (PowerSeries.log ℚ).subst (combQA_toW f - 1) := by
  have h0 : MvPowerSeries.constantCoeff (f - 1) = 0 := by
    rw [map_sub, hf, map_one, sub_self]
  have ha : MvPowerSeries.HasSubst (fun _ : Unit ↦ f - 1) :=
    (PowerSeries.HasSubst.of_constantCoeff_zero h0).const
  have h := MvPowerSeries.subst_comp_subst_apply (R := ℚ) ha combQA_hasSubst_artanh
    (PowerSeries.log ℚ)
  have e : MvPowerSeries.subst (fun b : Bond ↦ combQA_artanh b) (f - 1) = combQA_toW f - 1 := by
    have e1 : MvPowerSeries.subst (fun b : Bond ↦ combQA_artanh b) (f - 1) =
        combQA_toW (f - 1) := rfl
    rw [e1, ← combQA_rep_hom_apply, ← combQA_rep_hom_apply, map_sub, map_one]
  rw [e] at h
  exact h

/-- **RFp4** (l.789-796): the change of variables and the factor `C_G` do not affect the first
residue. Let `λ₀` be the vacuum eigenvalue of `D exp W₀` in the variables `c` and `ζ` a
primitive `r`-th root of unity, `m = 2r - 1`. For every multidegree `ν` of degree at most `2m`,
`[w^ν] log λ - [c^ν] log λ₀` is regular at `ζ` (it is a rational combination of the regular
coefficients of smaller degree plus a rational number); it vanishes if `ν` is squarefree; and
in degree `2m` the first residues `lim (1 - q^r) [·]` at `ζ` of the two coefficients agree. -/
theorem combQA_residue_invariance {ζ : ℂ} {r : ℕ} (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) {lam₀ : BondSeries}
    {ψ₀ : combA_State Ω → BondSeries} (hlam : MvPowerSeries.constantCoeff lam₀ = 1)
    (hψ : MvPowerSeries.constantCoeff (ψ₀ (combA_vac Ω)) = 1)
    (heig : (combA_diagD Ω * combQA_exp (combA_W0 Ω 𝔅)) *ᵥ ψ₀ = lam₀ • ψ₀) :
    (∀ ν : Bond →₀ ℕ, ν.degree ≤ 2 * (2 * r - 1) →
      MvPowerSeries.coeff ν (bondLogLam Ω 𝔅) -
        MvPowerSeries.coeff ν ((PowerSeries.log ℚ).subst (lam₀ - 1) : BondSeries) ∈ regAt ζ) ∧
      (∀ E : Finset Bond, MvPowerSeries.coeff (bondExp E) (bondLogLam Ω 𝔅) =
        MvPowerSeries.coeff (bondExp E) ((PowerSeries.log ℚ).subst (lam₀ - 1) : BondSeries)) ∧
      ∀ ν : Bond →₀ ℕ, ν.degree + 2 = 4 * r →
        (1 - (RatFunc.X : RatFunc ℚ) ^ r) *
            MvPowerSeries.coeff ν ((PowerSeries.log ℚ).subst (lam₀ - 1) : BondSeries) ∈
          regAt ζ ∧
        ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) *
            MvPowerSeries.coeff ν ((PowerSeries.log ℚ).subst (lam₀ - 1) : BondSeries)) =
          ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) *
            MvPowerSeries.coeff ν (bondLogLam Ω 𝔅)) := by
  obtain ⟨g, hg⟩ : ∃ g : BondSeries, g = (PowerSeries.log ℚ).subst (lam₀ - 1) := ⟨_, rfl⟩
  rw [← hg]
  have hlamW : MvPowerSeries.constantCoeff (combQA_toW lam₀) = 1 := by
    rw [combQA_rep_constantCoeff_toW, hlam]
  have hCG : MvPowerSeries.constantCoeff (combQA_CGw 𝔅) = 1 := by
    rw [combQA_CGw, map_prod]
    exact Finset.prod_eq_one fun b _ ↦ (combQA_sqrt_sq b).2
  have hlog : bondLogLam Ω 𝔅 =
      (PowerSeries.log ℚ).subst (combQA_CGw 𝔅 - 1) + combQA_toW g := by
    rw [bondLogLam, combQA_bondLam_eq_toW h𝔅 hψ heig, inversion_log_subst_mul _ _ hCG hlamW,
      hg, combQA_rep_toW_log hlam]
  obtain ⟨-, hrat, hsq⟩ := combQA_log_CGw 𝔅
  obtain ⟨hreg, hres⟩ := combA_logLam_residue_formula hζ Ω 𝔅
  have hratreg : ∀ ν : Bond →₀ ℕ, MvPowerSeries.coeff ν
      ((PowerSeries.log ℚ).subst (combQA_CGw 𝔅 - 1) : BondSeries) ∈ regAt ζ := by
    intro ν
    obtain ⟨c, hc⟩ := hrat ν
    rw [hc]
    exact algebraMap_rat_mem_regAt ζ c
  have hdiff : ∀ ν : Bond →₀ ℕ, ∃ (s : Finset (Bond →₀ ℕ)) (κ : (Bond →₀ ℕ) → ℚ),
      (∀ μ ∈ s, μ.degree < ν.degree) ∧
        MvPowerSeries.coeff ν (bondLogLam Ω 𝔅) - MvPowerSeries.coeff ν g =
          MvPowerSeries.coeff ν ((PowerSeries.log ℚ).subst (combQA_CGw 𝔅 - 1) : BondSeries) +
            ∑ μ ∈ s, algebraMap ℚ (RatFunc ℚ) (κ μ) * MvPowerSeries.coeff μ g := by
    intro ν
    obtain ⟨s, κ, hs, hf⟩ := combQA_toW_coeff ν
    refine ⟨s, κ, hs, ?_⟩
    rw [hlog, map_add, hf g]
    ring
  have hgreg : ∀ n : ℕ, ∀ ν : Bond →₀ ℕ, ν.degree = n → n < 4 * r - 2 →
      MvPowerSeries.coeff ν g ∈ regAt ζ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ν hν hn
      obtain ⟨s, κ, hs, hd⟩ := hdiff ν
      have e : MvPowerSeries.coeff ν g = MvPowerSeries.coeff ν (bondLogLam Ω 𝔅) -
          (MvPowerSeries.coeff ν ((PowerSeries.log ℚ).subst (combQA_CGw 𝔅 - 1) : BondSeries) +
            ∑ μ ∈ s, algebraMap ℚ (RatFunc ℚ) (κ μ) * MvPowerSeries.coeff μ g) := by
        rw [← hd]
        ring
      rw [e]
      refine Subring.sub_mem _ (hreg ν (hν ▸ hn)) (Subring.add_mem _ (hratreg ν)
        (Subring.sum_mem _ fun μ hμ ↦ Subring.mul_mem _ (algebraMap_rat_mem_regAt ζ _) ?_))
      have hlt := hs μ hμ
      exact ih μ.degree (hν ▸ hlt) μ rfl (by omega)
  have h1 : ∀ ν : Bond →₀ ℕ, ν.degree ≤ 2 * (2 * r - 1) →
      MvPowerSeries.coeff ν (bondLogLam Ω 𝔅) - MvPowerSeries.coeff ν g ∈ regAt ζ := by
    intro ν hν
    obtain ⟨s, κ, hs, hd⟩ := hdiff ν
    rw [hd]
    refine Subring.add_mem _ (hratreg ν)
      (Subring.sum_mem _ fun μ hμ ↦ Subring.mul_mem _ (algebraMap_rat_mem_regAt ζ _) ?_)
    have hlt := hs μ hμ
    exact hgreg μ.degree μ rfl (by omega)
  refine ⟨h1, fun E ↦ ?_, fun ν hν ↦ ?_⟩
  · rw [hlog, map_add, hsq E, zero_add, combQA_toW_coeff_squarefree]
  · obtain ⟨hr1, -⟩ := hres ν hν
    obtain ⟨h3, h4⟩ := one_sub_X_pow_mul_mem_regAt_and_ratEval_eq_zero hζ (h1 ν (by omega))
    have e : (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff ν g =
        (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff ν (bondLogLam Ω 𝔅) -
          (1 - (RatFunc.X : RatFunc ℚ) ^ r) *
            (MvPowerSeries.coeff ν (bondLogLam Ω 𝔅) - MvPowerSeries.coeff ν g) := by
      ring
    rw [e]
    exact ⟨Subring.sub_mem _ hr1 h3, by rw [ratEval_sub hr1 h3, h4, sub_zero]⟩

end Ising3D
