import Ising.Shared.Lattice.SiteInsertion.Compare
import Ising.Shared.Lattice.SiteInsertion.Tiling
import Ising.Shared.Lattice.SiteInsertion.Law

/-!
# The zero-field site-insertion identity (claim SSI-v1 of the upstream package), stage S6

With `S_R` the sum of the three marked pair correlations in the predecessor region `P_R`,
`S = lim S_R` and `φ_R = log 2 + 3 log cosh K + log(1 + tanh² K · S_R)`:

* `siteIns_identity`: `ψ(K) = log 2 + 3 log cosh K + log(1 + tanh² K · S(K))` for `K ≥ 0`;
* `siteIns_enclosure`: `φ_R ≤ ψ(K) ≤ φ_R + 3K/(R+1)` for `K ≥ 0`, `R ≥ 1`;
* `siteIns_S_enclosure`: `S_R ≤ S ≤ min(3, ((1 + v² S_R) e^{3K/(R+1)} - 1)/v²)` for `K > 0`.

Proof. By the lexicographic telescope, `log Z_Λ = Σ_y log q_y` for the cube `Λ = [0, L)³`.

* Upper bound: in the cube of side `R + 1` every translated predecessor region lies in `P_R`,
  so `q_y ≤ Q_R` and `p_{R+1} ≤ φ_R`; the tiling bound `ψ ≤ p_{R+1} + 3K/(R+1)` closes it.
* Lower bound: in the cube of side `m + 2R` the `m³` sites at distance at least `R` from the
  faces have `q_y ≥ Q_R`, the others `q_y ≥ 2`; dividing by `(m + 2R)³` and letting `m → ∞`
  gives `ψ ≥ φ_R`.
* `R → ∞` and continuity of the logarithm give the identity.

As a by-product every finite region satisfies `log Z_Λ ≤ |Λ| ψ(K)`
(`siteIns_log_partitionFn_le`), so `0 ≤ ψ(K) - L⁻³ log Z_{[0,L)³} ≤ 3K/L`.

The other locked statements of the module are in `SiteInsLimits.lean` (claim 1),
`SiteInsTrace.lean` (one-site trace), `SiteInsTiling.lean` (cube tiling bound) and
`SiteInsLaw.lean` (claim 4).
-/

open Filter Topology

namespace Ising3D

/-- The cube `[0, L)³` has `L³` sites. -/
theorem siteIns_card_box_const (L : ℕ) : (box fun _ ↦ L).card = L ^ 3 := by
  simp [box, Fintype.card_piFinset]

/-- **Upper bound in the cube of side `R + 1`.** For `K ≥ 0` and `R ≥ 1`,
`log Z_{[0,R+1)³} ≤ (R + 1)³ φ_R`: every translated predecessor region of the cube lies in
`P_R`. -/
theorem siteIns_log_partitionFn_cube_le {K : ℝ} (hK : 0 ≤ K) {R : ℕ} (hR : 1 ≤ R) :
    Real.log (partitionFn (box fun _ ↦ R + 1) (fun _ ↦ K) 0) ≤
      ((R + 1 : ℕ) : ℝ) ^ 3 * siteIns_phi R K := by
  rw [siteIns_log_partitionFn_eq_sum hK]
  have hq : ∀ y ∈ box (fun _ ↦ R + 1),
      Real.log (siteIns_q ((box fun _ ↦ R + 1).filter fun x ↦ siteIns_lexLt x y) y K) ≤
        siteIns_phi R K := by
    intro y hy
    rw [← siteIns_log_Q_S hK hR]
    refine Real.log_le_log (siteIns_q_pos hK _ y) (siteIns_q_le_Q hK hR fun x hx ↦ ?_)
    obtain ⟨hxb, hxy⟩ := Finset.mem_filter.1 hx
    refine siteIns_mem_pred.2
      ⟨mem_cube_iff_abs_le.2 fun d ↦ ?_, (siteIns_lexLt_sub_zero x y).2 hxy⟩
    simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hxb hy
    have h1 := hxb d
    have h2 := hy d
    rw [Pi.sub_apply, abs_le]
    omega
  calc ∑ y ∈ box (fun _ ↦ R + 1),
        Real.log (siteIns_q ((box fun _ ↦ R + 1).filter fun x ↦ siteIns_lexLt x y) y K)
      ≤ ∑ _y ∈ box (fun _ ↦ R + 1), siteIns_phi R K := Finset.sum_le_sum hq
    _ = ((R + 1 : ℕ) : ℝ) ^ 3 * siteIns_phi R K := by
      rw [Finset.sum_const, siteIns_card_box_const, nsmul_eq_mul]
      push_cast
      ring

/-- **Lower bound in the cube of side `m + 2R`.** For `K ≥ 0` and `R ≥ 1`,
`log Z_{[0,m+2R)³} ≥ (m + 2R)³ log 2 + m³ (φ_R - log 2)`: the `m³` sites at distance at least
`R` from the faces have site factor at least `Q_R`, all the others at least `2`. -/
theorem siteIns_le_log_partitionFn_cube {K : ℝ} (hK : 0 ≤ K) {R : ℕ} (hR : 1 ≤ R) (m : ℕ) :
    ((m + 2 * R : ℕ) : ℝ) ^ 3 * Real.log 2 + (m : ℝ) ^ 3 * (siteIns_phi R K - Real.log 2) ≤
      Real.log (partitionFn (box fun _ ↦ m + 2 * R) (fun _ ↦ K) 0) := by
  set Λ : Finset Site := box fun _ ↦ m + 2 * R with hΛ
  set I : Finset Site := Fintype.piFinset fun _ : Fin 3 ↦ Finset.Ico (R : ℤ) (R + m) with hI
  have hIΛ : I ⊆ Λ := by
    intro y hy
    simp only [hI, hΛ, box, Fintype.mem_piFinset, Finset.mem_Ico] at hy ⊢
    intro d
    have := hy d
    omega
  have hIcard : I.card = m ^ 3 := by
    simp [hI, Fintype.card_piFinset]
  have hΛcard : Λ.card = (m + 2 * R) ^ 3 := siteIns_card_box_const _
  have hcard : ((Λ \ I).card : ℝ) = ((m + 2 * R : ℕ) : ℝ) ^ 3 - (m : ℝ) ^ 3 := by
    have h := Finset.card_sdiff_add_card_eq_card hIΛ
    rw [hIcard, hΛcard] at h
    have h' : ((Λ \ I).card : ℝ) + (m : ℝ) ^ 3 = ((m + 2 * R : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast h
    linarith
  have h2 : ∀ y ∈ Λ \ I,
      Real.log 2 ≤ Real.log (siteIns_q (Λ.filter fun x ↦ siteIns_lexLt x y) y K) :=
    fun y _ ↦ Real.log_le_log zero_lt_two (siteIns_two_le_q hK _ y)
  have hQ : ∀ y ∈ I,
      siteIns_phi R K ≤ Real.log (siteIns_q (Λ.filter fun x ↦ siteIns_lexLt x y) y K) := by
    intro y hy
    rw [← siteIns_log_Q_S hK hR]
    refine Real.log_le_log (siteIns_Q_pos K (siteIns_S_mono hK hR le_rfl).1)
      (siteIns_Q_le_q hK hR fun x hx ↦ ?_)
    obtain ⟨hxc, hx0⟩ := siteIns_mem_pred.1 hx
    refine Finset.mem_filter.2 ⟨?_, (siteIns_lexLt_add_self x y).2 hx0⟩
    rw [mem_cube_iff_abs_le] at hxc
    simp only [hI, hΛ, box, Fintype.mem_piFinset, Finset.mem_Ico] at hy ⊢
    intro d
    have h1 := abs_le.1 (hxc d)
    have h2 := hy d
    simp only [Pi.add_apply]
    omega
  have hs2 : ((Λ \ I).card : ℝ) * Real.log 2 ≤
      ∑ y ∈ Λ \ I, Real.log (siteIns_q (Λ.filter fun x ↦ siteIns_lexLt x y) y K) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum h2
  have hsQ : (I.card : ℝ) * siteIns_phi R K ≤
      ∑ y ∈ I, Real.log (siteIns_q (Λ.filter fun x ↦ siteIns_lexLt x y) y K) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hQ
  rw [siteIns_log_partitionFn_eq_sum hK, ← Finset.sum_sdiff hIΛ]
  rw [hcard] at hs2
  rw [hIcard] at hsQ
  push_cast at hs2 hsQ ⊢
  linarith

/-- **Lower enclosure.** For `K ≥ 0` and `R ≥ 1`, `φ_R ≤ ψ(K)`. -/
theorem siteIns_phi_le_isoPressure {K : ℝ} (hK : 0 ≤ K) {R : ℕ} (hR : 1 ≤ R) :
    siteIns_phi R K ≤ isoPressure K := by
  have hp : Tendsto (fun m : ℕ ↦
      Real.log (partitionFn (box fun _ ↦ m + 2 * R) (fun _ ↦ K) 0) /
        ((m + 2 * R : ℕ) : ℝ) ^ 3) atTop (𝓝 (isoPressure K)) :=
    (siteIns_tendsto_cube_pressure (fun _ ↦ K) 0).comp (tendsto_add_atTop_nat (2 * R))
  have h1 := tendsto_natCast_div_add_atTop (𝕜 := ℝ) ((2 * R : ℕ) : ℝ)
  have ha : Tendsto (fun m : ℕ ↦ Real.log 2 +
      ((m : ℝ) / (m + ((2 * R : ℕ) : ℝ))) ^ 3 * (siteIns_phi R K - Real.log 2)) atTop
      (𝓝 (Real.log 2 + 1 ^ 3 * (siteIns_phi R K - Real.log 2))) :=
    ((h1.pow 3).mul_const _).const_add _
  have e : Real.log 2 + 1 ^ 3 * (siteIns_phi R K - Real.log 2) = siteIns_phi R K := by ring
  rw [e] at ha
  refine le_of_tendsto_of_tendsto' ha hp fun m ↦ ?_
  have hpos : (0 : ℝ) < ((m + 2 * R : ℕ) : ℝ) := by
    have : 0 < m + 2 * R := by omega
    exact_mod_cast this
  rw [le_div_iff₀ (pow_pos hpos 3)]
  have hlow := siteIns_le_log_partitionFn_cube hK hR m
  have e2 : (Real.log 2 +
      ((m : ℝ) / (m + ((2 * R : ℕ) : ℝ))) ^ 3 * (siteIns_phi R K - Real.log 2)) *
        ((m + 2 * R : ℕ) : ℝ) ^ 3 =
      ((m + 2 * R : ℕ) : ℝ) ^ 3 * Real.log 2 +
        (m : ℝ) ^ 3 * (siteIns_phi R K - Real.log 2) := by
    have hne : (m : ℝ) + ((2 * R : ℕ) : ℝ) ≠ 0 := by
      have := hpos.ne'
      push_cast at this ⊢
      exact this
    push_cast
    field_simp
  rw [e2]
  exact hlow

/-- **Finite-radius enclosure (claim 3).** For `K ≥ 0` and `R ≥ 1`,
`φ_R ≤ ψ(K) ≤ φ_R + 3K/(R+1)`. -/
theorem siteIns_enclosure {K : ℝ} (hK : 0 ≤ K) (R : ℕ) (hR : 1 ≤ R) :
    siteIns_phi R K ≤ isoPressure K ∧ isoPressure K ≤ siteIns_phi R K + 3 * K / (R + 1) := by
  refine ⟨siteIns_phi_le_isoPressure hK hR, ?_⟩
  have h1 := siteIns_isoPressure_le_cube hK (R + 1) (Nat.le_add_left 1 R)
  have h2 := siteIns_log_partitionFn_cube_le hK hR
  have hpos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) ^ 3 := by positivity
  have h3 : Real.log (partitionFn (box fun _ ↦ R + 1) (fun _ ↦ K) 0) /
      ((R + 1 : ℕ) : ℝ) ^ 3 ≤ siteIns_phi R K := by
    rw [div_le_iff₀ hpos]
    linarith
  push_cast at h1 h3
  linarith

/-- For `K ≥ 0` and `R ≥ 1`, `φ_R ≤ log 2 + 3 log cosh K + log(1 + tanh² K · S)`. -/
theorem siteIns_phi_le_limit {K : ℝ} (hK : 0 ≤ K) {R : ℕ} (hR : 1 ≤ R) :
    siteIns_phi R K ≤ Real.log 2 + 3 * Real.log (Real.cosh K) +
      Real.log (1 + Real.tanh K ^ 2 * siteIns_Sinf K) := by
  have hS0 := (siteIns_S_mono hK hR le_rfl).1
  have hpos : (0 : ℝ) < 1 + Real.tanh K ^ 2 * siteIns_S R K :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hS0))
  have hle : 1 + Real.tanh K ^ 2 * siteIns_S R K ≤ 1 + Real.tanh K ^ 2 * siteIns_Sinf K := by
    linarith [mul_le_mul_of_nonneg_left (siteIns_S_le_Sinf hK hR) (sq_nonneg (Real.tanh K))]
  unfold siteIns_phi
  linarith [Real.log_le_log hpos hle]

/-- **The site-insertion identity (claim 2).** For every `K ≥ 0`,
`ψ(K) = log 2 + 3 log cosh K + log(1 + tanh² K · S(K))`. -/
theorem siteIns_identity {K : ℝ} (hK : 0 ≤ K) :
    isoPressure K =
      Real.log 2 + 3 * Real.log (Real.cosh K) +
        Real.log (1 + Real.tanh K ^ 2 * siteIns_Sinf K) := by
  obtain ⟨-, hS, -, hS0, -⟩ := siteIns_tendsto hK
  have hpos : (0 : ℝ) < 1 + Real.tanh K ^ 2 * siteIns_Sinf K :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hS0))
  refine le_antisymm ?_ ?_
  · -- `ψ ≤ φ_R + 3K/(R+1) ≤ φ_∞ + 3K/R`, then `R → ∞`
    have hlim : Tendsto (fun R : ℕ ↦ Real.log 2 + 3 * Real.log (Real.cosh K) +
        Real.log (1 + Real.tanh K ^ 2 * siteIns_Sinf K) + 3 * K / (R : ℝ)) atTop
        (𝓝 (Real.log 2 + 3 * Real.log (Real.cosh K) +
          Real.log (1 + Real.tanh K ^ 2 * siteIns_Sinf K) + 0)) :=
      (tendsto_const_div_atTop_nhds_zero_nat (3 * K)).const_add _
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun R hR ↦ ?_)
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    have h1 := (siteIns_enclosure hK R hR).2
    have h2 := siteIns_phi_le_limit hK hR
    have h3 : 3 * K / ((R : ℝ) + 1) ≤ 3 * K / (R : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hR0 (by linarith)
    linarith
  · -- `φ_R ≤ ψ` and `φ_R → φ_∞`
    have h1 : Tendsto (fun R : ℕ ↦ 1 + Real.tanh K ^ 2 * siteIns_S R K) atTop
        (𝓝 (1 + Real.tanh K ^ 2 * siteIns_Sinf K)) := (hS.const_mul _).const_add _
    have hφ : Tendsto (fun R : ℕ ↦ siteIns_phi R K) atTop
        (𝓝 (Real.log 2 + 3 * Real.log (Real.cosh K) +
          Real.log (1 + Real.tanh K ^ 2 * siteIns_Sinf K))) :=
      ((Real.continuousAt_log hpos.ne').tendsto.comp h1).const_add _
    exact le_of_tendsto hφ ((eventually_ge_atTop 1).mono fun R hR ↦
      siteIns_phi_le_isoPressure hK hR)

/-- **Every site factor is at most the limiting one.** For `K ≥ 0`, if every site of `Γ` lies
lexicographically below `y`, then `q(Γ, y) ≤ Q_∞ = 2 cosh³ K (1 + tanh² K · S)`. -/
theorem siteIns_q_le_Q_Sinf {K : ℝ} (hK : 0 ≤ K) {Γ : Finset Site} {y : Site}
    (h : ∀ x ∈ Γ, siteIns_lexLt x y) : siteIns_q Γ y K ≤ siteIns_Q K (siteIns_Sinf K) := by
  obtain ⟨R, hR1, hR⟩ := siteIns_exists_subset_pred (Γ.image (· - y)) fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact (siteIns_lexLt_sub_zero x y).2 (h x hx)
  exact (siteIns_q_le_Q hK hR1 fun x hx ↦ hR (Finset.mem_image_of_mem _ hx)).trans
    (siteIns_Q_mono K (siteIns_S_le_Sinf hK hR1))

/-- **Finite regions have pressure at most `ψ`.** For `K ≥ 0` and every finite region `Λ`,
`log Z_Λ(K) ≤ |Λ| ψ(K)`: every site factor of the telescope is at most `Q_∞ = e^{ψ}`. -/
theorem siteIns_log_partitionFn_le {K : ℝ} (hK : 0 ≤ K) (Λ : Finset Site) :
    Real.log (partitionFn Λ (fun _ ↦ K) 0) ≤ Λ.card * isoPressure K := by
  have hS0 := (siteIns_tendsto hK).2.2.2.1
  have hq : ∀ y ∈ Λ, Real.log (siteIns_q (Λ.filter fun x ↦ siteIns_lexLt x y) y K) ≤
      isoPressure K := by
    intro y _
    rw [siteIns_identity hK, ← siteIns_log_Q K hS0]
    exact Real.log_le_log (siteIns_q_pos hK _ y)
      (siteIns_q_le_Q_Sinf hK fun x hx ↦ (Finset.mem_filter.1 hx).2)
  rw [siteIns_log_partitionFn_eq_sum hK, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum hq

/-- **Cubes from below.** For `K ≥ 0` and `L ≥ 1`, `L⁻³ log Z_{[0,L)³}(K) ≤ ψ(K)`; with the
tiling bound, `0 ≤ ψ(K) - L⁻³ log Z_{[0,L)³}(K) ≤ 3K/L`. -/
theorem siteIns_cube_le_isoPressure {K : ℝ} (hK : 0 ≤ K) (L : ℕ) (hL : 1 ≤ L) :
    Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3 ≤ isoPressure K := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h := siteIns_log_partitionFn_le hK (box fun _ ↦ L)
  rw [siteIns_card_box_const] at h
  rw [div_le_iff₀ (pow_pos hL0 3)]
  push_cast at h
  linarith

/-- **Correlation enclosure (claim 3).** For `K > 0` and `R ≥ 1`,
`S_R ≤ S ≤ min(3, ((1 + v² S_R) e^{3K/(R+1)} - 1)/v²)`, `v = tanh K`. -/
theorem siteIns_S_enclosure {K : ℝ} (hK : 0 < K) (R : ℕ) (hR : 1 ≤ R) :
    siteIns_S R K ≤ siteIns_Sinf K ∧
      siteIns_Sinf K ≤ min 3 (((1 + Real.tanh K ^ 2 * siteIns_S R K) *
        Real.exp (3 * K / (R + 1)) - 1) / Real.tanh K ^ 2) := by
  have hK0 := hK.le
  obtain ⟨-, -, -, hS0, hS3⟩ := siteIns_tendsto hK0
  refine ⟨siteIns_S_le_Sinf hK0 hR, le_min hS3 ?_⟩
  have hv : 0 < Real.tanh K ^ 2 := by
    have ht : 0 < Real.tanh K := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 hK) (Real.cosh_pos K)
    positivity
  have hSR := (siteIns_S_mono hK0 hR le_rfl).1
  have hposR : 0 < 1 + Real.tanh K ^ 2 * siteIns_S R K :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hv.le hSR)
  have hposI : 0 < 1 + Real.tanh K ^ 2 * siteIns_Sinf K :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hv.le hS0)
  have henc := (siteIns_enclosure hK0 R hR).2
  rw [siteIns_identity hK0, siteIns_phi] at henc
  have hlog : Real.log (1 + Real.tanh K ^ 2 * siteIns_Sinf K) ≤
      Real.log (1 + Real.tanh K ^ 2 * siteIns_S R K) + 3 * K / (R + 1) := by linarith
  have hexp : 1 + Real.tanh K ^ 2 * siteIns_Sinf K ≤
      (1 + Real.tanh K ^ 2 * siteIns_S R K) * Real.exp (3 * K / (R + 1)) := by
    have h := Real.exp_le_exp.2 hlog
    rwa [Real.exp_add, Real.exp_log hposI, Real.exp_log hposR] at h
  rw [le_div_iff₀ hv]
  linarith

/-- **The marked-triple law (claim 4), in the limit.** For `K ≥ 0` and signs `s₁, s₂, s₃`, the
probabilities in `P_R` of the assignment `(σ_a, σ_b, σ_c) = (s₁, s₂, s₃)` converge to
`(1 + r₁₂ s₁s₂ + r₂₃ s₂s₃ + r₃₁ s₃s₁)/8` with the limiting pair correlations. -/
theorem siteIns_triple_law_limit {K : ℝ} (hK : 0 ≤ K) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Tendsto (fun R : ℕ ↦ gibbs (siteIns_pred R) (fun _ ↦ K) 0
        (fun S ↦ if ∀ i, spin S (siteIns_mark i) = s i then 1 else 0)) atTop
      (𝓝 ((1 + siteIns_pairLim K 0 1 * (s 0 * s 1) + siteIns_pairLim K 1 2 * (s 1 * s 2) +
        siteIns_pairLim K 2 0 * (s 2 * s 0)) / 8)) := by
  have h := ((((siteIns_tendsto_pairCorr hK 0 1).mul_const (s 0 * s 1)).const_add 1).add
    ((siteIns_tendsto_pairCorr hK 1 2).mul_const (s 1 * s 2))).add
    ((siteIns_tendsto_pairCorr hK 2 0).mul_const (s 2 * s 0))
  refine (h.div_const 8).congr' ((eventually_ge_atTop 1).mono fun R hR ↦ ?_)
  exact (siteIns_triple_law R hR K s hs).symm

/-- **Claim 4, the symmetric statistic in the limit.** For `K ≥ 0` the probabilities in `P_R`
that the three marked spins agree converge to `(1 + S)/4`, that is `S = 4 P(all equal) - 1`. -/
theorem siteIns_all_equal_limit {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun R : ℕ ↦ gibbs (siteIns_pred R) (fun _ ↦ K) 0
        (fun S ↦ if spin S (siteIns_mark 0) = spin S (siteIns_mark 1) ∧
          spin S (siteIns_mark 1) = spin S (siteIns_mark 2) then 1 else 0)) atTop
      (𝓝 ((1 + siteIns_Sinf K) / 4)) := by
  have h := (((siteIns_tendsto hK).2.1).const_add 1).div_const 4
  refine h.congr' ((eventually_ge_atTop 1).mono fun R hR ↦ ?_)
  exact (siteIns_all_equal R hR K).symm

end Ising3D
