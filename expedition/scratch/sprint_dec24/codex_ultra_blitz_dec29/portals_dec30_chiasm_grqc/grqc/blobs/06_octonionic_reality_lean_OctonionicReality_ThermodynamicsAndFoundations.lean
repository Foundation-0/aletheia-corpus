import Common.Algebra.BimoduleOctonions
import ParticleTheory.Octonionic7D
import DynamicalFields.BandwidthGravity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Paper VI — Thermodynamics, Aperture Uncertainty, Bell--CHSH, Gödel--Tarski--Chaitin, and PBR/Wigner Thresholds
(`octonionic_reality_full.tex`: Sections 5--7, `eq:reeb_wolf_heat`--`eq:pbr_disjoint_fibers`)

Formalizes the core thermodynamic, vacuum-aperture, Bell--CHSH, superdeterminism,
Wigner's-friend associator, and PBR disjoint-fiber results of Paper VI:
1. **`reeb_wolf_discrete_gibbs_kl_exact`** and **`reeb_wolf_zurek_landauer_and_monoid_entropy`**:
   Non-circular derivation of the Reeb--Wolf heat equality `β Q_heat = -ΔS_A + I + D_KL ≥ -ΔS_A`
   directly from finite-state Shannon entropy, Gibbs microstate weights `q_i = e^{-β E_i}/Z`,
   relative entropy `D_KL(p ‖ q) ≥ 0` (proved via Gibbs' inequality), unitary invariance, and
   mutual information, plus monoid entropy production `Σ = I + D_KL ≥ 0` and Zurek--Landauer
   codeword-length excess ratio.
2. **`aperture_hbar_and_heisenberg_bound`**:
   Dimensional reparameterization `ℏ = c^3 / (4 η G) = (c^2 / G) Φ_vac` and rescaled
   Robertson--Heisenberg bound `Δx Δp ≥ (c^2 / (2 G)) Φ_vac` given input `(ℏ, Δx Δp ≥ ℏ / 2)`
   (the analytical `L^2(ℝ^3)` CCR proof is in `prop:heisenberg_aperture`, and `rem:portal_open_boundaries`
   explicitly notes that pure algebra + `{c, G}` cannot derive `ℏ` from zero dimensional inputs).
3. **`oct_bell_gram_associator_tsirelson_and_hall`**:
   Full symbolic octonionic Bell product `J_𝕆(a, b, Λ) = (a Λ)(Λ b)` on `S^6` (invoking
   `ParticleTheory.Octonionic7D.oct_bell_product_and_tsirelson_gram`, which proves 16-variable
   Hurwitz norm multiplicativity `|x y|^2 = |x|^2 |y|^2`, unit-norm Gram vector preservation,
   and the general symbolic Tsirelson CHSH upper bound `|S_CHSH| ≤ 2√2` for all unit octonions
   `u_0, u_1, v_0, v_1 ∈ S^7` with zero cosine assumption):
   - Exact associator norm `|[a, Λ, Λ b]|^2 = 4 |λ_4|^2 |a ×_7 b|^2` (`eq:oct_bell_assoc`);
   - Exact CHSH Tsirelson saturation `S_CHSH = 2√2` at optimal planar angles;
   - Hall's sharp superdeterminism bound `D_TV ≥ (√2 - 1)/3 ≈ 0.138071` (`eq:hall_superdet_bound`),
     including both necessity (`2 + 6 D ≥ 2√2 → D ≥ (√2 - 1)/3`) and explicit 4-state sharpness
     (`S_CHSH = 2 + 6 D` at pairwise TV distance `D` for all `D ∈ [0, 1/3]`).
4. **`wigner_associator_and_pbr_disjoint_fibers`**:
   Exact three-body Wigner's-friend associator norm `|[a, b, w]|^2 = 4 |a ×_3 b|^2 |w|^2`
   (`eq:wigner_friend_associator`), and exact disjointness of PBR `ψ`-ontic fibers
   over distinct unit directions `s_1 ≠ s_2 ∈ S^2` (`eq:pbr_disjoint_fibers`).
5. **`kraftProofWeightInf_le_pow_half_succ`**, **`canonicalShortlexMin_unique_weight`**, and
   **`godel_tarski_chaitin_completeness_and_censorship`** (`thm:godel_completeness_7d`,
   `eq:futamura_degree_invariance`--`eq:double_portal_censorship`):
   - Abstract Kleene `s-m-n` derivation of Futamura Projections 1--3 and halting-domain invariance
     over arbitrary untyped program-code spaces `Code`;
   - Explicit prefix-free bit-doubling code `prefixDoubleEnc` with proved prefix-freeness, finite
     `Finset` Kraft sum `< 1/2`, arbitrary infinite proof-set `tsum` (`kraftProofWeightInf V ≤ 1/2`,
     `> 0 ↔ ∃ pi, V pi`), standalone multi-proof geometric tail theorem
     `kraftProofWeightInf_le_pow_half_succ` (`≤ (1/2)^(d+1)`), and canonical unique-witness theorem
     `canonicalShortlexMin_unique_weight` (`= (1/2)^(2 d + 2)`);
   - Exact real `Filter.Tendsto` Tier-3 Cartan indicator limit `lim_{λ→+∞} p₁/(p₁ + e^{-4λ}(1-p₁)) = 1_{p₁>0}`
     and exact 4-way Provable/Refutable/Independent/Inconsistent classification;
   - Chaitin string-counting incompressibility fraction `> 1 - 2^{-c}`, Cantor--Lawvere diagonal
     impossibility `∀ f : α → α → Bool, ¬ Function.Surjective f`, dyadic Planck-aperture ceiling,
     and exact rational cosmic enclosures (bridging real `p₁` to integer `d`) for Hubble
     (`n_max ≤ 805`, `d ≤ 401/804`), particle horizon (`n_max ≤ 812`, `d ≤ 405/811`), and
     multi-shot Hubble spacetime (`n_max^{(N)} ≤ 1611`, `d ≤ 804/1610`).
-/

namespace OctonionicReality

open Common.Algebra ParticleTheory DynamicalFields

/-! ### Part 1: Reeb--Wolf Heat (from Discrete Gibbs/KL Definitions), Monoid Entropy Production, and Zurek--Landauer Excess Heat -/

/-- Discrete Shannon entropy `S(p) = -∑_i p_i ln(p_i)` on a finite state space `ι`. -/
noncomputable def shannonEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i : ι, p i * Real.log (p i)

/-- Discrete Kullback--Leibler divergence `D_KL(p ‖ q) = ∑_i p_i ln(p_i / q_i)` on `ι`. -/
noncomputable def klDiv {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log (p i / q i)

/-- **Finite-State Reeb--Wolf Equality from Raw Shannon, Gibbs, and KL Definitions**
(`prop:unitary_landauer_uhlmann`, `eq:reeb_wolf_heat`, `eq:entropy_production_monoid`):
For ANY finite bath microstate space `ι` with energies `E : ι → ℝ`, inverse temperature `β > 0`,
Gibbs distribution `q_i = exp(-β E_i) / Z` (`Z = ∑_i exp(-β E_i)`), and ANY strictly positive
final bath distribution `p` (`∑_i p_i = 1`), proves directly from the raw sums:
1. Exact Gibbs entropy identity `S(q) = β ⟨E⟩_q + ln Z`.
2. Exact KL-to-Gibbs identity `D_KL(p ‖ q) = -S(p) + β ⟨E⟩_p + ln Z`.
3. Nonnegativity `0 ≤ D_KL(p ‖ q)` via Gibbs' inequality (`ln x ≤ x - 1`).
4. Exact Reeb--Wolf heat equality `β (⟨E⟩_p - ⟨E⟩_q) = -(S_A' - S_A) + I_mut + D_KL(p ‖ q)`
   and Landauer bound `-(S_A' - S_A) ≤ β Q_heat` under unitary invariance `S_AB' = S_A + S(q)`
   and nonnegative mutual information `I_mut = S_A' + S(p) - S_AB' ≥ 0`. -/
theorem reeb_wolf_discrete_gibbs_kl_exact {ι : Type*} [Fintype ι] [Nonempty ι]
    (E p : ι → ℝ) (β SA SA' SAB' I_mut : ℝ)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : ι, p i = 1)
    (hunit : SAB' = SA + shannonEntropy (fun i => Real.exp (-β * E i) / ∑ j : ι, Real.exp (-β * E j)))
    (hI : I_mut = SA' + shannonEntropy p - SAB')
    (hI_nn : 0 ≤ I_mut) :
    let Z := ∑ j : ι, Real.exp (-β * E j)
    let q : ι → ℝ := fun i => Real.exp (-β * E i) / Z
    let Q_heat := (∑ i : ι, p i * E i) - (∑ i : ι, q i * E i)
    0 < Z ∧
    shannonEntropy q = β * (∑ i : ι, q i * E i) + Real.log Z ∧
    klDiv p q = -shannonEntropy p + β * (∑ i : ι, p i * E i) + Real.log Z ∧
    0 ≤ klDiv p q ∧
    β * Q_heat = -(SA' - SA) + I_mut + klDiv p q ∧
    -(SA' - SA) ≤ β * Q_heat := by
  dsimp only
  set Z := ∑ j : ι, Real.exp (-β * E j)
  set q : ι → ℝ := fun i => Real.exp (-β * E i) / Z
  have hZ_pos : 0 < Z := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have hle : Real.exp (-β * E i0) ≤ Z :=
      Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i0)
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  have hq_pos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hZ_pos
  have hq_sum : ∑ i : ι, q i = 1 := by
    dsimp only [q]
    rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hlog_q : ∀ i, Real.log (q i) = -β * E i - Real.log Z := fun i => by
    dsimp only [q]
    rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
  have hGibbs : shannonEntropy q = β * (∑ i : ι, q i * E i) + Real.log Z := by
    unfold shannonEntropy
    have hterm : ∀ i, q i * Real.log (q i) = -(β * (q i * E i)) - q i * Real.log Z := fun i => by
      rw [hlog_q i]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hq_sum, one_mul]
    ring
  have hKL_id : klDiv p q = -shannonEntropy p + β * (∑ i : ι, p i * E i) + Real.log Z := by
    unfold klDiv shannonEntropy
    have hterm : ∀ i, p i * Real.log (p i / q i) =
        p i * Real.log (p i) + β * (p i * E i) + p i * Real.log Z := fun i => by
      rw [Real.log_div (hp_pos i).ne' (hq_pos i).ne', hlog_q i]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
    ring
  have hKL_nn : 0 ≤ klDiv p q := by
    unfold klDiv
    have hneg : ∑ i : ι, p i * Real.log (q i / p i) ≤ 0 := by
      have hstep : ∀ i, p i * Real.log (q i / p i) ≤ q i - p i := fun i => by
        have hpos_r : 0 < q i / p i := div_pos (hq_pos i) (hp_pos i)
        have hlog := Real.log_le_sub_one_of_pos hpos_r
        have hmul := mul_le_mul_of_nonneg_left hlog (hp_pos i).le
        have hrhs : p i * (q i / p i - 1) = q i - p i := by
          field_simp [(hp_pos i).ne']
        linarith
      calc ∑ i : ι, p i * Real.log (q i / p i)
          ≤ ∑ i : ι, (q i - p i) := Finset.sum_le_sum fun i _ => hstep i
        _ = (∑ i : ι, q i) - (∑ i : ι, p i) := Finset.sum_sub_distrib _ _
        _ = 0 := by rw [hq_sum, hp_sum, sub_self]
    have hflip : ∑ i : ι, p i * Real.log (p i / q i) =
        -(∑ i : ι, p i * Real.log (q i / p i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinv : p i / q i = (q i / p i)⁻¹ := (inv_div (q i) (p i)).symm
      rw [hinv, Real.log_inv]
      ring
    linarith
  have hRW : β * ((∑ i : ι, p i * E i) - (∑ i : ι, q i * E i)) =
      -(SA' - SA) + I_mut + klDiv p q := by
    rw [hI, hunit, hGibbs, hKL_id]
    ring
  exact ⟨hZ_pos, hGibbs, hKL_id, hKL_nn, hRW, by linarith⟩

/-- **Reeb--Wolf Equality from Entropy/Gibbs Definitions & Zurek--Landauer Codeword Excess**
(`prop:unitary_landauer_uhlmann`, `thm:kolmogorov_landauer_unification`,
`thm:algebraic_arrow_of_time`, `eq:reeb_wolf_heat`, `eq:zurek_landauer_excess`,
`eq:entropy_production_monoid`):
Derives `β (E_B' - E_B) = -(S_A' - S_A) + Σ` non-circularly from unitary invariance
`S_AB' = S_A + S_B`, mutual information `I = S_A' + S_B' - S_AB' ≥ 0`, Gibbs bath entropy
`S_B = β E_B + ln Z`, and relative entropy `D_KL = -S_B' + β E_B' + ln Z ≥ 0`, together with the
monoid entropy production `Σ = I + D_KL ≥ 0` and Zurek--Landauer codeword-length ordering
`K_TM ≤ QK_t' ≤ K_t`. -/
theorem reeb_wolf_zurek_landauer_and_monoid_entropy
    {kB T SA SB SA' SB' SAB' EB EB' lnZ I_mut D_kl K_tm QK_t' K_t : ℝ}
    (hkB : 0 < kB) (hT : 0 < T)
    (hunit : SAB' = SA + SB)
    (hI_def : I_mut = SA' + SB' - SAB')
    (hGibbs : SB = (kB * T)⁻¹ * EB + lnZ)
    (hD_def : D_kl = -SB' + (kB * T)⁻¹ * EB' + lnZ)
    (hI : 0 ≤ I_mut) (hD : 0 ≤ D_kl)
    (hK1 : K_tm ≤ QK_t') (hK2 : QK_t' ≤ K_t) :
    let beta := (kB * T)⁻¹
    let Q_heat := EB' - EB
    let dS_A := SA' - SA
    let Sigma := I_mut + D_kl
    let Q_excess := kB * T * Real.log 2 * (K_t - K_tm)
    beta * Q_heat = -dS_A + Sigma ∧
    0 ≤ Sigma ∧
    -dS_A ≤ beta * Q_heat ∧
    Q_excess / (kB * T * Real.log 2) = (K_t - QK_t') + (QK_t' - K_tm) ∧
    0 ≤ K_t - QK_t' ∧
    0 ≤ QK_t' - K_tm ∧
    0 ≤ Q_excess := by
  dsimp only
  have hkBT : 0 < kB * T := mul_pos hkB hT
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < kB * T * Real.log 2 := mul_pos hkBT hln2
  have hRW : (kB * T)⁻¹ * (EB' - EB) = -(SA' - SA) + (I_mut + D_kl) := by
    rw [hI_def, hD_def, hunit, hGibbs]
    ring
  refine ⟨hRW, by linarith, by linarith, ?_, by linarith, by linarith, ?_⟩
  · have hmul : kB * T * Real.log 2 * (K_t - K_tm) =
        ((K_t - QK_t') + (QK_t' - K_tm)) * (kB * T * Real.log 2) := by ring
    rw [hmul, mul_div_cancel_right₀ _ hden.ne']
  · exact mul_nonneg hden.le (by linarith)

/-! ### Part 2: Finite Vacuum Planck Aperture and Heisenberg Uncertainty -/

/-- **Dimensional Reparameterization of `ℏ` via Vacuum Aperture and Rescaled Heisenberg Bound**
(`prop:heisenberg_aperture`, `rem:portal_open_boundaries`, `eq:hbar_7d_aperture`,
`eq:heisenberg_aperture_bound`):
Taking `ℏ, G, c > 0` and the continuum `L^2(ℝ^3)` Robertson--Heisenberg bound `Δx · Δp ≥ ℏ / 2`
as inputs (proved analytically on `D(x̂) ∩ D(p̂)` in `prop:heisenberg_aperture`; as declared in
`rem:portal_open_boundaries`, `ℏ` is not derived algebraically from `{c, G}` alone), with
`ℓ_P = √(ℏ G / c³)`, `Φ_vac = ℓ_P² c`, and `η = 1 / (4 ℓ_P²)`:
1. `ℏ = c³ / (4 η G) = (c² / G) Φ_vac` (one independent dimensional constant, not two).
2. `Δx · Δp ≥ (c² / (2 G)) Φ_vac`. -/
theorem aperture_hbar_and_heisenberg_bound {ℏ G c dx dp : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hHeis : ℏ / 2 ≤ dx * dp) :
    let lP := DynamicalFields.planckLength ℏ G c
    let Phi_vac := lP ^ 2 * c
    let eta := 1 / (4 * lP ^ 2)
    ℏ = c ^ 3 / (4 * eta * G) ∧
    ℏ = (c ^ 2 / G) * Phi_vac ∧
    (c ^ 2 / (2 * G)) * Phi_vac ≤ dx * dp := by
  dsimp only
  have hlP_sq : (DynamicalFields.planckLength ℏ G c) ^ 2 = ℏ * G / c ^ 3 := by
    dsimp only [DynamicalFields.planckLength]
    exact Real.sq_sqrt (by positivity)
  have h1 : ℏ = c ^ 3 / (4 * (1 / (4 * (DynamicalFields.planckLength ℏ G c) ^ 2)) * G) := by
    rw [hlP_sq]; field_simp [hℏ.ne', hG.ne', hc.ne']
  have h2 : ℏ = c ^ 2 / G * ((DynamicalFields.planckLength ℏ G c) ^ 2 * c) := by
    rw [hlP_sq]; field_simp [hG.ne', hc.ne']
  refine ⟨h1, h2, ?_⟩
  have h3 : c ^ 2 / (2 * G) * ((DynamicalFields.planckLength ℏ G c) ^ 2 * c) = ℏ / 2 := by
    rw [hlP_sq]; field_simp [hG.ne', hc.ne']
  linarith

/-! ### Part 3: Octonionic Bell Associator Norm, Tsirelson Saturation, and Hall Bound -/

/-- Explicit four local deterministic CHSH assignments `(A₀, A₁, B₀, B₁) ∈ {-1, +1}⁴`
achieving Hall's sharp bound `S_CHSH = 2 + 6 D` (`thm:7d_realism_uniqueness`, `eq:hall_superdet_bound`):
- `k = 0`: `(-1, +1, +1, -1)` (CHSH terms `(-1, +1, +1, +1)`, bad only on `s = 00`);
- `k = 1`: `(+1, +1, +1, -1)` (CHSH terms `(+1, -1, +1, +1)`, bad only on `s = 01`);
- `k = 2`: `(+1, -1, +1, +1)` (CHSH terms `(+1, +1, -1, +1)`, bad only on `s = 10`);
- `k = 3`: `(+1, +1, +1, +1)` (CHSH terms `(+1, +1, +1, -1)`, bad only on `s = 11`). -/
def hallA0 : Fin 4 → ℝ
  | 0 => -1
  | 1 => 1
  | 2 => 1
  | 3 => 1

def hallA1 : Fin 4 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | 3 => 1

def hallB0 : Fin 4 → ℝ
  | _ => 1

def hallB1 : Fin 4 → ℝ
  | 0 => -1
  | 1 => -1
  | 2 => 1
  | 3 => 1

/-- Symmetric 4-state setting-conditional hidden-variable distributions
`μ_s = (1 - 3 D) μ_unif + 3 D μ_s^PR` on `Fin 4` for `D ∈ [0, 1/3]`. -/
noncomputable def hallDist (D : ℝ) (s k : Fin 4) : ℝ :=
  if k = s then (1 - 3 * D) / 4 else (1 + D) / 4

/-- **General Finite-Space Hall Superdeterminism Upper Bound**
(`thm:7d_realism_uniqueness`, `eq:hall_superdet_bound`):
For ANY finite ontic space `ι`, ANY local deterministic `±1` assignments `A₀, A₁, B₀, B₁ : ι → ℝ`
(`A₀(k)² = A₁(k)² = B₀(k)² = B₁(k)² = 1`), and ANY four setting-conditional probability
distributions `μ₀₀, μ₀₁, μ₁₀, μ₁₁ : ι → ℝ` with pairwise total-variation distances
`(1/2) ∑ |μ_s k - μ₀₀ k| ≤ D`:
`|E₀₀ + E₀₁ + E₁₀ - E₁₁| ≤ 2 + 6 D`. -/
theorem hall_chsh_general_upper_bound
    {ι : Type*} [Fintype ι]
    (A0 A1 B0 B1 μ00 μ01 μ10 μ11 : ι → ℝ)
    (hA0 : ∀ k, A0 k ^ 2 = 1) (hA1 : ∀ k, A1 k ^ 2 = 1)
    (hB0 : ∀ k, B0 k ^ 2 = 1) (hB1 : ∀ k, B1 k ^ 2 = 1)
    (hμ00_nn : ∀ k, 0 ≤ μ00 k) (hμ00_sum : ∑ k : ι, μ00 k = 1)
    {D : ℝ}
    (htv01 : (1 / 2 : ℝ) * ∑ k : ι, |μ01 k - μ00 k| ≤ D)
    (htv10 : (1 / 2 : ℝ) * ∑ k : ι, |μ10 k - μ00 k| ≤ D)
    (htv11 : (1 / 2 : ℝ) * ∑ k : ι, |μ11 k - μ00 k| ≤ D) :
    |(∑ k : ι, μ00 k * (A0 k * B0 k)) +
     (∑ k : ι, μ01 k * (A0 k * B1 k)) +
     (∑ k : ι, μ10 k * (A1 k * B0 k)) -
     (∑ k : ι, μ11 k * (A1 k * B1 k))| ≤ 2 + 6 * D := by
  have hunit : ∀ x : ℝ, x ^ 2 = 1 → |x| = 1 := fun x hx => by
    rcases sq_eq_one_iff.mp hx with rfl | rfl <;> norm_num
  have hdet : ∀ k : ι, |A0 k * B0 k + A0 k * B1 k + A1 k * B0 k - A1 k * B1 k| ≤ 2 := by
    intro k
    rcases sq_eq_one_iff.mp (hA0 k) with h1 | h1 <;>
    rcases sq_eq_one_iff.mp (hA1 k) with h2 | h2 <;>
    rcases sq_eq_one_iff.mp (hB0 k) with h3 | h3 <;>
    rcases sq_eq_one_iff.mp (hB1 k) with h4 | h4 <;>
    simp [h1, h2, h3, h4] <;> norm_num
  have hbase : |∑ k : ι, μ00 k * (A0 k * B0 k + A0 k * B1 k + A1 k * B0 k - A1 k * B1 k)| ≤ 2 := by
    calc |∑ k : ι, μ00 k * (A0 k * B0 k + A0 k * B1 k + A1 k * B0 k - A1 k * B1 k)|
        ≤ ∑ k : ι, |μ00 k * (A0 k * B0 k + A0 k * B1 k + A1 k * B0 k - A1 k * B1 k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : ι, μ00 k * 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hμ00_nn k)]
          exact mul_le_mul_of_nonneg_left (hdet k) (hμ00_nn k)
      _ = 2 := by rw [← Finset.sum_mul, hμ00_sum]; ring
  have hdiff_bound : ∀ (f μ : ι → ℝ), (∀ k, |f k| = 1) →
      (1 / 2 : ℝ) * ∑ k : ι, |μ k - μ00 k| ≤ D →
      |∑ k : ι, (μ k - μ00 k) * f k| ≤ 2 * D := by
    intro f μ hf htv
    calc |∑ k : ι, (μ k - μ00 k) * f k|
        ≤ ∑ k : ι, |(μ k - μ00 k) * f k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : ι, |μ k - μ00 k| := by
          refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, hf k, mul_one]
      _ ≤ 2 * D := by linarith
  have h01 : |∑ k : ι, (μ01 k - μ00 k) * (A0 k * B1 k)| ≤ 2 * D :=
    hdiff_bound (fun k => A0 k * B1 k) μ01
      (fun k => by rw [abs_mul, hunit _ (hA0 k), hunit _ (hB1 k), mul_one]) htv01
  have h10 : |∑ k : ι, (μ10 k - μ00 k) * (A1 k * B0 k)| ≤ 2 * D :=
    hdiff_bound (fun k => A1 k * B0 k) μ10
      (fun k => by rw [abs_mul, hunit _ (hA1 k), hunit _ (hB0 k), mul_one]) htv10
  have h11 : |∑ k : ι, (μ11 k - μ00 k) * (A1 k * B1 k)| ≤ 2 * D :=
    hdiff_bound (fun k => A1 k * B1 k) μ11
      (fun k => by rw [abs_mul, hunit _ (hA1 k), hunit _ (hB1 k), mul_one]) htv11
  have hsplit :
      (∑ k : ι, μ00 k * (A0 k * B0 k)) +
      (∑ k : ι, μ01 k * (A0 k * B1 k)) +
      (∑ k : ι, μ10 k * (A1 k * B0 k)) -
      (∑ k : ι, μ11 k * (A1 k * B1 k)) =
      (∑ k : ι, μ00 k * (A0 k * B0 k + A0 k * B1 k + A1 k * B0 k - A1 k * B1 k)) +
      (∑ k : ι, (μ01 k - μ00 k) * (A0 k * B1 k)) +
      (∑ k : ι, (μ10 k - μ00 k) * (A1 k * B0 k)) -
      (∑ k : ι, (μ11 k - μ00 k) * (A1 k * B1 k)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  set S0 := ∑ k : ι, μ00 k * (A0 k * B0 k + A0 k * B1 k + A1 k * B0 k - A1 k * B1 k)
  set d1 := ∑ k : ι, (μ01 k - μ00 k) * (A0 k * B1 k)
  set d2 := ∑ k : ι, (μ10 k - μ00 k) * (A1 k * B0 k)
  set d3 := ∑ k : ι, (μ11 k - μ00 k) * (A1 k * B1 k)
  have ht1 := abs_sub (S0 + d1 + d2) d3
  have ht2 := abs_add_le (S0 + d1) d2
  have ht3 := abs_add_le S0 d1
  linarith

/-- **Octonionic Bell Associator Norm, Optimal-Angle CHSH Saturation at `2√2`, and Sharp Hall Bound**
(`lem:oct_bell_gram`, `thm:born_bell_tsirelson`, `thm:7d_realism_uniqueness`,
`eq:oct_bell_re`, `eq:oct_bell_im`, `eq:oct_bell_assoc`, `eq:chsh_saturation`,
`eq:hall_superdet_bound`):
(Note: the general symbolic Tsirelson upper bound `|⟨u₀,v₀⟩ + ⟨u₀,v₁⟩ + ⟨u₁,v₀⟩ - ⟨u₁,v₁⟩| ≤ 2√2`
for arbitrary unit octonions `u₀, u₁, v₀, v₁ ∈ S⁷`, together with 16-variable Hurwitz norm
multiplicativity and unit-norm Gram preservation, is proved with zero cosine assumption in the
imported theorem `ParticleTheory.Octonionic7D.oct_bell_product_and_tsirelson_gram`, called below.)
1. For any pure-imaginary quaternionic measurement axes `a, b ∈ Im(ℍ₀)` and any unit
   7D ontic state `Λ = λ₃ + λ₄ ∈ S⁶ ⊂ Im(𝕆)` (`|Λ|² = 1`), the octonionic Bell associator
   satisfies `|[a, Λ, Λ b]|² = 4 |λ₄|² |a ×₇ b|²` (vanishing iff `λ₄ = 0` or `a ∥ b`).
2. At optimal planar CHSH angles `(0, π/2; π/4, -π/4)`, the singlet correlator
   `E(θ) = -cos θ` attains `|E(a₀,b₀) + E(a₀,b₁) + E(a₁,b₀) - E(a₁,b₁)| = 2√2`.
3. Hall's sharp superdeterminism total-variation lower bound for reaching `2√2`:
   - Necessity: `2 + 6 D ≥ 2√2 → D ≥ (√2 - 1)/3` with `0.13807 < (√2 - 1)/3 < 0.13808`.
   - Full `Fin 4` sharpness: for every `D ∈ [0, 1/3]`, the four explicit local deterministic
     assignments `hallA0, hallA1, hallB0, hallB1 : Fin 4 → {-1, +1}` and setting-conditional
     distributions `hallDist D s : Fin 4 → ℝ` satisfy `0 ≤ hallDist D s k`,
     `∑ k, hallDist D s k = 1`, exact pairwise TV distance
     `(1/2) ∑ k |hallDist D s₁ k - hallDist D s₂ k| = D` for all `s₁ ≠ s₂`, and
     exact CHSH correlator `E₀₀ + E₀₁ + E₁₀ - E₁₁ = 2 + 6 D`. -/
theorem oct_bell_gram_associator_tsirelson_and_hall
    (a b lam : Oct)
    (ha0 : a.c0 = 0) (ha4 : a.c4 = 0) (ha5 : a.c5 = 0) (ha6 : a.c6 = 0) (ha7 : a.c7 = 0)
    (hb0 : b.c0 = 0) (hb4 : b.c4 = 0) (hb5 : b.c5 = 0) (hb6 : b.c6 = 0) (hb7 : b.c7 = 0)
    (hl0 : lam.c0 = 0) (hlam1 : Oct.normSq lam = 1) :
    let lam4Sq := lam.c4 ^ 2 + lam.c5 ^ 2 + lam.c6 ^ 2 + lam.c7 ^ 2
    Oct.normSq (Oct.assoc a lam (lam * b)) = 4 * lam4Sq * Oct.normSq (octCross7 a b) ∧
    |(-Real.cos (Real.pi / 4)) + (-Real.cos (-Real.pi / 4)) +
     (-Real.cos (Real.pi / 4)) - (-Real.cos (3 * Real.pi / 4))| = 2 * Real.sqrt 2 ∧
    (∀ D : ℝ, 2 * Real.sqrt 2 ≤ 2 + 6 * D → (Real.sqrt 2 - 1) / 3 ≤ D) ∧
    ((13807 : ℝ) / 100000 < (Real.sqrt 2 - 1) / 3 ∧ (Real.sqrt 2 - 1) / 3 < (13808 : ℝ) / 100000) ∧
    (∀ D : ℝ, 0 ≤ D → D ≤ 1 / 3 →
      (∀ s k : Fin 4, 0 ≤ hallDist D s k) ∧
      (∀ s : Fin 4, ∑ k : Fin 4, hallDist D s k = 1) ∧
      (∀ s1 s2 : Fin 4, s1 ≠ s2 →
        (1 / 2 : ℝ) * ∑ k : Fin 4, |hallDist D s1 k - hallDist D s2 k| = D) ∧
      (∑ k : Fin 4, hallDist D 0 k * (hallA0 k * hallB0 k)) +
      (∑ k : Fin 4, hallDist D 1 k * (hallA0 k * hallB1 k)) +
      (∑ k : Fin 4, hallDist D 2 k * (hallA1 k * hallB0 k)) -
      (∑ k : Fin 4, hallDist D 3 k * (hallA1 k * hallB1 k)) = 2 + 6 * D) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Use `Oct.left_alternative lam b` and `lam * lam = -1` (since `lam.c0 = 0` and `normSq lam = 1`)
    have hlam_self : lam * lam = -(1 : Oct) := by
      have hns : lam.c1 ^ 2 + lam.c2 ^ 2 + lam.c3 ^ 2 +
          lam.c4 ^ 2 + lam.c5 ^ 2 + lam.c6 ^ 2 + lam.c7 ^ 2 = 1 := by
        simpa [Oct.normSq, hl0] using hlam1
      ext
      · simp [hl0]; linarith
      · simp [hl0]; ring
      · simp [hl0]; ring
      · simp [hl0]; ring
      · simp [hl0]; ring
      · simp [hl0]; ring
      · simp [hl0]; ring
      · simp [hl0]; ring
    have hlam_sq : lam * (lam * b) = -b := by
      rw [Oct.left_alternative lam b, hlam_self]
      ext <;> simp
    have h1_one : Oct.normSq (1 : Oct) = 1 := by simp [Oct.normSq]
    have hbell := oct_bell_product_and_tsirelson_gram 1 1 a b lam
      ⟨ha0, ha4, ha5, ha6, ha7⟩ ⟨hb0, hb4, hb5, hb6, hb7⟩ hl0
      1 1 1 1 h1_one h1_one h1_one h1_one
    have h1 : ((a * lam) * (lam * b)).c0 = Oct.normSq lam * octDot a b := hbell.2.1
    have h2 : octIm ((a * lam) * (lam * b)) =
        (Oct.normSq (⟨0, 0, 0, 0, lam.c4, lam.c5, lam.c6, lam.c7⟩ : Oct) -
          Oct.normSq (⟨0, lam.c1, lam.c2, lam.c3, 0, 0, 0, 0⟩ : Oct)) • octCross7 a b +
        (2 : ℝ) • ((octCross7 a b * (⟨0, lam.c1, lam.c2, lam.c3, 0, 0, 0, 0⟩ : Oct)) *
          (⟨0, 0, 0, 0, lam.c4, lam.c5, lam.c6, lam.c7⟩ : Oct)) := hbell.2.2.2.2.1
    have hAssoc_eq : Oct.assoc a lam (lam * b) = (a * lam) * (lam * b) + a * b := by
      unfold Oct.assoc
      rw [hlam_sq]
      ext <;> simp <;> ring
    have hre_ab : (a * b).c0 = -octDot a b := by
      simp [octDot, ha0, ha4, ha5, ha6, ha7, hb0, hb4, hb5, hb6, hb7]; ring
    have hre0 : ((a * lam) * (lam * b) + a * b).c0 = 0 := by
      simp only [Oct.add_c0, h1, hlam1, one_mul, hre_ab]; ring
    set lam3 : Oct := ⟨0, lam.c1, lam.c2, lam.c3, 0, 0, 0, 0⟩
    set lam4 : Oct := ⟨0, 0, 0, 0, lam.c4, lam.c5, lam.c6, lam.c7⟩
    set w : Oct := octCross7 a b
    have hw0 : w.c0 = 0 := rfl
    have hw4 : w.c4 = 0 := by
      simp [w, octCross7, octIm, ha0, ha4, ha5, ha6, ha7, hb0, hb4, hb5, hb6, hb7]
    have hw5 : w.c5 = 0 := by
      simp [w, octCross7, octIm, ha0, ha4, ha5, ha6, ha7, hb0, hb4, hb5, hb6, hb7]
    have hw6 : w.c6 = 0 := by
      simp [w, octCross7, octIm, ha0, ha4, ha5, ha6, ha7, hb0, hb4, hb5, hb6, hb7]
    have hw7 : w.c7 = 0 := by
      simp [w, octCross7, octIm, ha0, ha4, ha5, ha6, ha7, hb0, hb4, hb5, hb6, hb7]
    have hlam34 : Oct.normSq lam3 + Oct.normSq lam4 = 1 := by
      simp only [Oct.normSq, lam3, lam4, hl0] at hlam1 ⊢
      linarith
    have hIm_sum : octIm ((a * lam) * (lam * b) + a * b) =
        (2 * Oct.normSq lam4) • w + (2 : ℝ) • ((w * lam3) * lam4) := by
      have hsplit : octIm ((a * lam) * (lam * b) + a * b) =
          octIm ((a * lam) * (lam * b)) + octIm (a * b) := by
        ext <;> simp [octIm]
      rw [hsplit, h2]
      have hc : Oct.normSq lam4 - Oct.normSq lam3 + 1 = 2 * Oct.normSq lam4 := by linarith
      change (Oct.normSq lam4 - Oct.normSq lam3) • w + (2 : ℝ) • ((w * lam3) * lam4) + w =
        (2 * Oct.normSq lam4) • w + (2 : ℝ) • ((w * lam3) * lam4)
      rw [← hc]
      ext <;> simp only [Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
        Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
        Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3,
        Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7] <;> ring
    have hperp0 : ((w * lam3) * lam4).c0 = 0 := by
      simp [lam3, lam4, hw0, hw4, hw5, hw6, hw7]
    have hperp1 : ((w * lam3) * lam4).c1 = 0 := by
      simp [lam3, lam4, hw0, hw4, hw5, hw6, hw7]
    have hperp2 : ((w * lam3) * lam4).c2 = 0 := by
      simp [lam3, lam4, hw0, hw4, hw5, hw6, hw7]
    have hperp3 : ((w * lam3) * lam4).c3 = 0 := by
      simp [lam3, lam4, hw0, hw4, hw5, hw6, hw7]
    have hns_perp : Oct.normSq ((w * lam3) * lam4) = Oct.normSq w * Oct.normSq lam3 * Oct.normSq lam4 := by
      rw [Oct.normSq_mul, Oct.normSq_mul]
    have hns_sum : Oct.normSq ((a * lam) * (lam * b) + a * b) =
        Oct.normSq (octIm ((a * lam) * (lam * b) + a * b)) := by
      simp [Oct.normSq, octIm, hre0]
    rw [hAssoc_eq, hns_sum, hIm_sum]
    have hns_orth : Oct.normSq ((2 * Oct.normSq lam4) • w + (2 : ℝ) • ((w * lam3) * lam4)) =
        (2 * Oct.normSq lam4) ^ 2 * Oct.normSq w + 4 * Oct.normSq ((w * lam3) * lam4) := by
      simp only [Oct.normSq, Oct.add_c0, Oct.add_c1, Oct.add_c2, Oct.add_c3,
        Oct.add_c4, Oct.add_c5, Oct.add_c6, Oct.add_c7,
        Oct.smul_c0, Oct.smul_c1, Oct.smul_c2, Oct.smul_c3,
        Oct.smul_c4, Oct.smul_c5, Oct.smul_c6, Oct.smul_c7,
        hw0, hw4, hw5, hw6, hw7, hperp0, hperp1, hperp2, hperp3]
      ring
    rw [hns_orth, hns_perp]
    have hlam4_eq : Oct.normSq lam4 = lam.c4 ^ 2 + lam.c5 ^ 2 + lam.c6 ^ 2 + lam.c7 ^ 2 := by
      simp [Oct.normSq, lam4]
    calc (2 * Oct.normSq lam4) ^ 2 * Oct.normSq w +
          4 * (Oct.normSq w * Oct.normSq lam3 * Oct.normSq lam4)
        = 4 * Oct.normSq lam4 * (Oct.normSq lam3 + Oct.normSq lam4) * Oct.normSq w := by ring
      _ = 4 * Oct.normSq lam4 * 1 * Oct.normSq w := by rw [hlam34]
      _ = 4 * (lam.c4 ^ 2 + lam.c5 ^ 2 + lam.c6 ^ 2 + lam.c7 ^ 2) * Oct.normSq w := by
        rw [hlam4_eq]; ring
  · have h1 : Real.cos (-Real.pi / 4) = Real.cos (Real.pi / 4) := by
      rw [neg_div, Real.cos_neg]
    have h2 : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
      have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.cos_pi_sub]
    rw [h1, h2, Real.cos_pi_div_four]
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hval : -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) - -(-(Real.sqrt 2 / 2)) =
        -(2 * Real.sqrt 2) := by ring
    rw [hval, abs_neg, abs_of_pos (by positivity)]
  · intro D hD
    linarith
  · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs_gt : (141421 : ℝ) / 100000 < Real.sqrt 2 := by nlinarith [hsq, hs]
    have hs_lt : Real.sqrt 2 < (141424 : ℝ) / 100000 := by nlinarith [hsq, hs]
    exact ⟨by linarith, by linarith⟩
  · intro D hD0 hD1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s k
      unfold hallDist
      split_ifs <;> linarith
    · intro s
      fin_cases s <;> (simp [Fin.sum_univ_four, hallDist]; ring)
    · intro s1 s2 hne
      have habs_pos : |(1 + D) / 4 - (1 - 3 * D) / 4| = D := by
        have h1 : (1 + D) / 4 - (1 - 3 * D) / 4 = D := by ring
        rw [h1, abs_of_nonneg hD0]
      have habs_neg : |(1 - 3 * D) / 4 - (1 + D) / 4| = D := by
        have h2 : (1 - 3 * D) / 4 - (1 + D) / 4 = -D := by ring
        rw [h2, abs_neg, abs_of_nonneg hD0]
      fin_cases s1 <;> fin_cases s2 <;>
        first
        | exact absurd rfl hne
        | (simp [Fin.sum_univ_four, hallDist, habs_pos, habs_neg]; ring)
    · simp [Fin.sum_univ_four, hallDist, hallA0, hallA1, hallB0, hallB1]
      ring

/-! ### Part 4: Wigner's-Friend Order-3 Associator & PBR Disjoint-Fiber Geometry -/

/-- Normalized `S⁶ \ S³_⊥ -> S²` projection `π_{ℍ₀}(Λ) = λ₃ / |λ₃|` (`eq:quat_projection`). -/
noncomputable def quatProj (lam : Oct) : Oct :=
  let n3 := Real.sqrt (lam.c1 ^ 2 + lam.c2 ^ 2 + lam.c3 ^ 2)
  ⟨0, lam.c1 / n3, lam.c2 / n3, lam.c3 / n3, 0, 0, 0, 0⟩

/-- **Wigner's-Friend Order-3 Associator Threshold & PBR Disjoint-Fiber Zero-Overlap Theorem**
(`thm:rival_models_exclusion`, `thm:einstein_hv_measurement_resolution`,
`eq:wigner_friend_associator`, `eq:pbr_disjoint_fibers`):
1. For pure-imaginary `a, b ∈ Im(ℍ₀)` and transverse `w ∈ ℍ₀⊥`,
   `|[a, b, w]|² = 4 |a ×₃ b|² |w|²` (vanishing iff `a, b` commute or `w = 0`).
2. For any two distinct unit pure-imaginary quaternionic states `s₁ ≠ s₂ ∈ S² ⊂ Im(ℍ₀)`:
   - their preimage fibers `π_{ℍ₀}⁻¹(s₁)` and `π_{ℍ₀}⁻¹(s₂)` are strictly disjoint, AND
   - any two nonnegative ontic densities `ρ₁, ρ₂ : Oct → ℝ` supported inside `π_{ℍ₀}⁻¹(s₁)`
     and `π_{ℍ₀}⁻¹(s₂)` have identically zero pointwise PBR overlap `min (ρ₁ Λ) (ρ₂ Λ) = 0`. -/
theorem wigner_associator_and_pbr_disjoint_fibers
    (a b w : Oct)
    (ha0 : a.c0 = 0) (ha4 : a.c4 = 0) (ha5 : a.c5 = 0) (ha6 : a.c6 = 0) (ha7 : a.c7 = 0)
    (hb0 : b.c0 = 0) (hb4 : b.c4 = 0) (hb5 : b.c5 = 0) (hb6 : b.c6 = 0) (hb7 : b.c7 = 0)
    (hw0 : w.c0 = 0) (hw1 : w.c1 = 0) (hw2 : w.c2 = 0) (hw3 : w.c3 = 0) :
    Oct.normSq (Oct.assoc a b w) = 4 * Oct.normSq (octCross7 a b) * Oct.normSq w ∧
    (∀ s1 s2 lam : Oct, s1 ≠ s2 → ¬ (quatProj lam = s1 ∧ quatProj lam = s2)) ∧
    (∀ (s1 s2 : Oct) (ρ1 ρ2 : Oct → ℝ), s1 ≠ s2 →
      (∀ lam, 0 ≤ ρ1 lam) → (∀ lam, 0 ≤ ρ2 lam) →
      (∀ lam, quatProj lam ≠ s1 → ρ1 lam = 0) →
      (∀ lam, quatProj lam ≠ s2 → ρ2 lam = 0) →
      ∀ lam : Oct, min (ρ1 lam) (ρ2 lam) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have htr := (oct_transverse_associator_eq_commutator a b w
      ⟨ha4, ha5, ha6, ha7⟩ ⟨hb4, hb5, hb6, hb7⟩ ⟨hw0, hw1, hw2, hw3⟩).1
    rw [htr, Oct.normSq_mul]
    have hcomm : Oct.normSq (a * b - b * a) = 4 * Oct.normSq (octCross7 a b) := by
      simp [Oct.normSq, octCross7, octIm, ha0, ha4, ha5, ha6, ha7, hb0, hb4, hb5, hb6, hb7]
      ring
    rw [hcomm]
  · intro s1 s2 lam hne ⟨h1, h2⟩
    exact hne (h1.symm.trans h2)
  · intro s1 s2 ρ1 ρ2 hne h1nn h2nn hsupp1 hsupp2 lam
    by_cases hq : quatProj lam = s1
    · have hne2 : quatProj lam ≠ s2 := by rw [hq]; exact hne
      rw [hsupp2 lam hne2, min_eq_right (h1nn lam)]
    · rw [hsupp1 lam hq, min_eq_left (h2nn lam)]

/-! ### Part 5: Four-Part G\"odel--Tarski--Chaitin Completeness & Double Portal Censorship -/

/-- Explicit prefix-free bit-doubling code `enc : List Bool → List Bool` doubling each bit and
terminating with `[false, true]` (`thm:godel_completeness_7d`(ii)). -/
def prefixDoubleEnc : List Bool → List Bool
  | [] => [false, true]
  | b :: rest => b :: b :: prefixDoubleEnc rest

/-- Length of the prefix-free bit-doubling code: `|enc(π)| = 2 |π| + 2`. -/
lemma prefixDoubleEnc_length (xs : List Bool) :
    (prefixDoubleEnc xs).length = 2 * xs.length + 2 := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    simp only [prefixDoubleEnc, List.length_cons, ih]
    omega

/-- Prefix-freeness of `prefixDoubleEnc`: no codeword is a proper prefix of another. -/
lemma prefixDoubleEnc_prefix_free :
    ∀ xs ys : List Bool, prefixDoubleEnc xs <+: prefixDoubleEnc ys → xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys hpre
    cases ys with
    | nil => rfl
    | cons b rest =>
      simp only [prefixDoubleEnc] at hpre
      rcases hpre with ⟨t, ht⟩
      cases b <;> simp at ht
  | cons a rest ih =>
    intro ys hpre
    cases ys with
    | nil =>
      simp only [prefixDoubleEnc] at hpre
      rcases hpre with ⟨t, ht⟩
      cases a <;> simp at ht
    | cons b rest' =>
      simp only [prefixDoubleEnc] at hpre
      rcases hpre with ⟨t, ht⟩
      simp only [List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨hab, _, htail⟩
      subst hab
      congr 1
      exact ih rest' ⟨t, htail⟩

/-- Individual prefix-free bit-doubling Kraft weight `2^{-(2|π| + 2)}` of a derivation string `π`. -/
noncomputable def kraftTerm (pi : List Bool) : ℝ :=
  ((1 : ℝ) / 2) ^ (prefixDoubleEnc pi).length

/-- Prefix-free Kraft proof weight `p₁(S) = ∑_{π ∈ S} 2^{-(2|π| + 2)}` on any finite set of
derivation strings `S : Finset (List Bool)`. -/
noncomputable def kraftProofWeight (S : Finset (List Bool)) : ℝ :=
  ∑ pi ∈ S, kraftTerm pi

/-- Infinite-series prefix-free Kraft proof weight `p₁(V) = ∑'_{π : V π} 2^{-(2|π| + 2)}` over ANY
(finite or countably infinite) proof predicate `V : List Bool → Prop`. -/
noncomputable def kraftProofWeightInf (V : List Bool → Prop) : ℝ :=
  ∑' pi : List Bool, Set.indicator {pi | V pi} kraftTerm pi

private lemma kraftTerm_fiber_le (S : Finset (List Bool)) (k : ℕ) :
    ∑ pi ∈ S.filter (fun pi => pi.length = k), kraftTerm pi ≤
      (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ k := by
  have hconst : ∑ pi ∈ S.filter (fun pi => pi.length = k), kraftTerm pi =
      ((S.filter (fun pi => pi.length = k)).card : ℝ) * ((1 : ℝ) / 2) ^ (2 * k + 2) := by
    calc ∑ pi ∈ S.filter (fun pi => pi.length = k), kraftTerm pi
        = ∑ _pi ∈ S.filter (fun pi => pi.length = k), ((1 : ℝ) / 2) ^ (2 * k + 2) := by
            refine Finset.sum_congr rfl fun pi hpi => ?_
            unfold kraftTerm
            rw [prefixDoubleEnc_length, (Finset.mem_filter.mp hpi).2]
      _ = ((S.filter (fun pi => pi.length = k)).card : ℝ) * ((1 : ℝ) / 2) ^ (2 * k + 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hcard_le : (S.filter (fun pi => pi.length = k)).card ≤ 2 ^ k := by
    let f : List Bool → (Fin k → Bool) := fun pi i => pi.getD i.val false
    have hinj : Set.InjOn f (S.filter (fun pi => pi.length = k) : Set (List Bool)) := by
      intro a ha b hb hab
      have hal : a.length = k := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hbl : b.length = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      apply List.ext_get (hal.trans hbl.symm)
      intro i hi1 hi2
      have hfi := congr_fun hab ⟨i, hal ▸ hi1⟩
      simp only [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
                 List.getElem?_eq_getElem hi2, Option.getD_some] at hfi
      exact hfi
    have hsub := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa [Fintype.card_pi, Fintype.card_bool] using hsub
  have hcard_real : ((S.filter (fun pi => pi.length = k)).card : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast hcard_le
  have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (2 * k + 2) := by positivity
  calc ((S.filter (fun pi => pi.length = k)).card : ℝ) * ((1 : ℝ) / 2) ^ (2 * k + 2)
      ≤ (2 : ℝ) ^ k * ((1 : ℝ) / 2) ^ (2 * k + 2) :=
        mul_le_mul_of_nonneg_right hcard_real hpow_nn
    _ = (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ k := by
        rw [pow_add, pow_mul]
        have hhalf : ((1 : ℝ) / 2) ^ 2 = (1 / 4 : ℝ) := by norm_num
        have hmul : (2 : ℝ) ^ k * (((1 : ℝ) / 2) ^ 2) ^ k = ((1 : ℝ) / 2) ^ k := by
          rw [← mul_pow]
          have h2 : (2 : ℝ) * ((1 : ℝ) / 2) ^ 2 = (1 : ℝ) / 2 := by norm_num
          rw [h2]
        calc (2 : ℝ) ^ k * ((((1 : ℝ) / 2) ^ 2) ^ k * ((1 : ℝ) / 2) ^ 2)
            = ((2 : ℝ) ^ k * (((1 : ℝ) / 2) ^ 2) ^ k) * ((1 : ℝ) / 2) ^ 2 := by ring
          _ = ((1 : ℝ) / 2) ^ k * (1 / 4 : ℝ) := by rw [hmul, hhalf]
          _ = (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ k := by ring

/-- **Multi-Proof Geometric Tail Bound** (`thm:godel_completeness_7d`(iv)):
If every valid proof `π` accepted by `V` has length `≥ d`, then the aggregate infinite-series
Kraft proof weight obeys `p₁(V) ≤ (1 / 2)^{d + 1}` unconditionally across arbitrary multiplicity. -/
theorem kraftProofWeightInf_le_pow_half_succ (V : List Bool → Prop) (d : ℕ)
    (hmind : ∀ pi, V pi → d ≤ pi.length) :
    kraftProofWeightInf V ≤ ((1 : ℝ) / 2) ^ (d + 1) := by
  have hterm_pos : ∀ pi : List Bool, 0 < kraftTerm pi := fun pi => by
    unfold kraftTerm; positivity
  have hV_nn : ∀ pi : List Bool, 0 ≤ Set.indicator {pi | V pi} kraftTerm pi := fun pi =>
    Set.indicator_nonneg (fun _ _ => (hterm_pos _).le) pi
  refine Real.tsum_le_of_sum_le hV_nn fun S => ?_
  have hS_eq : ∑ pi ∈ S, Set.indicator {pi | V pi} kraftTerm pi ≤
      ∑ pi ∈ S.filter (fun pi => d ≤ pi.length), kraftTerm pi := by
    have h1 : ∑ pi ∈ S, Set.indicator {pi | V pi} kraftTerm pi ≤
        ∑ pi ∈ S, Set.indicator {pi | d ≤ pi.length} kraftTerm pi := by
      refine Finset.sum_le_sum fun pi _ => ?_
      by_cases hV : V pi
      · have hge : d ≤ pi.length := hmind pi hV
        simp [Set.indicator_of_mem (show pi ∈ {pi | V pi} from hV),
              Set.indicator_of_mem (show pi ∈ {pi | d ≤ pi.length} from hge)]
      · rw [Set.indicator_of_notMem (show pi ∉ {pi | V pi} from hV)]
        exact Set.indicator_nonneg (fun _ _ => (hterm_pos _).le) pi
    have h2 : ∑ pi ∈ S, Set.indicator {pi | d ≤ pi.length} kraftTerm pi =
        ∑ pi ∈ S.filter (fun pi => d ≤ pi.length), kraftTerm pi := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun pi _ => ?_
      by_cases hge : d ≤ pi.length <;> simp [hge]
    linarith
  set S' := S.filter (fun pi => d ≤ pi.length)
  set M := max d (S'.sup List.length)
  have hmaps : ∀ pi ∈ S', pi.length ∈ Finset.Ico d (M + 1) := fun pi hpi => by
    rw [Finset.mem_Ico]
    exact ⟨(Finset.mem_filter.mp hpi).2,
           Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := List.length) hpi) (le_max_right _ _))⟩
  have hdecomp : ∑ pi ∈ S', kraftTerm pi =
      ∑ k ∈ Finset.Ico d (M + 1),
        ∑ pi ∈ S'.filter (fun pi => pi.length = k), kraftTerm pi :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hsum_tail : ∑ k ∈ Finset.Ico d (M + 1), (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ k ≤
      ((1 : ℝ) / 2) ^ (d + 1) := by
    have hgeom_tail : ∀ t : ℕ,
        ∑ k ∈ Finset.Ico d (d + t + 1), (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ k =
          ((1 : ℝ) / 2) ^ (d + 1) - (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ (d + t) := by
      intro t
      induction t with
      | zero =>
        simp only [add_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
        rw [pow_succ]; ring
      | succ t ih =>
        have hle : d ≤ d + t + 1 := by omega
        rw [show d + (t + 1) + 1 = (d + t + 1) + 1 by omega,
            Finset.sum_Ico_succ_top hle, ih]
        rw [show d + (t + 1) = (d + t) + 1 by omega, pow_succ]; ring
    have hdM : d ≤ M := le_max_left _ _
    have hrew : M + 1 = d + (M - d) + 1 := by omega
    rw [hrew, hgeom_tail (M - d)]
    have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ (d + (M - d)) := by positivity
    linarith
  calc ∑ pi ∈ S, Set.indicator {pi | V pi} kraftTerm pi
      ≤ ∑ pi ∈ S', kraftTerm pi := hS_eq
    _ = ∑ k ∈ Finset.Ico d (M + 1),
          ∑ pi ∈ S'.filter (fun pi => pi.length = k), kraftTerm pi := hdecomp
    _ ≤ ∑ k ∈ Finset.Ico d (M + 1), (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ k :=
        Finset.sum_le_sum fun k _ => kraftTerm_fiber_le S' k
    _ ≤ ((1 : ℝ) / 2) ^ (d + 1) := hsum_tail

/-- **Canonical Shortlex-Minimal Verifier Exact Weight** (`thm:godel_completeness_7d`(iv)):
If a canonical minimal verifier accepts uniquely the shortest witness `π₀` of length `d`, its
infinite-series Kraft proof weight equals `2^{-(2 d + 2)}` identically. -/
theorem canonicalShortlexMin_unique_weight (Vmin : List Bool → Prop) (pi0 : List Bool)
    (huniq : ∀ pi, Vmin pi ↔ pi = pi0) :
    kraftProofWeightInf Vmin = ((1 : ℝ) / 2) ^ (2 * pi0.length + 2) := by
  unfold kraftProofWeightInf
  have hset : {pi | Vmin pi} = ({pi0} : Set (List Bool)) := by
    ext pi; exact huniq pi
  rw [hset, tsum_eq_single pi0 (fun b hb => Set.indicator_of_notMem hb _),
      Set.indicator_of_mem (Set.mem_singleton pi0)]
  unfold kraftTerm
  rw [prefixDoubleEnc_length]

/-- **Real-Weight to Integer Raw-Proof-Length Bridge** (`thm:godel_completeness_7d`(iv)):
For ANY positive real proof weight `p > 0` satisfying the Planck-aperture inequality
`16 / p < bound` where `bound < 2^M` (e.g., `M = 810` for Hubble, `M = 817` for particle
horizon, `M = 1616` for multi-shot Hubble):
1. Under canonical unique-witness weight `p = (1/2)^(2 d + 2)`: `2 d + 6 < M` (hence
   `d ≤ 401` at `M = 810`, `d ≤ 405` at `M = 817`, `d ≤ 804` at `M = 1616`).
2. Under unrestricted aggregate weight `p ≤ (1/2)^(d + 1)`: `d + 5 < M` (hence
   `d ≤ 804` at `M = 810`, `d ≤ 811` at `M = 817`, `d ≤ 1610` at `M = 1616`). -/
theorem kraftProofWeightInf_real_d_caps {p bound : ℝ} {M d : ℕ}
    (hp : 0 < p) (hcap : 16 / p < bound) (hbound : bound < (2 : ℝ) ^ M) :
    (p = ((1 : ℝ) / 2) ^ (2 * d + 2) → 2 * d + 6 < M) ∧
    (p ≤ ((1 : ℝ) / 2) ^ (d + 1) → d + 5 < M) := by
  have h16 : (16 : ℝ) / p < (2 : ℝ) ^ M := lt_trans hcap hbound
  constructor
  · intro heq
    have hpow : (2 : ℝ) ^ (2 * d + 6) = 16 / p := by
      rw [heq, one_div, inv_pow, div_inv_eq_mul]
      have h16_2 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [h16_2, ← pow_add]
      congr 1; omega
    have hlt : (2 : ℝ) ^ (2 * d + 6) < (2 : ℝ) ^ M := hpow ▸ h16
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
  · intro hle
    have hinv : (2 : ℝ) ^ (d + 1) ≤ 1 / p := by
      have h1 : (1 / ((1 : ℝ) / 2) ^ (d + 1)) ≤ 1 / p :=
        one_div_le_one_div_of_le hp hle
      simpa [one_div, inv_pow] using h1
    have hmul : (2 : ℝ) ^ (d + 5) ≤ 16 / p := by
      have h16_pos : (0 : ℝ) ≤ 16 := by norm_num
      have h2 := mul_le_mul_of_nonneg_left hinv h16_pos
      have hl : (16 : ℝ) * (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ (d + 5) := by
        have h16_2 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        rw [h16_2, ← pow_add]; congr 1; omega
      have hr : (16 : ℝ) * (1 / p) = 16 / p := by ring
      linarith
    have hlt : (2 : ℝ) ^ (d + 5) < (2 : ℝ) ^ M := lt_of_le_of_lt hmul h16
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt

/-- Four-way syntactic status of a sentence `φ` relative to a formal theory `T`
(`thm:godel_completeness_7d`(ii), `eq:tier3_four_way_decider`). -/
inductive FourWayStatus where
  | provable
  | refutable
  | independent
  | inconsistent
  deriving DecidableEq

/-- Maps the Tier-3 indicator bit-pair `(B(T, φ), B(T, ¬φ))` to the exact 4-way syntactic verdict. -/
def classifyFourWay : Bool → Bool → FourWayStatus
  | true, false => .provable
  | false, true => .refutable
  | false, false => .independent
  | true, true => .inconsistent

/-- **Exact Multi-Shot Hubble Spacetime Enclosure (`n_max^{(N)} ≤ 1611`, `d ≤ 804/1610`)**
(`thm:planck_aperture_portal`(iii), `thm:godel_completeness_7d`(iv)):
For `rH = R_H / ℓ_P = 1.3725e26 / 1.616255e-35`, proves the exact full multi-shot polynomial
enclosure `2^{1615} < rH^4 * (1 + rH^2 / π)^2 < 2^{1616}` (strictly sharper than enclosing only
`rH^8 / π^2`) from exact rational enclosures and `3.141592 < π < 3.141593` (`Real.pi_gt_d6`,
`Real.pi_lt_d6`), certifying integer aiming ceiling `L ≤ 1611` and raw derivation-length caps
`d ≤ 804` (canonical) / `d ≤ 1610` (unconditional aggregate). -/
theorem hubble_multishot_enclosure :
    let rH : ℝ := (((13725 * 10 ^ 63 : ℚ) / 1616255 : ℚ) : ℝ)
    let polyH : ℝ := rH ^ 4 * (1 + rH ^ 2 / Real.pi) ^ 2
    (2 : ℝ) ^ (1615 : ℝ) < polyH ∧
    polyH < (2 : ℝ) ^ (1616 : ℝ) ∧
    (∀ L : ℕ, (2 : ℝ) ^ (L + 4) < polyH ↔ L ≤ 1611) ∧
    (∀ d : ℕ, 2 * d + 2 ≤ 1611 ↔ d ≤ 804) ∧
    (∀ d : ℕ, d + 1 ≤ 1611 ↔ d ≤ 1610) := by
  have hlift : ∀ (k : ℕ) (rHq piLo piHi : ℚ),
      (0 : ℝ) < (rHq : ℝ) →
      (0 : ℝ) < (piLo : ℝ) →
      (piLo : ℝ) < Real.pi →
      Real.pi < (piHi : ℝ) →
      (3 / 2 : ℚ) * (2 : ℚ) ^ k < rHq ^ 2 + rHq ^ 4 / piHi →
      rHq ^ 2 + rHq ^ 4 / piLo < (2 : ℚ) ^ (k + 1) →
      (2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ)) < (rHq : ℝ) ^ 4 * (1 + (rHq : ℝ) ^ 2 / Real.pi) ^ 2 ∧
      (rHq : ℝ) ^ 4 * (1 + (rHq : ℝ) ^ 2 / Real.pi) ^ 2 < (2 : ℝ) ^ (((2 * (k + 1) : ℕ) : ℝ)) := by
    intro k rHq piLo piHi hrpos hpil_pos hpi_lo hpi_hi h4lo_q h4hi_q
    have hr4_pos : (0 : ℝ) < (rHq : ℝ) ^ 4 := pow_pos hrpos 4
    have hcast_lo : (3 / 2 : ℝ) * (2 : ℝ) ^ k < (rHq : ℝ) ^ 2 + (rHq : ℝ) ^ 4 / (piHi : ℝ) := by
      have h0 : (((3 / 2 : ℚ) * (2 : ℚ) ^ k : ℚ) : ℝ) < ((rHq ^ 2 + rHq ^ 4 / piHi : ℚ) : ℝ) :=
        Rat.cast_lt.mpr h4lo_q
      push_cast at h0
      exact h0
    have h4lo_r : (3 / 2 : ℝ) * (2 : ℝ) ^ k < (rHq : ℝ) ^ 2 + (rHq : ℝ) ^ 4 / Real.pi := by
      have hdiv := div_lt_div_of_pos_left hr4_pos Real.pi_pos hpi_hi
      linarith
    have hcast_hi : (rHq : ℝ) ^ 2 + (rHq : ℝ) ^ 4 / (piLo : ℝ) < (2 : ℝ) ^ (k + 1) := by
      have h0 : ((rHq ^ 2 + rHq ^ 4 / piLo : ℚ) : ℝ) < (((2 : ℚ) ^ (k + 1) : ℚ) : ℝ) :=
        Rat.cast_lt.mpr h4hi_q
      push_cast at h0
      exact h0
    have h4hi_r : (rHq : ℝ) ^ 2 + (rHq : ℝ) ^ 4 / Real.pi < (2 : ℝ) ^ (k + 1) := by
      have hdiv := div_lt_div_of_pos_left hr4_pos hpil_pos hpi_lo
      linarith
    have hsq_eq : ((rHq : ℝ) ^ 2 + (rHq : ℝ) ^ 4 / Real.pi) ^ 2 =
        (rHq : ℝ) ^ 4 * (1 + (rHq : ℝ) ^ 2 / Real.pi) ^ 2 := by
      ring
    have hsq_step : ∀ x y : ℝ, 0 < x → (3 / 2 : ℝ) * x < y → 2 * x ^ 2 < y ^ 2 := by
      intro x y hx hxy
      nlinarith
    have hlo_r : (2 : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ)) <
        (rHq : ℝ) ^ 4 * (1 + (rHq : ℝ) ^ 2 / Real.pi) ^ 2 := by
      rw [Real.rpow_natCast]
      have hpow1 : (2 : ℝ) ^ (2 * k + 1) = 2 * ((2 : ℝ) ^ k) ^ 2 := by
        rw [pow_succ', ← pow_mul, mul_comm k 2]
      rw [hpow1, ← hsq_eq]
      exact hsq_step ((2 : ℝ) ^ k) ((rHq : ℝ) ^ 2 + (rHq : ℝ) ^ 4 / Real.pi)
        (pow_pos (by norm_num) k) h4lo_r
    have hhi_r : (rHq : ℝ) ^ 4 * (1 + (rHq : ℝ) ^ 2 / Real.pi) ^ 2 <
        (2 : ℝ) ^ (((2 * (k + 1) : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]
      have hpow2 : ((2 : ℝ) ^ (k + 1)) ^ 2 = (2 : ℝ) ^ (2 * (k + 1)) := by
        rw [← pow_mul, mul_comm (k + 1) 2]
      rw [← hsq_eq, ← hpow2]
      have hbase_nn : 0 ≤ (rHq : ℝ) ^ 2 + (rHq : ℝ) ^ 4 / Real.pi := by positivity
      exact pow_lt_pow_left₀ h4hi_r hbase_nn (by norm_num)
    exact ⟨hlo_r, hhi_r⟩
  have h4lo_q : (3 / 2 : ℚ) * (2 : ℚ) ^ 807 <
      ((13725 * 10 ^ 63 : ℚ) / 1616255) ^ 2 +
        ((13725 * 10 ^ 63 : ℚ) / 1616255) ^ 4 / (3141593 / 1000000 : ℚ) := by
    have h2 : (2 : ℚ) ^ 807 = (((2 : ℚ) ^ 100) ^ 2) ^ 4 * (2 : ℚ) ^ 7 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
    rw [h2]
    norm_num
  have h4hi_q : ((13725 * 10 ^ 63 : ℚ) / 1616255) ^ 2 +
        ((13725 * 10 ^ 63 : ℚ) / 1616255) ^ 4 / (3141592 / 1000000 : ℚ) <
      (2 : ℚ) ^ 808 := by
    have h2 : (2 : ℚ) ^ 808 = (((2 : ℚ) ^ 101) ^ 2) ^ 4 := by
      rw [← pow_mul, ← pow_mul]
    rw [h2]
    norm_num
  have hpi_lo : ((3141592 / 1000000 : ℚ) : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6; push_cast; linarith
  have hpi_hi : Real.pi < ((3141593 / 1000000 : ℚ) : ℝ) := by
    have h := Real.pi_lt_d6; push_cast; linarith
  have hrpos : (0 : ℝ) < (((13725 * 10 ^ 63 : ℚ) / 1616255 : ℚ) : ℝ) := by
    have hq : (0 : ℚ) < (13725 * 10 ^ 63 : ℚ) / 1616255 := by positivity
    exact_mod_cast hq
  have hpil_pos : (0 : ℝ) < ((3141592 / 1000000 : ℚ) : ℝ) := by norm_num
  obtain ⟨hlo_r, hhi_r⟩ := hlift 807 _ _ _ hrpos hpil_pos hpi_lo hpi_hi h4lo_q h4hi_q
  have hexp1 : (((2 * 807 + 1 : ℕ) : ℝ)) = (1615 : ℝ) := by norm_num
  have hexp2 : (((2 * (807 + 1) : ℕ) : ℝ)) = (1616 : ℝ) := by norm_num
  rw [hexp1] at hlo_r
  rw [hexp2] at hhi_r
  dsimp only
  refine ⟨hlo_r, hhi_r, ?_, fun d => by omega, fun d => by omega⟩
  intro L
  have hcast : ∀ n : ℕ, (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := fun n => (Real.rpow_natCast 2 n).symm
  constructor
  · intro hlt
    by_contra hnot
    have hge : (1616 : ℝ) ≤ ((L + 4 : ℕ) : ℝ) := by exact_mod_cast (show 1616 ≤ L + 4 by omega)
    have hpow : (2 : ℝ) ^ (1616 : ℝ) ≤ (2 : ℝ) ^ (L + 4) := by
      rw [hcast (L + 4)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hge
    exact not_lt_of_ge hpow (lt_trans hlt hhi_r)
  · intro hle
    have hle' : ((L + 4 : ℕ) : ℝ) ≤ (1615 : ℝ) := by exact_mod_cast (show L + 4 ≤ 1615 by omega)
    have hpow : (2 : ℝ) ^ (L + 4) ≤ (2 : ℝ) ^ (1615 : ℝ) := by
      rw [hcast (L + 4)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle'
    exact lt_of_le_of_lt hpow hlo_r

/-- **Four-Part G\"odel--Tarski--Chaitin Completeness, Futamura Invariance, & Portal Censorship**
(`thm:godel_completeness_7d`, `eq:futamura_degree_invariance`--`eq:double_portal_censorship`):
1. **Abstract Kleene `s-m-n` Futamura 1--2--3 projections & halting-domain invariance**: for ANY
   untyped program-code space `Code` equipped with pairing `pair`, operational semantics `eval`,
   code-transformer execution `run`, and a partial-evaluator code `mixCode` obeying the Kleene
   `s-m-n` axioms `eval (run mixCode (pair p s)) d = eval p (pair s d)` and
   `run (run mixCode (pair p s)) d = run p (pair s d)`, the 1st/2nd/3rd Futamura projections
   (`targetT`, `compiler`, `compGen`) satisfy exact operational equivalence and preserve the
   dovetailing halting domain `{C | eval targetT C} = {C | eval decide (pair T C)}`.
2. **Prefix-free Kraft proof weight (both finite `Finset` AND arbitrary infinite `tsum`)**:
   `prefixDoubleEnc` is prefix-free of length `2 |π| + 2`; for every finite `S`,
   `0 ≤ kraftProofWeight S < 1 / 2`; and for EVERY arbitrary (possibly infinite) proof predicate
   `V : List Bool → Prop`, `Set.indicator {pi | V pi} kraftTerm` is `Summable`,
   `0 ≤ kraftProofWeightInf V ≤ 1 / 2` (hence `< 1`), and
   `0 < kraftProofWeightInf V ↔ ∃ pi, V pi`.
3. **Exact Tier-3 Cartan indicator limit & 4-way total decision**: for EVERY `p₁ ∈ [0, 1)`,
   `lim_{λ → +∞} p₁ / (p₁ + e^{-4λ}(1 - p₁)) = 1_{p₁ > 0}` (proved via `Filter.Tendsto`),
   and `classifyFourWay` bijectively separates Provable / Refutable / Independent / Inconsistent.
4. **Chaitin counting, Cantor--Lawvere diagonalization, & exact rational cosmic ceilings**:
   - For all `c ≤ n`, strictly more than `1 - 2^{-c}` of `n`-bit strings escape programs of
     length `< n - c`;
   - For ANY type `α` and `f : α → (α → Bool)`, `¬ Function.Surjective f`;
   - General dyadic aperture equivalence `2^{L+4} < (2^k)^2 ↔ L ≤ 2 k - 5`;
   - Exact rational Hubble-sphere (`R_H / ℓ_P = 1.3725e26 / 1.616255e-35`) enclosure
     `2^809 < (R_H/ℓ_P)^4 < 2^810` certifying `L_max ≤ 805` (`d ≤ 401` canonical single-witness,
     `d ≤ 804` unconditional multi-proof aggregate);
   - Exact rational particle-horizon (`R_obs / ℓ_P = 4.4e26 / 1.616255e-35`) enclosure
     `2^816 < (R_obs/ℓ_P)^4 < 2^817` certifying `L_max ≤ 812` (`d ≤ 405` canonical single-witness,
     `d ≤ 811` unconditional multi-proof aggregate). -/
theorem godel_tarski_chaitin_completeness_and_censorship :
    -- (1) Abstract Kleene s-m-n Futamura 1--2--3 projections & halting-domain invariance
    (∀ {Code Output : Type*} (eval : Code → Code → Output) (run : Code → Code → Code)
        (pair : Code → Code → Code) (mixCode decide T : Code)
        (_hsmn_eval : ∀ p s d, eval (run mixCode (pair p s)) d = eval p (pair s d))
        (_hsmn_run : ∀ p s d, run (run mixCode (pair p s)) d = run p (pair s d)),
      let targetT := run mixCode (pair decide T)
      let compiler := run mixCode (pair mixCode decide)
      let compGen := run mixCode (pair mixCode mixCode)
      (∀ C, eval targetT C = eval decide (pair T C)) ∧
      (run compiler T = targetT ∧ ∀ C, eval (run compiler T) C = eval decide (pair T C)) ∧
      (run compGen decide = compiler ∧ run (run compGen decide) T = targetT)) ∧
    (∀ {Code : Type*} (halts : Code → Code → Prop) (run : Code → Code → Code)
        (pair : Code → Code → Code) (mixCode decide T : Code)
        (_hsmn_halts : ∀ p s d, halts (run mixCode (pair p s)) d ↔ halts p (pair s d)),
      {C | halts (run mixCode (pair decide T)) C} = {C | halts decide (pair T C)}) ∧
    -- (2) Prefix-free Kraft proof weight bounds (finite Finset + arbitrary infinite tsum + multi-proof tail)
    (∀ xs ys : List Bool, prefixDoubleEnc xs <+: prefixDoubleEnc ys → xs = ys) ∧
    (∀ S : Finset (List Bool),
      0 ≤ kraftProofWeight S ∧ kraftProofWeight S < 1 / 2 ∧
      (0 < kraftProofWeight S ↔ S.Nonempty)) ∧
    (∀ V : List Bool → Prop,
      Summable (Set.indicator {pi | V pi} kraftTerm) ∧
      0 ≤ kraftProofWeightInf V ∧ kraftProofWeightInf V ≤ 1 / 2 ∧
      (0 < kraftProofWeightInf V ↔ ∃ pi, V pi) ∧
      (∀ d : ℕ, (∀ pi, V pi → d ≤ pi.length) →
        kraftProofWeightInf V ≤ ((1 : ℝ) / 2) ^ (d + 1))) ∧
    -- (3) Exact Tier-3 singular Cartan indicator limit & 4-way classification
    (∀ p1 : ℝ, 0 ≤ p1 → p1 < 1 →
      Filter.Tendsto (fun lam : ℝ => p1 / (p1 + Real.exp (-4 * lam) * (1 - p1)))
        Filter.atTop (nhds (if 0 < p1 then (1 : ℝ) else 0))) ∧
    (∀ pPos pNeg : Bool,
      (classifyFourWay pPos pNeg = .provable ↔ pPos = true ∧ pNeg = false) ∧
      (classifyFourWay pPos pNeg = .refutable ↔ pPos = false ∧ pNeg = true) ∧
      (classifyFourWay pPos pNeg = .independent ↔ pPos = false ∧ pNeg = false) ∧
      (classifyFourWay pPos pNeg = .inconsistent ↔ pPos = true ∧ pNeg = true)) ∧
    -- (4a) Chaitin Kraft incompressibility fraction > 1 - 2^{-c}
    (∀ n c : ℕ, c ≤ n →
      1 - ((1 : ℝ) / 2) ^ c < (((2 ^ n - (2 ^ (n - c) - 1) : ℕ) : ℝ) / (2 ^ n : ℝ))) ∧
    -- (4b) Cantor--Lawvere diagonal no-surjection theorem (no self-complete truth predicate)
    (∀ {α : Type*} (f : α → α → Bool), ¬ Function.Surjective f) ∧
    -- (4c) Dyadic ceiling + exact rational Hubble (805; 401/804), particle-horizon (812; 405/811),
    -- and multi-shot Hubble spacetime (1611; 804/1610) enclosures
    (∀ k L : ℕ, 3 ≤ k → (2 ^ (L + 4) < (2 ^ k) ^ 2 ↔ L ≤ 2 * k - 5)) ∧
    (let rH : ℚ := (13725 * 10 ^ 63 : ℚ) / 1616255
     (2 : ℚ) ^ 809 < rH ^ 4 ∧ rH ^ 4 < (2 : ℚ) ^ 810 ∧
     (∀ L : ℕ, (2 : ℚ) ^ (L + 4) < rH ^ 4 ↔ L ≤ 805) ∧
     (∀ d : ℕ, 2 * d + 2 ≤ 805 ↔ d ≤ 401) ∧
     (∀ d : ℕ, d + 1 ≤ 805 ↔ d ≤ 804)) ∧
    (let rObs : ℚ := (44 * 10 ^ 66 : ℚ) / 1616255
     (2 : ℚ) ^ 816 < rObs ^ 4 ∧ rObs ^ 4 < (2 : ℚ) ^ 817 ∧
     (∀ L : ℕ, (2 : ℚ) ^ (L + 4) < rObs ^ 4 ↔ L ≤ 812) ∧
     (∀ d : ℕ, 2 * d + 2 ≤ 812 ↔ d ≤ 405) ∧
     (∀ d : ℕ, d + 1 ≤ 812 ↔ d ≤ 811)) ∧
    (let rH : ℝ := (((13725 * 10 ^ 63 : ℚ) / 1616255 : ℚ) : ℝ)
     let polyH : ℝ := rH ^ 4 * (1 + rH ^ 2 / Real.pi) ^ 2
     (2 : ℝ) ^ (1615 : ℝ) < polyH ∧ polyH < (2 : ℝ) ^ (1616 : ℝ) ∧
     (∀ L : ℕ, (2 : ℝ) ^ (L + 4) < polyH ↔ L ≤ 1611) ∧
     (∀ d : ℕ, 2 * d + 2 ≤ 1611 ↔ d ≤ 804) ∧
     (∀ d : ℕ, d + 1 ≤ 1611 ↔ d ≤ 1610)) := by
  have hterm_pos : ∀ pi : List Bool, 0 < kraftTerm pi := fun pi => by
    unfold kraftTerm; positivity
  have hfin_bound : ∀ S : Finset (List Bool),
      0 ≤ kraftProofWeight S ∧ kraftProofWeight S < 1 / 2 ∧
      (0 < kraftProofWeight S ↔ S.Nonempty) := by
    intro S
    have hnn : 0 ≤ kraftProofWeight S :=
      Finset.sum_nonneg fun pi _ => (hterm_pos pi).le
    have hpos_iff : 0 < kraftProofWeight S ↔ S.Nonempty := by
      constructor
      · intro hpos
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at hpos
        simp [kraftProofWeight] at hpos
      · rintro ⟨pi0, hpi0⟩
        have hle : kraftTerm pi0 ≤ kraftProofWeight S :=
          Finset.single_le_sum (fun pi _ => (hterm_pos pi).le) hpi0
        exact lt_of_lt_of_le (hterm_pos pi0) hle
    have hlt_half : kraftProofWeight S < 1 / 2 := by
      set N := S.sup List.length
      have hmaps : ∀ pi ∈ S, pi.length ∈ Finset.range (N + 1) := fun pi hpi => by
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hpi)
      have hdecomp : kraftProofWeight S =
          ∑ k ∈ Finset.range (N + 1),
            ∑ pi ∈ S.filter (fun pi => pi.length = k), kraftTerm pi := by
        unfold kraftProofWeight
        exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      rw [hdecomp]
      have hsum_le : ∑ k ∈ Finset.range (N + 1),
          ∑ pi ∈ S.filter (fun pi => pi.length = k), kraftTerm pi ≤
          ∑ k ∈ Finset.range (N + 1), (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ k :=
        Finset.sum_le_sum fun k _ => kraftTerm_fiber_le S k
      have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ k =
          1 / 2 - (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      have hstrict : ∑ k ∈ Finset.range (N + 1), (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ k < 1 / 2 := by
        rw [hgeom N]
        have hpos : (0 : ℝ) < (1 / 4 : ℝ) * ((1 : ℝ) / 2) ^ N := by positivity
        linarith
      exact lt_of_le_of_lt hsum_le hstrict
    exact ⟨hnn, hlt_half, hpos_iff⟩
  refine ⟨?_, ?_, prefixDoubleEnc_prefix_free, hfin_bound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Abstract Kleene s-m-n derivation of Futamura Projections 1, 2, 3
    intro Code Output eval run pair mixCode decide T hsmn_eval hsmn_run
    refine ⟨fun C => hsmn_eval decide T C, ?_, ?_⟩
    · have hcomp : run (run mixCode (pair mixCode decide)) T = run mixCode (pair decide T) :=
        hsmn_run mixCode decide T
      exact ⟨hcomp, fun C => by rw [hcomp]; exact hsmn_eval decide T C⟩
    · have hgen : run (run mixCode (pair mixCode mixCode)) decide =
          run mixCode (pair mixCode decide) :=
        hsmn_run mixCode mixCode decide
      exact ⟨hgen, by rw [hgen]; exact hsmn_run mixCode decide T⟩
  · -- (1b) Halting-domain invariance under s-m-n partial evaluation
    intro Code halts run pair mixCode decide T hsmn_halts
    ext C
    exact hsmn_halts decide T C
  · -- (2b) Arbitrary infinite proof-set tsum Kraft bound ≤ 1/2
    intro V
    have hsum_all : Summable kraftTerm :=
      summable_of_sum_le (fun pi => (hterm_pos pi).le) (fun S => (hfin_bound S).2.1.le)
    have htsum_all_le : ∑' pi : List Bool, kraftTerm pi ≤ 1 / 2 :=
      Real.tsum_le_of_sum_le (fun pi => (hterm_pos pi).le) (fun S => (hfin_bound S).2.1.le)
    have hV_nn : ∀ pi : List Bool, 0 ≤ Set.indicator {pi | V pi} kraftTerm pi := fun pi =>
      Set.indicator_nonneg (fun _ _ => (hterm_pos _).le) pi
    have hV_le : ∀ pi : List Bool, Set.indicator {pi | V pi} kraftTerm pi ≤ kraftTerm pi := fun pi =>
      Set.indicator_le_self' (fun _ _ => (hterm_pos _).le) pi
    have hsum_V : Summable (Set.indicator {pi | V pi} kraftTerm) :=
      Summable.of_nonneg_of_le hV_nn hV_le hsum_all
    have hnn_V : 0 ≤ kraftProofWeightInf V := tsum_nonneg hV_nn
    have hle_half : kraftProofWeightInf V ≤ 1 / 2 :=
      le_trans (hsum_V.tsum_le_tsum hV_le hsum_all) htsum_all_le
    have hpos_iff : 0 < kraftProofWeightInf V ↔ ∃ pi, V pi := by
      constructor
      · intro hpos
        by_contra hno
        have hzero : ∀ pi, Set.indicator {pi | V pi} kraftTerm pi = 0 := fun pi => by
          apply Set.indicator_of_notMem
          intro hmem
          exact hno ⟨pi, hmem⟩
        have heq : kraftProofWeightInf V = 0 := by
          unfold kraftProofWeightInf
          simp [hzero]
        linarith
      · rintro ⟨pi0, hpi0⟩
        have hsingle : kraftTerm pi0 ≤ kraftProofWeightInf V := by
          have h1 := hsum_V.le_tsum pi0 (fun b _ => hV_nn b)
          simpa [kraftProofWeightInf, Set.indicator_of_mem (show pi0 ∈ {pi | V pi} from hpi0)] using h1
        exact lt_of_lt_of_le (hterm_pos pi0) hsingle
    exact ⟨hsum_V, hnn_V, hle_half, hpos_iff, fun d hmind => kraftProofWeightInf_le_pow_half_succ V d hmind⟩
  · intro p1 hp0 _hp1
    by_cases hp : 0 < p1
    · simp only [hp, ↓reduceIte]
      have hneg4 : Filter.Tendsto (fun lam : ℝ => -4 * lam) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0) Filter.tendsto_id
      have hexp : Filter.Tendsto (fun lam : ℝ => Real.exp (-4 * lam)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hneg4
      have hden : Filter.Tendsto (fun lam : ℝ => p1 + Real.exp (-4 * lam) * (1 - p1))
          Filter.atTop (nhds (p1 + 0 * (1 - p1))) :=
        tendsto_const_nhds.add (hexp.mul tendsto_const_nhds)
      have hdiv : Filter.Tendsto (fun lam : ℝ => p1 / (p1 + Real.exp (-4 * lam) * (1 - p1)))
          Filter.atTop (nhds (p1 / (p1 + 0 * (1 - p1)))) :=
        (tendsto_const_nhds (x := p1)).div hden (by linarith : p1 + 0 * (1 - p1) ≠ 0)
      simpa [div_self hp.ne'] using hdiv
    · have hp_eq : p1 = 0 := le_antisymm (not_lt.mp hp) hp0
      have hite : (if 0 < p1 then (1 : ℝ) else 0) = 0 := by simp [hp]
      rw [hite]
      simp only [hp_eq, zero_div]
      exact tendsto_const_nhds
  · intro pPos pNeg
    cases pPos <;> cases pNeg <;> simp [classifyFourWay]
  · intro n c hcn
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2nc_pos : 1 ≤ 2 ^ (n - c) := Nat.one_le_two_pow
    have hle : 2 ^ (n - c) - 1 ≤ 2 ^ n :=
      le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n c))
    have hcast : ((2 ^ n - (2 ^ (n - c) - 1) : ℕ) : ℝ) =
        (2 : ℝ) ^ n - (2 : ℝ) ^ (n - c) + 1 := by
      have hsub1 : ((2 ^ n - (2 ^ (n - c) - 1) : ℕ) : ℝ) =
          ((2 ^ n : ℕ) : ℝ) - ((2 ^ (n - c) - 1 : ℕ) : ℝ) := Nat.cast_sub hle
      have hsub2 : ((2 ^ (n - c) - 1 : ℕ) : ℝ) = ((2 ^ (n - c) : ℕ) : ℝ) - 1 :=
        Nat.cast_sub h2nc_pos
      rw [hsub1, hsub2]
      push_cast
      ring
    rw [hcast]
    have hsplit : ((2 : ℝ) ^ n - (2 : ℝ) ^ (n - c) + 1) / (2 : ℝ) ^ n =
        1 - ((1 : ℝ) / 2) ^ c + 1 / (2 : ℝ) ^ n := by
      have hpow : (2 : ℝ) ^ (n - c) * (2 : ℝ) ^ c = (2 : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hcn]
      have hdivc : (2 : ℝ) ^ (n - c) / (2 : ℝ) ^ n = ((1 : ℝ) / 2) ^ c := by
        rw [one_div, inv_pow, div_eq_iff h2n_pos.ne', ← hpow]
        field_simp [(show (2 : ℝ) ^ c ≠ 0 by positivity)]
      calc ((2 : ℝ) ^ n - (2 : ℝ) ^ (n - c) + 1) / (2 : ℝ) ^ n
          = (2 : ℝ) ^ n / (2 : ℝ) ^ n - (2 : ℝ) ^ (n - c) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by ring
        _ = 1 - ((1 : ℝ) / 2) ^ c + 1 / (2 : ℝ) ^ n := by rw [div_self h2n_pos.ne', hdivc]
    rw [hsplit]
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
    linarith
  · intro α f hsurj
    rcases hsurj (fun x => !(f x x)) with ⟨d, hd⟩
    have hdd := congr_fun hd d
    cases h : f d d <;> simp [h] at hdd
  · intro k L hk
    have hsq : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by rw [← pow_mul]; ring_nf
    rw [hsq, Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)]
    omega
  · dsimp only
    have hlo : (2 : ℚ) ^ 809 < ((13725 * 10 ^ 63 : ℚ) / 1616255) ^ 4 := by
      have h2 : (2 : ℚ) ^ 809 = (((2 : ℚ) ^ 101) ^ 2) ^ 4 * 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_succ]
      rw [h2]
      norm_num
    have hhi : ((13725 * 10 ^ 63 : ℚ) / 1616255) ^ 4 < (2 : ℚ) ^ 810 := by
      have h2 : (2 : ℚ) ^ 810 = (((2 : ℚ) ^ 101) ^ 2) ^ 4 * (2 : ℚ) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
      rw [h2]
      norm_num
    refine ⟨hlo, hhi, ?_, fun d => by omega, fun d => by omega⟩
    intro L
    constructor
    · intro hlt
      by_contra hnot
      have hge : 810 ≤ L + 4 := by omega
      have hpow : (2 : ℚ) ^ 810 ≤ (2 : ℚ) ^ (L + 4) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hge
      exact not_lt_of_ge hpow (lt_trans hlt hhi)
    · intro hle
      have hpow : (2 : ℚ) ^ (L + 4) ≤ (2 : ℚ) ^ 809 :=
        pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
      exact lt_of_le_of_lt hpow hlo
  · dsimp only
    have hlo : (2 : ℚ) ^ 816 < ((44 * 10 ^ 66 : ℚ) / 1616255) ^ 4 := by
      have h2 : (2 : ℚ) ^ 816 = (((2 : ℚ) ^ 102) ^ 2) ^ 4 := by
        rw [← pow_mul, ← pow_mul]
      rw [h2]
      norm_num
    have hhi : ((44 * 10 ^ 66 : ℚ) / 1616255) ^ 4 < (2 : ℚ) ^ 817 := by
      have h2 : (2 : ℚ) ^ 817 = (((2 : ℚ) ^ 102) ^ 2) ^ 4 * 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_succ]
      rw [h2]
      norm_num
    refine ⟨hlo, hhi, ?_, fun d => by omega, fun d => by omega⟩
    intro L
    constructor
    · intro hlt
      by_contra hnot
      have hge : 817 ≤ L + 4 := by omega
      have hpow : (2 : ℚ) ^ 817 ≤ (2 : ℚ) ^ (L + 4) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hge
      exact not_lt_of_ge hpow (lt_trans hlt hhi)
    · intro hle
      have hpow : (2 : ℚ) ^ (L + 4) ≤ (2 : ℚ) ^ 816 :=
        pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
      exact lt_of_le_of_lt hpow hlo
  · exact hubble_multishot_enclosure

/-! ### Impossibility of 3+1D physical hypercomputation (`thm:no_3d_hypercomputation`) -/

/-- Exact enumeration of all binary strings of fixed length `k`. -/
def boolListsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    (boolListsOfLen k).map (fun xs => false :: xs) ++
    (boolListsOfLen k).map (fun xs => true :: xs)

/-- Exact finite enumeration of all binary strings strictly shorter than `D`. -/
def boolListsLt : ℕ → List (List Bool)
  | 0 => []
  | D + 1 => boolListsLt D ++ boolListsOfLen D

private lemma mem_boolListsOfLen (k : ℕ) (xs : List Bool) :
    xs ∈ boolListsOfLen k ↔ xs.length = k := by
  induction k generalizing xs with
  | zero =>
    simp [boolListsOfLen]
  | succ k ih =>
    cases xs with
    | nil =>
      simp [boolListsOfLen]
    | cons b ys =>
      cases b <;> simp [boolListsOfLen, ih]

private lemma mem_boolListsLt (D : ℕ) (xs : List Bool) :
    xs ∈ boolListsLt D ↔ xs.length < D := by
  induction D with
  | zero =>
    simp [boolListsLt]
  | succ D ih =>
    rw [boolListsLt, List.mem_append, ih, mem_boolListsOfLen, Nat.lt_succ_iff, le_iff_lt_or_eq]

/-- **Channel 1 — No Zeno / accelerating-Turing supertasks (`eq:no_zeno_supertask`).**
Inside any non-collapsed region (`2 G E / (c^4 R) < 1`) of radius `R > 0` over finite proper time
`T ≥ 0` with `ℏ = (c^2 / G) Φ_vac`, the Margolus--Levitin orthogonal step count
`N_steps = 1 + ⌊2 E T / (π ℏ)⌋₊` is strictly finite, obeys
`N_steps ≤ 1 + c^2 R T / (π Φ_vac)` (strict `<` for every `T > 0`, exact `1` at `T = 0`),
and attempting to push the clock rate to or past `c^2 R / (π Φ_vac)` forces horizon collapse
`2 G E / (c^4 R) ≥ 1`. -/
theorem no_zeno_supertask_step_cap
    {c G Φvac R E T ℏ : ℝ}
    (hc : 0 < c) (hG : 0 < G) (hΦ : 0 < Φvac) (hR : 0 < R)
    (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hℏ : ℏ = (c ^ 2 / G) * Φvac) :
    let u : ℝ := 2 * G * E / (c ^ 4 * R)
    let Nsteps : ℕ := 1 + Nat.floor (2 * E * T / (Real.pi * ℏ))
    (u < 1 →
      ((Nsteps : ℝ) ≤ 1 + c ^ 2 * R * T / (Real.pi * Φvac)) ∧
      (0 < T → (Nsteps : ℝ) < 1 + c ^ 2 * R * T / (Real.pi * Φvac)) ∧
      (T = 0 → Nsteps = 1)) ∧
    (c ^ 2 * R / (Real.pi * Φvac) ≤ 2 * E / (Real.pi * ℏ) → 1 ≤ u) := by
  intro u Nsteps
  have hpi : 0 < Real.pi := Real.pi_pos
  have hℏ_pos : 0 < ℏ := by rw [hℏ]; positivity
  have hrate_eq : 2 * E / (Real.pi * ℏ) = u * (c ^ 2 * R / (Real.pi * Φvac)) := by
    dsimp only [u]
    rw [hℏ]
    field_simp [hc.ne', hG.ne', hΦ.ne', hR.ne', hpi.ne']
  have harg_eq : 2 * E * T / (Real.pi * ℏ) = u * (c ^ 2 * R * T / (Real.pi * Φvac)) := by
    calc 2 * E * T / (Real.pi * ℏ)
        = (2 * E / (Real.pi * ℏ)) * T := by ring
      _ = u * (c ^ 2 * R / (Real.pi * Φvac)) * T := by rw [hrate_eq]
      _ = u * (c ^ 2 * R * T / (Real.pi * Φvac)) := by ring
  have harg_nn : 0 ≤ 2 * E * T / (Real.pi * ℏ) := by positivity
  constructor
  · intro hu
    have hfl : (Nat.floor (2 * E * T / (Real.pi * ℏ)) : ℝ) ≤ 2 * E * T / (Real.pi * ℏ) :=
      Nat.floor_le harg_nn
    have hcap_le : 2 * E * T / (Real.pi * ℏ) ≤ c ^ 2 * R * T / (Real.pi * Φvac) := by
      rw [harg_eq]
      have hterm_nn : 0 ≤ c ^ 2 * R * T / (Real.pi * Φvac) := by positivity
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Nsteps]
      push_cast
      linarith
    · intro hTpos
      have hterm_pos : 0 < c ^ 2 * R * T / (Real.pi * Φvac) := by positivity
      have hcap_lt : 2 * E * T / (Real.pi * ℏ) < c ^ 2 * R * T / (Real.pi * Φvac) := by
        rw [harg_eq]
        nlinarith
      dsimp only [Nsteps]
      push_cast
      linarith
    · intro hT0
      dsimp only [Nsteps]
      simp [hT0]
  · intro hrate_ge
    rw [hrate_eq] at hrate_ge
    have hcoeff_pos : 0 < c ^ 2 * R / (Real.pi * Φvac) := by positivity
    nlinarith

/-- **Channel 2(a) — Majority-cylinder determinism (no probabilistic hypercomputation).**
For any stage-monotone disjoint prefix-free halting cylinder measures `μ₀, μ₁ : ℕ → ℝ`
(`0 ≤ μ₀ s`, `0 ≤ μ₁ s`, `μ₀ s + μ₁ s ≤ 1`), if the true answer `A : Bool` crosses `1 / 2`
at some finite stage `s*`, then the wrong bit strictly stays below `1 / 2` at EVERY stage `s`,
and at any stage where either measure exceeds `1 / 2`, the crossing bit equals `A` uniquely. -/
theorem probabilistic_majority_cylinder_uniqueness
    (μ₀ μ₁ : ℕ → ℝ) (A : Bool)
    (hmono₀ : Monotone μ₀) (hmono₁ : Monotone μ₁)
    (hdisj : ∀ s : ℕ, μ₀ s + μ₁ s ≤ 1)
    (hcross : ∃ sStar : ℕ, (if A then μ₁ sStar else μ₀ sStar) > 1 / 2) :
    (∀ s : ℕ, (if A then μ₀ s else μ₁ s) < 1 / 2) ∧
    (∀ s : ℕ, (μ₀ s > 1 / 2 ∨ μ₁ s > 1 / 2) →
      ((A = true ↔ μ₁ s > 1 / 2) ∧ (A = false ↔ μ₀ s > 1 / 2))) := by
  rcases hcross with ⟨sStar, hsStar⟩
  have hwrong : ∀ s : ℕ, (if A then μ₀ s else μ₁ s) < 1 / 2 := by
    intro s
    set t := max s sStar
    have hst : s ≤ t := le_max_left s sStar
    have hsStart : sStar ≤ t := le_max_right s sStar
    have hsum_t := hdisj t
    cases A with
    | true =>
      simp only [↓reduceIte] at hsStar ⊢
      have h1 : μ₁ sStar ≤ μ₁ t := hmono₁ hsStart
      have h0 : μ₀ s ≤ μ₀ t := hmono₀ hst
      linarith
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsStar ⊢
      have h0 : μ₀ sStar ≤ μ₀ t := hmono₀ hsStart
      have h1 : μ₁ s ≤ μ₁ t := hmono₁ hst
      linarith
  refine ⟨hwrong, ?_⟩
  intro s hor
  have hw := hwrong s
  cases A with
  | true =>
    simp only [↓reduceIte] at hw
    have h1 : μ₁ s > 1 / 2 := by
      rcases hor with h0 | h1
      · linarith
      · exact h1
    exact ⟨⟨fun _ => h1, fun _ => rfl⟩, ⟨fun h => Bool.noConfusion h, fun h => (not_lt.mpr hw.le h).elim⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hw
    have h0 : μ₀ s > 1 / 2 := by
      rcases hor with h0 | h1
      · exact h0
      · linarith
    exact ⟨⟨fun h => Bool.noConfusion h, fun h => (not_lt.mpr hw.le h).elim⟩, ⟨fun _ => h0, fun _ => rfl⟩⟩

/-- **Channel 3(b) — Infinite escape from any computable schedule and Kraft blinding (`eq:hypercomp_schedule_cap`).**
Let `V : ℕ → List Bool → Bool` be a proof verifier (`Provable m := ∃ pi, V m pi = true`) and
`D : ℕ → ℕ` any ceiling schedule.
1. If all provable `m ≥ M₀` admitted proofs shorter than `D m`, then `Provable m` would coincide
   with finite exhaustive search over `boolListsLt (D m)` for all `m ≥ M₀`.
2. Contrapositively, whenever no finite cutoff `M₀` collapses `Provable` to bounded `< D m` search
   (as holds for every undecidable `Σ⁰₁` theorem set under every computable schedule `D`), there
   exist infinitely many provable `m` (`∀ M₀, ∃ m ≥ M₀, ...`) whose every valid proof obeys
   `D m ≤ pi.length`.
3. For every real gravitational ceiling `B : ℝ` (with integer schedule cap `D = ⌊B⌋.toNat`) and
   every escaped query `m` whose valid proofs all satisfy `D ≤ pi.length`, the aggregate 7D Kraft
   proof weight strictly drops below `2^(-B)`:
   `kraftProofWeightInf (fun pi => V m pi = true) ≤ (1 / 2)^(D + 1) < (2 : ℝ)^(-B)`. -/
theorem computable_schedule_infinitely_many_blinded_and_kraft_below
    (V : ℕ → List Bool → Bool) (D : ℕ → ℕ) :
    (∀ M₀ : ℕ,
      (∀ m : ℕ, M₀ ≤ m → (∃ pi, V m pi = true) → ∃ pi, pi.length < D m ∧ V m pi = true) →
      ∀ m : ℕ, M₀ ≤ m →
        ((∃ pi, V m pi = true) ↔ ∃ pi ∈ boolListsLt (D m), V m pi = true)) ∧
    ((¬ ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
        ((∃ pi, V m pi = true) ↔ ∃ pi ∈ boolListsLt (D m), V m pi = true)) →
      ∀ M₀ : ℕ, ∃ m : ℕ, M₀ ≤ m ∧ (∃ pi, V m pi = true) ∧
        ∀ pi : List Bool, V m pi = true → D m ≤ pi.length) ∧
    (∀ (B : ℝ) (m : ℕ),
      (∀ pi : List Bool, V m pi = true → (Int.floor B).toNat ≤ pi.length) →
      kraftProofWeightInf (fun pi => V m pi = true) ≤ ((1 : ℝ) / 2) ^ ((Int.floor B).toNat + 1) ∧
      ((1 : ℝ) / 2) ^ ((Int.floor B).toNat + 1) < (2 : ℝ) ^ (-B)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M₀ hcov m hm
    constructor
    · intro hprov
      rcases hcov m hm hprov with ⟨pi, hlen, hok⟩
      exact ⟨pi, (mem_boolListsLt (D m) pi).2 hlen, hok⟩
    · rintro ⟨pi, _, hok⟩
      exact ⟨pi, hok⟩
  · intro hno M₀
    by_contra hall
    push Not at hall
    apply hno
    refine ⟨M₀, fun m hm => ?_⟩
    constructor
    · intro hprov
      rcases hall m hm hprov with ⟨pi, hok, hlt⟩
      exact ⟨pi, (mem_boolListsLt (D m) pi).2 hlt, hok⟩
    · rintro ⟨pi, _, hok⟩
      exact ⟨pi, hok⟩
  · intro B m hmin
    have hkraft : kraftProofWeightInf (fun pi => V m pi = true) ≤
        ((1 : ℝ) / 2) ^ ((Int.floor B).toNat + 1) :=
      kraftProofWeightInf_le_pow_half_succ (fun pi => V m pi = true) (Int.floor B).toNat hmin
    have hBlt : B < ((Int.floor B).toNat : ℝ) + 1 := by
      have hfl : B < (Int.floor B : ℝ) + 1 := Int.lt_floor_add_one B
      by_cases hnonneg : 0 ≤ Int.floor B
      · have hcast : ((Int.floor B).toNat : ℝ) = (Int.floor B : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnonneg
        linarith
      · have hneg : Int.floor B ≤ -1 := by omega
        have hfl_le : (Int.floor B : ℝ) ≤ -1 := by exact_mod_cast hneg
        have hzero : (Int.floor B).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
        rw [hzero]
        norm_num
        linarith
    have hpow_lt : (2 : ℝ) ^ B < (2 : ℝ) ^ (((Int.floor B).toNat : ℝ) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hBlt
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ B := Real.rpow_pos_of_pos (by norm_num) B
    have hinv : ((2 : ℝ) ^ (((Int.floor B).toNat : ℝ) + 1))⁻¹ < ((2 : ℝ) ^ B)⁻¹ :=
      inv_strictAnti₀ hpos1 hpow_lt
    have hlhs : ((1 : ℝ) / 2) ^ ((Int.floor B).toNat + 1) =
        ((2 : ℝ) ^ (((Int.floor B).toNat : ℝ) + 1))⁻¹ := by
      rw [one_div, inv_pow]
      congr 1
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    have hrhs : ((2 : ℝ) ^ B)⁻¹ = (2 : ℝ) ^ (-B) := (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) B).symm
    have hstrict : ((1 : ℝ) / 2) ^ ((Int.floor B).toNat + 1) < (2 : ℝ) ^ (-B) := by
      rw [hlhs, ← hrhs]
      exact hinv
    exact ⟨hkraft, hstrict⟩

/-- **Channel 4 — Malament--Hogarth blueshift horizon collapse.**
Any late-time photon/signal emitted with energy `E_emit > 0` that undergoes blueshift factor
`β ≥ c^4 R / (2 G E_emit)` approaching a Cauchy horizon drives the receiver's gravitational load
`u = 2 G (β E_emit) / (c^4 R) ≥ 1`, exhausting local vacuum bandwidth (`1 - u ≤ 0`) into a
kugelblitz horizon before an infinite-step supertask readout can cross. -/
theorem malament_hogarth_blueshift_horizon_collapse
    {c G R Eemit β : ℝ}
    (hc : 0 < c) (hG : 0 < G) (hR : 0 < R) (hE : 0 < Eemit)
    (hβ : c ^ 4 * R / (2 * G * Eemit) ≤ β) :
    let u : ℝ := 2 * G * (β * Eemit) / (c ^ 4 * R)
    1 ≤ u ∧ 1 - u ≤ 0 := by
  intro u
  have hden : 0 < c ^ 4 * R := by positivity
  have hfac : 0 < 2 * G * Eemit := by positivity
  have hmul : c ^ 4 * R ≤ β * (2 * G * Eemit) := (div_le_iff₀ hfac).mp hβ
  have hu : 1 ≤ u := by
    dsimp only [u]
    rw [one_le_div hden]
    linarith
  exact ⟨hu, by linarith⟩

/-! ### Part 7: Plancherel / Fourier-Dual Uniqueness of Born's `p = 2` Law and Calibration (D3) -/

/-- Auxiliary lemma: if `F : ℝ → ℝ` is additive on `[0, 1]`, then `F (n * x) = n * F x`
for every `n : ℕ` with `n * x ≤ 1`. -/
private lemma add_unit_nsmul {F : ℝ → ℝ}
    (h0 : F 0 = 0)
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → F (x + y) = F x + F y) :
    ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → (n : ℝ) * x ≤ 1 → F ((n : ℝ) * x) = (n : ℝ) * F x := by
  intro n
  induction n with
  | zero =>
    intro x _ _
    simp [h0]
  | succ k ih =>
    intro x hx hle
    have hkx_nonneg : 0 ≤ (k : ℝ) * x := mul_nonneg (Nat.cast_nonneg k) hx
    have hsum : ((k + 1 : ℕ) : ℝ) * x = (k : ℝ) * x + x := by push_cast; ring
    have hkle : (k : ℝ) * x ≤ 1 := by linarith
    rw [hsum, hadd ((k : ℝ) * x) x hkx_nonneg hx (by linarith), ih hx hkle]
    push_cast
    ring

/-- **Plancherel / Fourier-Dual Uniqueness of Born's `p = 2` Rule, Derivation of Calibration (D3)
from `DFT₃` Simplex Conservation, and Cubic Counterexample Exclusion**
(`prop:elliptic_bell_derivation`, `rem:plancherel_born_d3`):
1. *Continuous Fourier `L^p` dilation uniqueness:* For every dimension `d ≥ 1`, scaling factor
   `λ > 0` (`λ ≠ 1`), and exponent `p > 0`, `λ^{d(2/p - 1)} = 1 ↔ p = 2`.
2. *Discrete `DFT_N` impulse uniqueness:* For every `N ≥ 2` and `p > 0`,
   `N^{1 - p/2} = 1 ↔ p = 2`.
3. *`DFT₃` simplex probability conservation derives Calibration (D3) and pins `F(s) = s`:*
   For ANY nonnegative `F : ℝ → ℝ` on `[0, 1]` with `F(0) = 0` obeying
   `F(x) + F(y) + F(1 - x - y) = 1` on the 2-simplex `Δ₂` (no continuity or measurability
   assumed), `F` is additive on `[0, 1]` (`F(x + y) = F(x) + F(y)`) and `F(s) = s` for all
   `s ∈ [0, 1]`.
4. *Cubic counterexample `g(s) = 3s² - 2s³`:* survives `DFT₂` (`2 g(1/2) = 1`) yet fails
   immediately at `DFT₃` (`3 g(1/3) = 7/9 ≠ 1`) and `DFT₄` (`4 g(1/4) = 5/8 ≠ 1`). -/
theorem plancherel_dft_uniqueness_and_cubic_counterexample :
    (∀ d : ℕ, 0 < d → ∀ lam p : ℝ, 0 < lam → lam ≠ 1 → 0 < p →
      (lam ^ ((d : ℝ) * (2 / p - 1)) = 1 ↔ p = 2)) ∧
    (∀ N : ℕ, 2 ≤ N → ∀ p : ℝ, 0 < p →
      ((N : ℝ) ^ (1 - p / 2) = 1 ↔ p = 2)) ∧
    (∀ F : ℝ → ℝ,
      F 0 = 0 →
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ F s) →
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → F x + F y + F (1 - x - y) = 1) →
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → F (x + y) = F x + F y) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 → F s = s)) ∧
    (let g : ℚ → ℚ := fun s => 3 * s ^ 2 - 2 * s ^ 3
     2 * g (1 / 2) = 1 ∧ 3 * g (1 / 3) = 7 / 9 ∧ 4 * g (1 / 4) = 5 / 8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd lam p hlam hne hp
    constructor
    · intro hpow
      have hlog : ((d : ℝ) * (2 / p - 1)) * Real.log lam = 0 := by
        have h1 := congr_arg Real.log hpow
        rw [Real.log_rpow hlam, Real.log_one] at h1
        exact h1
      have hlog_ne : Real.log lam ≠ 0 := by
        intro hzero
        exact hne ((Real.log_eq_zero.mp hzero).resolve_left hlam.ne' |>.resolve_right (by linarith))
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hsub : 2 / p - 1 = 0 := by
        rcases mul_eq_zero.mp hlog with hleft | hright
        · exact (mul_eq_zero.mp hleft).resolve_left hd_ne
        · exact absurd hright hlog_ne
      have hdiv : 2 / p = 1 := by linarith
      exact ((div_eq_one_iff_eq hp.ne').mp hdiv).symm
    · intro hp2
      subst hp2
      norm_num
  · intro N hN p hp
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN)
    have hN_ne1 : (N : ℝ) ≠ 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    constructor
    · intro hpow
      have hlog : (1 - p / 2) * Real.log (N : ℝ) = 0 := by
        have h1 := congr_arg Real.log hpow
        rw [Real.log_rpow hN_pos, Real.log_one] at h1
        exact h1
      have hlog_ne : Real.log (N : ℝ) ≠ 0 := by
        intro hzero
        exact hN_ne1 ((Real.log_eq_zero.mp hzero).resolve_left hN_pos.ne' |>.resolve_right (by linarith))
      have hsub : 1 - p / 2 = 0 := (mul_eq_zero.mp hlog).resolve_right hlog_ne
      linarith
    · intro hp2
      subst hp2
      norm_num
  · intro F h0 hnonneg hsimplex
    have h1 : F 1 = 1 := by
      have hs := hsimplex 1 0 (by norm_num) (by norm_num) (by norm_num)
      have h10 : (1 : ℝ) - 1 - 0 = 0 := by norm_num
      rw [h10, h0] at hs
      linarith
    have hcomp : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → F (1 - x) = 1 - F x := by
      intro x hx hx1
      have hs := hsimplex x 0 hx (by norm_num) (by linarith)
      have hx0 : 1 - x - 0 = 1 - x := by ring
      rw [hx0, h0] at hs
      linarith
    have hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → F (x + y) = F x + F y := by
      intro x y hx hy hxy
      have hs := hsimplex x y hx hy hxy
      have hc := hcomp (x + y) (by linarith) hxy
      have hsub : 1 - x - y = 1 - (x + y) := by ring
      rw [hsub] at hs
      linarith
    have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → F a ≤ F b := by
      intro a b ha hab hb
      have hdiff := hadd a (b - a) ha (by linarith) (by linarith)
      have hab_eq : a + (b - a) = b := by ring
      rw [hab_eq] at hdiff
      have hnn := hnonneg (b - a) (by linarith) (by linarith)
      linarith
    have hrat : ∀ m n : ℕ, 0 < n → m ≤ n → F ((m : ℝ) / (n : ℝ)) = (m : ℝ) / (n : ℝ) := by
      intro m n hn hmn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      have hn_inv : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn_pos.ne'
      have hF_inv : F (1 / (n : ℝ)) = 1 / (n : ℝ) := by
        have hns := add_unit_nsmul h0 hadd n hinv_nn (by linarith)
        rw [hn_inv, h1] at hns
        have hmul : (n : ℝ) * F (1 / (n : ℝ)) = 1 := hns.symm
        field_simp [hn_pos.ne']
        linarith
      have hmn_le : (m : ℝ) * (1 / (n : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one hn_pos]
        exact_mod_cast hmn
      have hms := add_unit_nsmul h0 hadd m hinv_nn hmn_le
      rw [mul_one_div] at hms
      rw [hms, hF_inv, mul_one_div]
    refine ⟨hadd, ?_⟩
    intro s hs0 hs1
    by_cases hs_eq : s = 1
    · rw [hs_eq, h1]
    · have hs_lt : s < 1 := lt_of_le_of_ne hs1 hs_eq
      by_contra hne
      have hgap : 0 < |F s - s| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / |F s - s|)
      have hn_pos_nat : 0 < n := by
        by_contra h0n
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0n
        subst hn0
        have : (0 : ℝ) < 1 / |F s - s| := by positivity
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
      have hinv_lt : 1 / (n : ℝ) < |F s - s| := by
        rw [div_lt_iff₀ hn_pos]
        have h1lt := (div_lt_iff₀ hgap).mp hn
        linarith
      set m : ℕ := Nat.floor ((n : ℝ) * s)
      have hm_le_ns : (m : ℝ) ≤ (n : ℝ) * s := Nat.floor_le (by positivity)
      have hns_lt_m1 : (n : ℝ) * s < ((m + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((n : ℝ) * s)
      have hm_lt_n : m < n := by
        have hns_lt_n : (n : ℝ) * s < (n : ℝ) := by nlinarith
        exact_mod_cast lt_of_le_of_lt hm_le_ns hns_lt_n
      have hm1_le_n : m + 1 ≤ n := Nat.succ_le_of_lt hm_lt_n
      have hlo_le_s : (m : ℝ) / (n : ℝ) ≤ s := (div_le_iff₀ hn_pos).mpr (by linarith)
      have hs_le_hi : s ≤ ((m + 1 : ℕ) : ℝ) / (n : ℝ) :=
        (le_div_iff₀ hn_pos).mpr (by linarith)
      have hhi_le_1 : ((m + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact_mod_cast hm1_le_n
      have hFlo : (m : ℝ) / (n : ℝ) ≤ F s := by
        rw [← hrat m n hn_pos_nat (le_of_lt hm_lt_n)]
        exact hmono ((m : ℝ) / (n : ℝ)) s (by positivity) hlo_le_s hs1
      have hFhi : F s ≤ ((m + 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [← hrat (m + 1) n hn_pos_nat hm1_le_n]
        exact hmono s (((m + 1 : ℕ) : ℝ) / (n : ℝ)) hs0 hs_le_hi hhi_le_1
      have hdiff_hi : ((m + 1 : ℕ) : ℝ) / (n : ℝ) - (m : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
        push_cast
        ring
      have habs_le : |F s - s| ≤ 1 / (n : ℝ) := by
        rw [abs_le]
        constructor <;> linarith
      linarith
  · dsimp only
    norm_num

end OctonionicReality
