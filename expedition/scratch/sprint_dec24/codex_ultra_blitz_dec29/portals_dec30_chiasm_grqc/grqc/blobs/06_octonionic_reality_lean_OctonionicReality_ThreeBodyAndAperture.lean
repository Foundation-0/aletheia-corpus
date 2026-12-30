import DynamicalFields.BandwidthGravity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-!
# Paper VI — Three-Body Chaos, SBNI Orbital Capture, and Vacuum-Bandwidth Planck-Aperture Portal
(`octonionic_reality_full.tex`: Section 6.1 `thm:planck_aperture_portal` and Section 8.3
`thm:three_body_capture_sbni`, `cor:portal_throttling_landauer`;
`eq:portal_areal_cap`--`eq:portal_tier3_censor`, `eq:kepler_lrl_three_body_break`--`eq:portal_ehrenfest_throttle`)

Formalizes all coupled parts of Theorems `thm:three_body_capture_sbni` and `thm:planck_aperture_portal`:
1. **`kepler_lrl_so4_and_three_body_break` (`eq:kepler_lrl_three_body_break`)**:
   - Exact 2-body Kepler conservation of angular momentum `dL/dt = 0` and Laplace--Runge--Lenz
     vector `{A₁₂, H₁₂} = 0` for ALL `r, p ∈ ℝ³` (`r ≠ 0`) and `m, μ_K > 0`.
   - Exact `SO(4)` Poisson-bracket closure `{L_i, L_j} = ε_{ijk} L_k`, `{L_i, A_j} = ε_{ijk} A_k`,
     and `{A_i, A_j} = (-2 m H₁₂) ε_{ijk} L_k`.
   - Impossibility of conservative 2-body permanent capture (`H₁₂(t) = H₁₂(0)` preserves strict
     positivity, nonnegativity including parabolic `H₁₂ = 0`, and strict negativity of energy).
   - Exact 3-body LRL symmetry breaking `{A₁₂, V₃} = T_{r,p}(F₃) = F₃ × L + p × (r × F₃) = 2 r (F₃·p) - p (F₃·r) - F₃ (p·r)`,
     exact determinant theorem `det(T_{r,p}) = -2 (p·r) |L|²`, Cramer invertibility
     `(p·r) |L|² ≠ 0 → (T_{r,p}(F₃) = 0 ↔ F₃ = 0)`, exact degenerate kernel witnesses (apsidal
     `p·r = 0 ⇒ T_{r,p}(L) = 0`, radial `L = 0 ⇒ T_{r,p}(r) = 0`), and explicit counterexample
     `r = (1,0,0), p = (1,1,0), F₃ = L = (0,0,1) ⇒ T_{r,p}(F₃) = (0,0,-1) ≠ 0`.
2. **`sbni_orbital_capture_continuum_preimage` (`eq:sbni_capture_preimage`)**:
   - Proves the algebraic/set-theoretic core: any invertible Stage-1 flow `Φ : α ≃ α` has
     singleton preimage (`∃! x, Φ x = z`); permanent capture from `E_in > 0` onto `E_orb < 0`
     requires strictly positive energy export `ΔE = E_in - E_orb > 0`; and the set of prior
     insertion instants `(-∞, t)` has exact continuum cardinality `𝔠 = 2^{ℵ₀}` (which yields
     `|π_red⁻¹(z)| ≥ 𝔠` once an injective trajectory-insertion map is supplied).
3. **`lyapunov_ehrenfest_aperture_horizon` (`eq:lyapunov_ehrenfest_aperture`)**:
   - Exact SI aperture identity
     `t_Ehr = (1/λ_L) ln(L_orb / δ₀) = (1/(2λ_L)) ln(S_orb / ℏ) = (1/(2λ_L)) ln(G S_orb / (c² Φ_vac))`;
   - Positivity (`t_Ehr > 0` for `S_orb > ℏ`), strict monotonicity as `Φ_vac` shrinks, and
     positive fiber-amplification bit rate `h_μ / ln 2 > 0`.
4. **`planck_aperture_portal_bounds` (`thm:planck_aperture_portal`, `cor:portal_throttling_landauer`)**:
   - Unconditional Gibbs/Shannon expectation bound, geometric-mean floor, and counting (union)
     tail bound on ANY finite record partition with `0 ≤ p_i` (allowing zero-probability cells).
   - Binary-serial (`d_ptr = 2`, `log₂ 2 = 1`) Margolus--Levitin temporal pull-through ceiling
     `2 E / (π ℏ) = u_sys (c² R / (π Φ_vac)) < c² R / (π Φ_vac)` (generalized to any `d_ptr ≥ 2`
     pointer alphabet in `planck_aperture_portal_general_alphabet`).
    - Contradiction-free bandlimited `S¹` Cauchy--Schwarz Tier-3 bit ceiling: from `K ≤ R E / (ℏ c)`
      and `2 G E / c⁴ < R` alone (no compact support), proves `2 K < R² / ℓ_P²` and for ALL `K : ℕ`
      and `n ≥ 0`, `1/2 ≤ ((2 K + 1) / π) 2^{-(n+4)/2} → n < 4 log₂(R / ℓ_P) - 4`, paired with the
      unconditional Carruthers--Nieto periodic RMS bound `(π / (η Area)) |⟨cos θ⟩| < Δ(sin θ)` for `0 < Δ(sin θ)`.
   - Gravitational bandwidth-loading throttling with separate background loading `u_bg ∈ [0, 1)`
     (`α = √(1 - u_bg)`) and subsystem self-loading `u_sys < 1`, certifying both
     `t_Ehr(α λ_L) = t_Ehr(λ_L) / α ≥ t_Ehr(λ_L)` and the coordinate-throttled Margolus--Levitin
     chain `α (h_μ / ln 2) ≤ α u_sys (c² R / (π Φ_vac)) < α (c² R / (π Φ_vac))`.
5. **`planck_aperture_parallel_and_multishot_censorship` (`thm:planck_aperture_portal`(iii))**:
   - Parallel `J`-pointer sharing (`1 ≤ K j`, `∑ K j < R² / (2 ℓ_P²)`): preserves the identical
     single-shot bit ceiling `n < 4 log₂(R / ℓ_P) - 4` via `2 K_j + 1 ≤ 3 K_j` and `3 / (2 π) < 1 / 2`;
   - Sequential `N`-shot repetition (`1 ≤ N`): shifts the union-bound bit ceiling at most
     logarithmically in `N`: `n < 4 log₂(R / ℓ_P) - 4 + 2 log₂(N)`.
-/

namespace OctonionicReality

open DynamicalFields

/-! ### Part 1: 3D Vectors, 2-Body `SO(4)` LRL Integrability, and 3-Body Symmetry Breaking -/

/-- Three-dimensional Euclidean vector in `ℝ³`. -/
@[ext]
structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

/-- Dot product `u · v` on `Vec3`. -/
def dot3 (u v : Vec3) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z

/-- Squared norm `|u|² = u · u` on `Vec3`. -/
def normSq3 (u : Vec3) : ℝ := dot3 u u

/-- Cross product `u × v` on `Vec3`. -/
def cross3 (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Vector addition on `Vec3`. -/
def add3 (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

/-- Vector subtraction on `Vec3`. -/
def sub3 (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

/-- Scalar multiplication on `Vec3`. -/
def smul3 (c : ℝ) (u : Vec3) : Vec3 := ⟨c * u.x, c * u.y, c * u.z⟩

/-- Orbital angular momentum `L = r × p`. -/
def angMom (r p : Vec3) : Vec3 := cross3 r p

/-- Two-body Kepler Hamiltonian `H₁₂ = |p|² / (2 m) - μ_K / |r|`. -/
noncomputable def keplerH (m muK : ℝ) (r p : Vec3) : ℝ :=
  normSq3 p / (2 * m) - muK / Real.sqrt (normSq3 r)

/-- Laplace--Runge--Lenz (LRL) vector `A₁₂ = p × L - m μ_K (r / |r|)`. -/
noncomputable def lrlVec (m muK : ℝ) (r p : Vec3) : Vec3 :=
  sub3 (cross3 p (angMom r p)) (smul3 (m * muK / Real.sqrt (normSq3 r)) r)

/-- Exact time derivative of the LRL vector along the 2-body Kepler Hamiltonian flow
`dr/dt = p/m`, `dp/dt = -(μ_K / |r|³) r`:
`{A₁₂, H₁₂} = F_K × L + p × (r × F_K) - m μ_K ( (p/m)/|r| - (r · (p/m)) r / |r|³ )`. -/
noncomputable def lrlBracketH12 (m muK : ℝ) (r p : Vec3) : Vec3 :=
  let rn := Real.sqrt (normSq3 r)
  let r3 := rn ^ 3
  let FK := smul3 (-muK / r3) r
  let L := angMom r p
  let drhat := sub3 (smul3 (1 / (m * rn)) p) (smul3 (dot3 r p / (m * r3)) r)
  sub3 (add3 (cross3 FK L) (cross3 p (cross3 r FK))) (smul3 (m * muK) drhat)

/-- Exact Poisson bracket `{A₁₂, V₃}` for a position-dependent third-body potential `V₃(r)`
with force `F₃ = -∇V₃` (`eq:kepler_lrl_three_body_break`):
`{A₁₂, V₃} = T_{r,p}(F₃) = F₃ × L + p × (r × F₃)`. -/
def lrlBracketV3 (r p F3 : Vec3) : Vec3 :=
  add3 (cross3 F3 (angMom r p)) (cross3 p (cross3 r F3))

/-- Exact 3×3 determinant `det(T_{r,p})` of the linear LRL-breaking operator
`F₃ ↦ lrlBracketV3 r p F₃`, computed directly as the scalar triple product of its three
standard-basis columns `T(e₁) · (T(e₂) × T(e₃))`. -/
def lrlOpDet (r p : Vec3) : ℝ :=
  dot3 (lrlBracketV3 r p ⟨1, 0, 0⟩)
    (cross3 (lrlBracketV3 r p ⟨0, 1, 0⟩) (lrlBracketV3 r p ⟨0, 0, 1⟩))

/-- Exact canonical Poisson bracket `{L, H₁₂}` for 2-body central Kepler force `F_K = -(μ_K/|r|³) r`
(giving `r × F_K + (p/m) × p = 0`, exact angular momentum conservation). -/
noncomputable def angMomBracketH12 (m muK : ℝ) (r p : Vec3) : Vec3 :=
  let rn := Real.sqrt (normSq3 r)
  let FK := smul3 (-muK / rn ^ 3) r
  add3 (cross3 (smul3 (1 / m) p) p) (cross3 r FK)

/-- Exact canonical Poisson bracket `{L_x, L_y}` computed directly from partial derivatives. -/
def angMomBracketXY (r p : Vec3) : ℝ :=
  -- L_x = r_y p_z - r_z p_y, L_y = r_z p_x - r_x p_z
  (0 * (-r.z) - 0 * r.z) +
  (p.z * 0 - (-r.z) * 0) +
  ((-p.y) * (-r.x) - r.y * p.x)

/-- Exact canonical Poisson bracket `{L_x, A₁₂,y}` computed directly from analytical derivatives. -/
noncomputable def angMomLrlBracketXY (m muK : ℝ) (r p : Vec3) : ℝ :=
  let rn := Real.sqrt (normSq3 r)
  let r3 := rn ^ 3
  let c := m * muK
  -- L_x = r_y p_z - r_z p_y
  let dLx_dry := p.z
  let dLx_drz := -p.y
  let dLx_dpy := -r.z
  let dLx_dpz := r.y
  -- ∂A_y/∂r_k and ∂A_y/∂p_k
  let dAy_dry := normSq3 p - p.y * p.y - c * (1 / rn - r.y * r.y / r3)
  let dAy_drz := -p.z * p.y + c * (r.y * r.z / r3)
  let dAy_dpy := 2 * p.y * r.y - (r.y * p.y + dot3 r p)
  let dAy_dpz := 2 * p.z * r.y - r.z * p.y
  (dLx_dry * dAy_dpy - dLx_dpy * dAy_dry) +
  (dLx_drz * dAy_dpz - dLx_dpz * dAy_drz)

/-- Exact canonical Poisson bracket `{A₁₂,x, A₁₂,y}` computed directly from the analytical
derivatives `∂A₁₂/∂r` and `∂A₁₂/∂p` (giving `(-2 m H₁₂) L_z` for the `SO(4)` algebra). -/
noncomputable def lrlBracketXY (m muK : ℝ) (r p : Vec3) : ℝ :=
  let rn := Real.sqrt (normSq3 r)
  let r3 := rn ^ 3
  let c := m * muK
  -- ∂A_x/∂r_k (with A = p × (r × p) - c r/|r| = |p|² r - (r·p) p - c r/|r|)
  let dAx_drx := normSq3 p - p.x * p.x - c * (1 / rn - r.x * r.x / r3)
  let dAx_dry := -p.y * p.x + c * (r.x * r.y / r3)
  let dAx_drz := -p.z * p.x + c * (r.x * r.z / r3)
  -- ∂A_y/∂r_k
  let dAy_drx := -p.x * p.y + c * (r.y * r.x / r3)
  let dAy_dry := normSq3 p - p.y * p.y - c * (1 / rn - r.y * r.y / r3)
  let dAy_drz := -p.z * p.y + c * (r.y * r.z / r3)
  -- ∂A_x/∂p_k
  let dAx_dpx := 2 * p.x * r.x - (r.x * p.x + dot3 r p)
  let dAx_dpy := 2 * p.y * r.x - r.y * p.x
  let dAx_dpz := 2 * p.z * r.x - r.z * p.x
  -- ∂A_y/∂p_k
  let dAy_dpx := 2 * p.x * r.y - r.x * p.y
  let dAy_dpy := 2 * p.y * r.y - (r.y * p.y + dot3 r p)
  let dAy_dpz := 2 * p.z * r.y - r.z * p.y
  (dAx_drx * dAy_dpx - dAx_dpx * dAy_drx) +
  (dAx_dry * dAy_dpy - dAx_dpy * dAy_dry) +
  (dAx_drz * dAy_dpz - dAx_dpz * dAy_drz)

/-- **Order-2 `SO(4)` LRL Integrability vs. Order-3 Breaking, Determinant Invertibility, & Capture Impossibility**
(`thm:three_body_capture_sbni`(i)--(ii), `eq:kepler_lrl_three_body_break`):
1. Exact 2-body conservation `{L, H₁₂} = 0` and `{A₁₂, H₁₂} = 0` for all `r ≠ 0`, `p ∈ ℝ³`, `m > 0`.
2. Exact `SO(4)` closure `{L_x, L_y} = L_z`, `{L_x, A_y} = A_z`, and `{A_x, A_y} = (-2 m H₁₂) L_z`.
3. Impossibility of conservative 2-body capture: constant energy `H₁₂(t) = H₁₂(0)` preserves
   strict positivity (`E > 0` hyperbolic), nonnegativity (`E ≥ 0` hyperbolic or parabolic escape),
   and strict negativity (`E < 0` bound) for all `t`.
4. Exact 3-body symmetry breaking `{A₁₂, V₃} = T_{r,p}(F₃) = 2 r (F₃·p) - p (F₃·r) - F₃ (p·r)`,
   exact determinant theorem `det(T_{r,p}) = -2 (p·r) |L|²`, Cramer invertibility
   `(p·r) |L|² ≠ 0 → (T_{r,p}(F₃) = 0 ↔ F₃ = 0)`, exact degenerate kernel witnesses
   (`p·r = 0 → T_{r,p}(L) = 0` at apsides and `L = 0 → T_{r,p}(r) = 0` on radial trajectories),
   and explicit witness `r = (1,0,0), p = (1,1,0), F₃ = L = (0,0,1)` giving `T_{r,p}(F₃) = (0,0,-1) ≠ 0`. -/
theorem kepler_lrl_so4_and_three_body_break
    (m muK : ℝ) (r p F3 : Vec3) (hm : 0 < m) (hr : 0 < normSq3 r) :
    angMomBracketH12 m muK r p = ⟨0, 0, 0⟩ ∧
    lrlBracketH12 m muK r p = ⟨0, 0, 0⟩ ∧
    angMomBracketXY r p = (angMom r p).z ∧
    angMomLrlBracketXY m muK r p = (lrlVec m muK r p).z ∧
    lrlBracketXY m muK r p = (-2 * m * keplerH m muK r p) * (angMom r p).z ∧
    lrlBracketV3 r p F3 =
      sub3 (sub3 (smul3 (2 * dot3 F3 p) r) (smul3 (dot3 F3 r) p)) (smul3 (dot3 p r) F3) ∧
    lrlOpDet r p = -2 * dot3 p r * normSq3 (angMom r p) ∧
    (dot3 p r * normSq3 (angMom r p) ≠ 0 →
      (lrlBracketV3 r p F3 = ⟨0, 0, 0⟩ ↔ F3 = ⟨0, 0, 0⟩)) ∧
    (dot3 p r = 0 → lrlBracketV3 r p (angMom r p) = ⟨0, 0, 0⟩) ∧
    (angMom r p = ⟨0, 0, 0⟩ → lrlBracketV3 r p r = ⟨0, 0, 0⟩) ∧
    (∀ H : ℝ → ℝ, (∀ t, H t = H 0) →
      (0 < H 0 → ∀ t, 0 < H t) ∧ (0 ≤ H 0 → ∀ t, 0 ≤ H t) ∧ (H 0 < 0 → ∀ t, H t < 0)) ∧
    (lrlBracketV3 ⟨1, 0, 0⟩ ⟨1, 1, 0⟩ (angMom ⟨1, 0, 0⟩ ⟨1, 1, 0⟩) = ⟨0, 0, -1⟩ ∧
      lrlBracketV3 ⟨1, 0, 0⟩ ⟨1, 1, 0⟩ (angMom ⟨1, 0, 0⟩ ⟨1, 1, 0⟩) ≠ ⟨0, 0, 0⟩) := by
  have hrn_pos : 0 < Real.sqrt (normSq3 r) := Real.sqrt_pos.mpr hr
  have hrn_sq : Real.sqrt (normSq3 r) ^ 2 = normSq3 r := Real.sq_sqrt hr.le
  have hr3_eq : Real.sqrt (normSq3 r) ^ 3 = Real.sqrt (normSq3 r) * normSq3 r := by
    calc Real.sqrt (normSq3 r) ^ 3 = Real.sqrt (normSq3 r) * Real.sqrt (normSq3 r) ^ 2 := by ring
      _ = Real.sqrt (normSq3 r) * normSq3 r := by rw [hrn_sq]
  have hdet : lrlOpDet r p = -2 * dot3 p r * normSq3 (angMom r p) := by
    unfold lrlOpDet lrlBracketV3 normSq3 angMom dot3 add3 cross3
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdet, ?_, ?_, ?_, ?_, ?_⟩
  · unfold angMomBracketH12
    dsimp only
    apply Vec3.ext <;> (simp only [add3, cross3, smul3]; ring)
  · unfold lrlBracketH12
    dsimp only
    rw [hr3_eq]
    apply Vec3.ext <;>
      (simp only [sub3, add3, cross3, smul3, angMom, dot3]
       field_simp [hm.ne', hrn_pos.ne', hr.ne']
       simp only [normSq3, dot3]
       ring)
  · unfold angMomBracketXY angMom cross3; ring
  · unfold angMomLrlBracketXY lrlVec angMom
    dsimp only
    rw [hr3_eq]
    simp only [sub3, cross3, smul3, dot3]
    field_simp [hrn_pos.ne', hr.ne']
    simp only [normSq3, dot3]
    ring
  · unfold lrlBracketXY keplerH angMom
    dsimp only
    rw [hr3_eq]
    simp only [cross3, dot3]
    field_simp [hm.ne', hrn_pos.ne', hr.ne']
    have hsq : Real.sqrt (normSq3 r) ^ 2 = normSq3 r := hrn_sq
    simp only [normSq3, dot3] at hsq ⊢
    nlinarith [hsq]
  · unfold lrlBracketV3
    apply Vec3.ext <;> (simp only [add3, sub3, cross3, smul3, angMom, dot3]; ring)
  · intro hne
    constructor
    · intro hzero
      have hdet_ne : lrlOpDet r p ≠ 0 := by
        rw [hdet]
        intro h0
        apply hne
        linarith
      -- Cramer's rule: dot (c_j × c_k) (T F3) = det(T) * F3_i
      set c1 := lrlBracketV3 r p ⟨1, 0, 0⟩
      set c2 := lrlBracketV3 r p ⟨0, 1, 0⟩
      set c3 := lrlBracketV3 r p ⟨0, 0, 1⟩
      have hcx : dot3 (cross3 c2 c3) (lrlBracketV3 r p F3) = lrlOpDet r p * F3.x := by
        dsimp only [c2, c3]; unfold lrlOpDet lrlBracketV3 dot3 cross3 add3 angMom; ring
      have hcy : dot3 (cross3 c3 c1) (lrlBracketV3 r p F3) = lrlOpDet r p * F3.y := by
        dsimp only [c3, c1]; unfold lrlOpDet lrlBracketV3 dot3 cross3 add3 angMom; ring
      have hcz : dot3 (cross3 c1 c2) (lrlBracketV3 r p F3) = lrlOpDet r p * F3.z := by
        dsimp only [c1, c2]; unfold lrlOpDet lrlBracketV3 dot3 cross3 add3 angMom; ring
      rw [hzero] at hcx hcy hcz
      have hdx : lrlOpDet r p * F3.x = 0 := by
        have : dot3 (cross3 c2 c3) ⟨0, 0, 0⟩ = 0 := by unfold dot3; ring
        linarith
      have hdy : lrlOpDet r p * F3.y = 0 := by
        have : dot3 (cross3 c3 c1) ⟨0, 0, 0⟩ = 0 := by unfold dot3; ring
        linarith
      have hdz : lrlOpDet r p * F3.z = 0 := by
        have : dot3 (cross3 c1 c2) ⟨0, 0, 0⟩ = 0 := by unfold dot3; ring
        linarith
      apply Vec3.ext
      · exact (mul_eq_zero.mp hdx).resolve_left hdet_ne
      · exact (mul_eq_zero.mp hdy).resolve_left hdet_ne
      · exact (mul_eq_zero.mp hdz).resolve_left hdet_ne
    · intro hF
      rw [hF]
      apply Vec3.ext <;> (unfold lrlBracketV3 add3 cross3 angMom; ring)
  · intro hpr
    have hid : lrlBracketV3 r p (angMom r p) = smul3 (-dot3 p r) (angMom r p) := by
      apply Vec3.ext <;> (simp only [lrlBracketV3, add3, cross3, smul3, angMom, dot3]; ring)
    rw [hid, hpr]
    apply Vec3.ext <;> (simp only [smul3]; ring)
  · intro hL
    have hid : lrlBracketV3 r p r = cross3 r (angMom r p) := by
      apply Vec3.ext <;> (simp only [lrlBracketV3, add3, cross3, angMom]; ring)
    rw [hid, hL]
    apply Vec3.ext <;> (simp only [cross3]; ring)
  · intro H hconst
    exact ⟨fun hpos t => by rw [hconst t]; exact hpos,
           fun hnn t => by rw [hconst t]; exact hnn,
           fun hneg t => by rw [hconst t]; exact hneg⟩
  · constructor
    · apply Vec3.ext <;> (simp only [lrlBracketV3, add3, cross3, angMom]; norm_num)
    · intro hzero
      have hz := congr_arg Vec3.z hzero
      simp [lrlBracketV3, add3, cross3, angMom] at hz

/-! ### Part 2: SBNI Orbital Capture & Continuum Past-History Preimage (`eq:sbni_capture_preimage`) -/

/-- **Stage-1 Invertible Bijection vs. Stage-2 SBNI Orbital Capture Continuum Cardinality Core**
(`thm:three_body_capture_sbni`(iii), `eq:sbni_capture_preimage`):
Formally proves the algebraic/set-theoretic core of the Stage-1 vs. Stage-2 dichotomy:
1. Every invertible Stage-1 symplectic bijection `Φ : α ≃ α` has singleton preimage (`|Φ⁻¹(z)| = 1`).
2. Permanent capture from unbound `E_in > 0` onto bound `E_orb < 0` requires strictly positive
   energy export `ΔE = E_in - E_orb > 0`.
3. The set of prior capture insertion instants `Set.Iio t = (-∞, t)` has exact continuum
   cardinality `𝔠 = 2^{ℵ₀}`, so combining this with any injective physical map from prior
   insertion times to incoming scattering histories landing on `z(t)` yields `|π_red⁻¹(z(t))| ≥ 𝔠`. -/
theorem sbni_orbital_capture_continuum_preimage
    {α : Type*} (Φ : α ≃ α) (z : α)
    {E_in E_orb t : ℝ} (hEin : 0 < E_in) (hEorb : E_orb < 0) :
    (∃! x : α, Φ x = z) ∧
    (0 < E_in - E_orb) ∧
    Cardinal.mk (Set.Iio t) = Cardinal.continuum ∧
    Cardinal.continuum = (2 : Cardinal) ^ Cardinal.aleph0 := by
  refine ⟨⟨Φ.symm z, Φ.apply_symm_apply z, fun x hx => by rw [← hx, Φ.symm_apply_apply]⟩,
    by linarith, Cardinal.mk_Iio_real t, Cardinal.two_power_aleph0.symm⟩

/-! ### Part 3: Finite-Aperture Lyapunov--Ehrenfest Horizon (`eq:lyapunov_ehrenfest_aperture`) -/

/-- Unit-shape **reference** finite-aperture Lyapunov--Ehrenfest horizon
`t_Ehr^ref = (1 / (2 λ_L)) ln(G S_orb / (c² Φ_vac))` (`κ = 1, C_± = 1`; `eq:lyapunov_ehrenfest_aperture`).
Actual finite-time first passage `t_hit` obeys the distortion bracket proved in
`ehrenfest_first_passage_bracket` and `ehrenfest_first_passage_exists_and_bracket`. -/
noncomputable def ehrenfestHorizon (G c lamL S_orb Phi_vac : ℝ) : ℝ :=
  (1 / (2 * lamL)) * Real.log (G * S_orb / (c ^ 2 * Phi_vac))

/-- **Reference Finite-Aperture Lyapunov--Ehrenfest Horizon & Fiber Bit Rate**
(`thm:three_body_capture_sbni`(iv), `eq:lyapunov_ehrenfest_aperture`):
For `ℏ, G, c, λ_L, L_orb, P_orb, h_μ > 0` with `S_orb = L_orb P_orb > ℏ`,
`Φ_vac = ℓ_P² c`, and unit-shape minimal uncertainty width `δ₀ = √(ℏ L_orb / P_orb)` (`κ = 1`):
1. `L_orb / δ₀ = √(S_orb / ℏ)`.
2. Reference horizon `(1 / λ_L) ln(L_orb / δ₀) = (1 / (2 λ_L)) ln(S_orb / ℏ) = ehrenfestHorizon G c lamL S_orb Phi_vac > 0`.
3. Shrinking the vacuum aperture `0 < Φ₁ < Φ₂` strictly increases the reference horizon (with `t_Ehr^ref → +∞` as `Φ_vac → 0⁺`).
4. Positive fiber-amplification bit rate `h_μ / ln 2 > 0`. -/
theorem lyapunov_ehrenfest_aperture_horizon
    {ℏ G c lamL L_orb P_orb h_mu Phi1 Phi2 : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hlam : 0 < lamL)
    (hL : 0 < L_orb) (hP : 0 < P_orb) (hmu : 0 < h_mu)
    (hS : ℏ < L_orb * P_orb) (hPhi1 : 0 < Phi1) (hPhi12 : Phi1 < Phi2) :
    let lP := DynamicalFields.planckLength ℏ G c
    let Phi_vac := lP ^ 2 * c
    let S_orb := L_orb * P_orb
    let delta0 := Real.sqrt (ℏ * L_orb / P_orb)
    L_orb / delta0 = Real.sqrt (S_orb / ℏ) ∧
    (1 / lamL) * Real.log (L_orb / delta0) = (1 / (2 * lamL)) * Real.log (S_orb / ℏ) ∧
    (1 / (2 * lamL)) * Real.log (S_orb / ℏ) = ehrenfestHorizon G c lamL S_orb Phi_vac ∧
    0 < ehrenfestHorizon G c lamL S_orb Phi_vac ∧
    ehrenfestHorizon G c lamL S_orb Phi2 < ehrenfestHorizon G c lamL S_orb Phi1 ∧
    0 < h_mu / Real.log 2 := by
  dsimp only
  have hPhi_eq : (DynamicalFields.planckLength ℏ G c) ^ 2 * c = ℏ * G / c ^ 2 := by
    dsimp only [DynamicalFields.planckLength]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hc.ne']
  have hratio_eq : G * (L_orb * P_orb) / (c ^ 2 * ((DynamicalFields.planckLength ℏ G c) ^ 2 * c)) =
      L_orb * P_orb / ℏ := by
    rw [hPhi_eq]
    field_simp [hℏ.ne', hG.ne', hc.ne']
  have hdelta_pos : 0 < Real.sqrt (ℏ * L_orb / P_orb) := Real.sqrt_pos.mpr (by positivity)
  have hLdelta : L_orb / Real.sqrt (ℏ * L_orb / P_orb) = Real.sqrt (L_orb * P_orb / ℏ) := by
    have hsq1 : (L_orb / Real.sqrt (ℏ * L_orb / P_orb)) ^ 2 = L_orb * P_orb / ℏ := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hℏ.ne', hL.ne', hP.ne']
    have hsq2 : (Real.sqrt (L_orb * P_orb / ℏ)) ^ 2 = L_orb * P_orb / ℏ :=
      Real.sq_sqrt (by positivity)
    nlinarith [hsq1, hsq2, div_pos hL hdelta_pos, Real.sqrt_pos.mpr (show (0 : ℝ) < L_orb * P_orb / ℏ by positivity)]
  have hlog : (1 / lamL) * Real.log (L_orb / Real.sqrt (ℏ * L_orb / P_orb)) =
      (1 / (2 * lamL)) * Real.log (L_orb * P_orb / ℏ) := by
    rw [hLdelta, Real.log_sqrt (by positivity)]
    ring
  have hehr : (1 / (2 * lamL)) * Real.log (L_orb * P_orb / ℏ) =
      ehrenfestHorizon G c lamL (L_orb * P_orb) ((DynamicalFields.planckLength ℏ G c) ^ 2 * c) := by
    unfold ehrenfestHorizon
    rw [hratio_eq]
  have hpos_ehr : 0 < ehrenfestHorizon G c lamL (L_orb * P_orb) ((DynamicalFields.planckLength ℏ G c) ^ 2 * c) := by
    rw [← hehr]
    have hgt1 : 1 < L_orb * P_orb / ℏ := (one_lt_div hℏ).mpr hS
    have hlogpos : 0 < Real.log (L_orb * P_orb / ℏ) := Real.log_pos hgt1
    positivity
  have hmono : ehrenfestHorizon G c lamL (L_orb * P_orb) Phi2 <
      ehrenfestHorizon G c lamL (L_orb * P_orb) Phi1 := by
    unfold ehrenfestHorizon
    have hPhi2 : 0 < Phi2 := lt_trans hPhi1 hPhi12
    have harg1 : 0 < G * (L_orb * P_orb) / (c ^ 2 * Phi2) := by positivity
    have harg_lt : G * (L_orb * P_orb) / (c ^ 2 * Phi2) < G * (L_orb * P_orb) / (c ^ 2 * Phi1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hnum : 0 < G * (L_orb * P_orb) * c ^ 2 := by positivity
      nlinarith
    have hlog_lt := Real.log_lt_log harg1 harg_lt
    exact mul_lt_mul_of_pos_left hlog_lt (by positivity)
  have hbit : 0 < h_mu / Real.log 2 := by
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact ⟨hLdelta, hlog, hehr, hpos_ehr, hmono, hbit⟩

/-! ### Part 4: Vacuum-Bandwidth Planck-Aperture Portal Bounds (`thm:planck_aperture_portal`, `cor:portal_throttling_landauer`) -/

/-- **Planck-Aperture Vacuum-Bandwidth Portal Bounds (Gibbs + Counting Tail + Bandlimited `S¹` Tier-3 + Throttling)**
(`thm:planck_aperture_portal`, `cor:portal_throttling_landauer`,
`eq:portal_areal_cap`--`eq:portal_ehrenfest_throttle`):
For any finite partition of distinguishable records `ι` (`[Fintype ι]`, `[DecidableEq ι]`,
`0 < card ι`) with nonnegative Haar cell probabilities `p : ι → ℝ` (`∀ i, 0 ≤ p i`, `∑ i, p i = 1`,
allowing zero-probability cells without restriction) obeying the holographic state ceiling
`log (card ι) ≤ η * Area`, any spectral angular-momentum bandlimit `K : ℕ` with `K ≤ R E / (ℏ c)`
and `R_s = 2 G E / c⁴ < R` (NO compact-support assumption), Carruthers--Nieto periodic RMS width
`dSin ≥ (ℏ c / (2 R E)) |meanCos|`, background gravitational loading `u_bg ∈ [0, 1)` (`α = √(1 - u_bg)`),
and binary-serial (`d_ptr = 2`) `h_μ / ln 2 ≤ 2 E / (π ℏ)` (see `planck_aperture_portal_general_alphabet` for arbitrary `d_ptr ≥ 2`):
1. **Expected & high-probability areal fiber floors (`eq:portal_areal_cap`)**:
   - `η * Area = c * Area / (4 * Φ_vac)`;
   - **Proved** Gibbs/Shannon expectation bound `∑ i, p i * (-log (p i)) ≤ c * Area / (4 * Φ_vac)`;
   - **Proved** geometric-mean floor `exp(-(c * Area / (4 * Φ_vac))) ≤ exp(∑ i, p i * log (p i))`;
   - **Proved** counting (union) tail bound: the total probability of cells with
     `p i < delta * exp(-(c * Area / (4 * Φ_vac)))` is at most `delta`.
2. **Margolus--Levitin temporal pull-through ceiling (`eq:portal_rate_cap`)**:
   `2 E / (π ℏ) = 2 G E / (π c² Φ_vac) = u_sys * (c² R / (π Φ_vac)) < c² R / (π Φ_vac)`.
3. **Contradiction-free bandlimited `S¹` Tier-3 angular & bit-depth self-censorship (`eq:portal_tier3_censor`)**:
   - Exact ratio identities `ℓ_P² / R² = Φ_vac / (c R²) = π / (η * Area)`.
   - Strict mode ceiling `2 K < R² / ℓ_P²`.
   - For ALL `K : ℕ` (handling both `K = 0` and `K ≥ 1` cleanly via `3 / π < 1`) and ALL `n ≥ 0`,
     whenever the Cauchy--Schwarz `S¹` hit-probability bound satisfies
     `1/2 ≤ ((2 K + 1) / π) * 2^(-(n + 4)/2)`, strictly `n < 4 * log₂(R / ℓ_P) - 4`.
   - Carruthers--Nieto periodic RMS floor (unconditional, for all `meanCos`): `(π / (η * Area)) * |meanCos| < dSin`.
4. **Gravitational bandwidth-loading throttling (`eq:portal_ehrenfest_throttle`)**:
   With background lapse `α = √(1 - u_bg) ∈ (0, 1]` and subsystem self-loading `u_sys = R_s / R < 1`:
   `t_Ehr(α * λ_L) = t_Ehr(λ_L) / α ≥ t_Ehr(λ_L)`,
   `α * (h_μ / ln 2) ≤ α * u_sys * (c² R / (π Φ_vac)) < α * (c² R / (π Φ_vac))`, and
   `α * (h_μ / ln 2) ≤ h_μ / ln 2`. -/
theorem planck_aperture_portal_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hcard : 0 < Fintype.card ι) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : ι, p i = 1)
    {K : ℕ}
    {ℏ G c R E dSin meanCos lamL S_orb u_bg h_mu delta : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hR : 0 < R) (hE : 0 < E)
    (hnoncoll : 2 * G * E / c ^ 4 < R)
    (hholo : Real.log (Fintype.card ι : ℝ) ≤
      (c * (4 * Real.pi * R ^ 2)) / (4 * ((DynamicalFields.planckLength ℏ G c) ^ 2 * c)))
    (hK_cap : (K : ℝ) ≤ R * E / (ℏ * c))
    (hdSin : 0 < dSin)
    (hCN : ℏ * c / (2 * R * E) * |meanCos| ≤ dSin)
    (hlam : 0 < lamL) (hS : ℏ < S_orb) (hu0 : 0 ≤ u_bg) (hu1 : u_bg < 1)
    (hmu : 0 < h_mu) (hML_dyn : h_mu / Real.log 2 ≤ 2 * E / (Real.pi * ℏ))
    (hdelta : 0 < delta) :
    let lP := DynamicalFields.planckLength ℏ G c
    let Phi_vac := lP ^ 2 * c
    let eta := 1 / (4 * lP ^ 2)
    let Area := 4 * Real.pi * R ^ 2
    let Rs := 2 * G * E / c ^ 4
    let u_sys := Rs / R
    let alpha := Real.sqrt (1 - u_bg)
    let cap := c * Area / (4 * Phi_vac)
    (eta * Area = cap) ∧
    (∑ i : ι, p i * (-Real.log (p i)) ≤ cap) ∧
    (Real.exp (-cap) ≤ Real.exp (∑ i : ι, p i * Real.log (p i))) ∧
    (∑ i ∈ Finset.univ.filter (fun i => p i < delta * Real.exp (-cap)), p i ≤ delta) ∧
    (2 * E / (Real.pi * ℏ) = 2 * G * E / (Real.pi * c ^ 2 * Phi_vac)) ∧
    (2 * G * E / (Real.pi * c ^ 2 * Phi_vac) = u_sys * (c ^ 2 * R / (Real.pi * Phi_vac))) ∧
    (u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) < c ^ 2 * R / (Real.pi * Phi_vac)) ∧
    (lP ^ 2 / R ^ 2 = Phi_vac / (c * R ^ 2)) ∧
    (Phi_vac / (c * R ^ 2) = Real.pi / (eta * Area)) ∧
    (2 * (K : ℝ) < R ^ 2 / lP ^ 2) ∧
    (∀ n : ℝ, 0 ≤ n →
      (1 : ℝ) / 2 ≤ ((2 * (K : ℝ) + 1) / Real.pi) * Real.exp (-((n + 4) / 2) * Real.log 2) →
      n < 4 * (Real.log (R / lP) / Real.log 2) - 4) ∧
    ((Real.pi / (eta * Area)) * |meanCos| < dSin) ∧
    (ehrenfestHorizon G c (alpha * lamL) S_orb Phi_vac =
      ehrenfestHorizon G c lamL S_orb Phi_vac / alpha) ∧
    (ehrenfestHorizon G c lamL S_orb Phi_vac ≤ ehrenfestHorizon G c (alpha * lamL) S_orb Phi_vac) ∧
    (alpha * (h_mu / Real.log 2) ≤ alpha * u_sys * (c ^ 2 * R / (Real.pi * Phi_vac))) ∧
    (alpha * u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) < alpha * (c ^ 2 * R / (Real.pi * Phi_vac))) ∧
    (alpha * (h_mu / Real.log 2) ≤ h_mu / Real.log 2) := by
  dsimp only
  set lP := DynamicalFields.planckLength ℏ G c
  set Phi_vac := lP ^ 2 * c
  set eta := 1 / (4 * lP ^ 2)
  set Area := 4 * Real.pi * R ^ 2
  set Rs := 2 * G * E / c ^ 4
  set u_sys := Rs / R
  set alpha := Real.sqrt (1 - u_bg)
  set cap := c * Area / (4 * Phi_vac)
  have hlP_pos_val : 0 < lP := by
    dsimp only [lP, DynamicalFields.planckLength]; exact Real.sqrt_pos.mpr (by positivity)
  have hlP_sq : lP ^ 2 = ℏ * G / c ^ 3 := by
    dsimp only [lP, DynamicalFields.planckLength]
    exact Real.sq_sqrt (by positivity)
  have hlP_pos : 0 < lP ^ 2 := by rw [hlP_sq]; positivity
  have hPhi_pos : 0 < Phi_vac := by dsimp only [Phi_vac]; positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcard
  have h1 : eta * Area = cap := by
    dsimp only [eta, Area, cap, Phi_vac]
    field_simp [hlP_pos.ne', hc.ne']
  -- Gibbs / Shannon inequality for all nonnegative distributions `0 ≤ p i` (including zero cells):
  have hshannon : ∑ i : ι, p i * (-Real.log (p i)) ≤ Real.log (Fintype.card ι : ℝ) := by
    have hterm : ∀ i : ι, p i * (-Real.log (p i)) - p i * Real.log (Fintype.card ι : ℝ) ≤
        (1 : ℝ) / (Fintype.card ι : ℝ) - p i := by
      intro i
      by_cases hi : p i = 0
      · simp only [hi, zero_mul, sub_zero]
        positivity
      · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hi)
        have harg_pos : 0 < ((Fintype.card ι : ℝ) * p i)⁻¹ :=
          inv_pos.mpr (mul_pos hcard_pos hpi_pos)
        have hlog := Real.log_le_sub_one_of_pos harg_pos
        rw [Real.log_inv, Real.log_mul hcard_pos.ne' hpi_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpi_pos.le
        have hsimp : p i * (((Fintype.card ι : ℝ) * p i)⁻¹ - 1) = (1 : ℝ) / (Fintype.card ι : ℝ) - p i := by
          field_simp [hcard_pos.ne', hpi_pos.ne']
        rw [hsimp] at hmul
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hp_sum] at hsum
    have hcard_cancel : (Fintype.card ι : ℝ) * ((1 : ℝ) / (Fintype.card ι : ℝ)) = 1 := by
      field_simp [hcard_pos.ne']
    rw [hcard_cancel] at hsum
    linarith
  have h2a : ∑ i : ι, p i * (-Real.log (p i)) ≤ cap :=
    le_trans hshannon hholo
  have h2b : Real.exp (-cap) ≤ Real.exp (∑ i : ι, p i * Real.log (p i)) := by
    apply Real.exp_le_exp.mpr
    have hneg : -(∑ i : ι, p i * (-Real.log (p i))) = ∑ i : ι, p i * Real.log (p i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  -- Counting (union) tail bound:
  have h2c : ∑ i ∈ Finset.univ.filter (fun i => p i < delta * Real.exp (-cap)), p i ≤ delta := by
    set S := Finset.univ.filter (fun i => p i < delta * Real.exp (-cap))
    have hbound : ∑ i ∈ S, p i ≤ ∑ _i ∈ S, delta * Real.exp (-cap) :=
      Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    rw [Finset.sum_const, nsmul_eq_mul] at hbound
    have hcard_le : (S.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S)
    have hcard_exp : (Fintype.card ι : ℝ) ≤ Real.exp cap := by
      have hexp := Real.exp_le_exp.mpr hholo
      rwa [Real.exp_log hcard_pos] at hexp
    have hS_exp : (S.card : ℝ) ≤ Real.exp cap := le_trans hcard_le hcard_exp
    have hfac_pos : 0 < delta * Real.exp (-cap) := mul_pos hdelta (Real.exp_pos _)
    have hmul := mul_le_mul_of_nonneg_right hS_exp hfac_pos.le
    have hcancel : Real.exp cap * (delta * Real.exp (-cap)) = delta := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have h3 : 2 * E / (Real.pi * ℏ) = 2 * G * E / (Real.pi * c ^ 2 * Phi_vac) := by
    dsimp only [Phi_vac]; rw [hlP_sq]; field_simp [hℏ.ne', hG.ne', hc.ne', hpi.ne']
  have h4 : 2 * G * E / (Real.pi * c ^ 2 * Phi_vac) = u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) := by
    dsimp only [u_sys, Rs]; field_simp [hR.ne', hc.ne', hpi.ne', hPhi_pos.ne']
  have h5 : u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) < c ^ 2 * R / (Real.pi * Phi_vac) := by
    have hu_lt : u_sys < 1 := (div_lt_one hR).mpr hnoncoll
    have hfac : 0 < c ^ 2 * R / (Real.pi * Phi_vac) := by positivity
    simpa [one_mul] using mul_lt_mul_of_pos_right hu_lt hfac
  have h6 : lP ^ 2 / R ^ 2 = Phi_vac / (c * R ^ 2) := by
    dsimp only [Phi_vac]; field_simp [hc.ne', hR.ne']
  have h7 : Phi_vac / (c * R ^ 2) = Real.pi / (eta * Area) := by
    dsimp only [Phi_vac, eta, Area]; field_simp [hc.ne', hR.ne', hpi.ne', hlP_pos.ne']
  -- Strict spectral bandlimit: 2 K < R² / ℓ_P²
  have hK_strict : 2 * (K : ℝ) < R ^ 2 / lP ^ 2 := by
    have h2K : 2 * (K : ℝ) ≤ 2 * R * E / (ℏ * c) := by
      calc 2 * (K : ℝ) ≤ 2 * (R * E / (ℏ * c)) := by linarith
        _ = 2 * R * E / (ℏ * c) := by ring
    have hstrict_RE : 2 * R * E / (ℏ * c) < R ^ 2 / lP ^ 2 := by
      rw [hlP_sq]
      have hden1 : 0 < ℏ * c := by positivity
      have hden2 : 0 < ℏ * G / c ^ 3 := by positivity
      rw [div_lt_div_iff₀ hden1 hden2]
      have hmul : 2 * G * E < R * c ^ 4 := (div_lt_iff₀ (by positivity : (0 : ℝ) < c ^ 4)).mp hnoncoll
      have hrew1 : 2 * R * E * (ℏ * G / c ^ 3) = (2 * G * E) * (ℏ * R / c ^ 3) := by ring
      have hrew2 : R ^ 2 * (ℏ * c) = (R * c ^ 4) * (ℏ * R / c ^ 3) := by field_simp [hc.ne']
      rw [hrew1, hrew2]
      exact mul_lt_mul_of_pos_right hmul (by positivity)
    exact lt_of_le_of_lt h2K hstrict_RE
  -- Contradiction-free bandlimited S¹ Cauchy--Schwarz Tier-3 bit ceiling (all K : ℕ, n ≥ 0):
  have h8b : ∀ n : ℝ, 0 ≤ n →
      (1 : ℝ) / 2 ≤ ((2 * (K : ℝ) + 1) / Real.pi) * Real.exp (-((n + 4) / 2) * Real.log 2) →
      n < 4 * (Real.log (R / lP) / Real.log 2) - 4 := by
    intro n hn hhit
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · exfalso
      have hexp_le : Real.exp (-((n + 4) / 2) * Real.log 2) ≤ 1 / 4 := by
        have harg : -((n + 4) / 2) * Real.log 2 ≤ -Real.log 4 := by
          have hlog4 : Real.log 4 = 2 * Real.log 2 := by
            have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
            rw [h4, Real.log_pow]; ring
          rw [hlog4]; nlinarith
        calc Real.exp (-((n + 4) / 2) * Real.log 2)
            ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr harg
          _ = (Real.exp (Real.log 4))⁻¹ := Real.exp_neg _
          _ = 1 / 4 := by rw [Real.exp_log (by norm_num)]; norm_num
      simp only [Nat.cast_zero, mul_zero, zero_add] at hhit
      have hupper : 1 / Real.pi * Real.exp (-((n + 4) / 2) * Real.log 2) ≤ 1 / (4 * Real.pi) := by
        have h1' := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
        linarith [show 1 / Real.pi * (1 / 4) = 1 / (4 * Real.pi) by ring]
      have hsmall : 1 / (4 * Real.pi) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    · have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      have h2K1 : 2 * (K : ℝ) + 1 < (3 / 2) * (R ^ 2 / lP ^ 2) := by linarith
      have hexp_pos : 0 < Real.exp (-((n + 4) / 2) * Real.log 2) := Real.exp_pos _
      have h1_lt : (1 : ℝ) < (3 / Real.pi) * ((R ^ 2 / lP ^ 2) *
          Real.exp (-((n + 4) / 2) * Real.log 2)) := by
        have hstep1 : (1 : ℝ) ≤ (2 * (2 * (K : ℝ) + 1) / Real.pi) *
            Real.exp (-((n + 4) / 2) * Real.log 2) := by
          have hrew := show 2 * (((2 * (K : ℝ) + 1) / Real.pi) *
            Real.exp (-((n + 4) / 2) * Real.log 2)) =
            (2 * (2 * (K : ℝ) + 1) / Real.pi) * Real.exp (-((n + 4) / 2) * Real.log 2) by ring
          linarith
        have hstep2 : 2 * (2 * (K : ℝ) + 1) / Real.pi < (3 / Real.pi) * (R ^ 2 / lP ^ 2) := by
          have hmul2 : 2 * (2 * (K : ℝ) + 1) < 3 * (R ^ 2 / lP ^ 2) := by linarith
          have hdiv := div_lt_div_of_pos_right hmul2 hpi
          linarith [show 3 * (R ^ 2 / lP ^ 2) / Real.pi = (3 / Real.pi) * (R ^ 2 / lP ^ 2) by ring]
        have hstep3 := mul_lt_mul_of_pos_right hstep2 hexp_pos
        linarith [show (3 / Real.pi) * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) =
          (3 / Real.pi) * ((R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2)) by ring]
      have h3pi_lt1 : 3 / Real.pi < 1 := (div_lt_one hpi).mpr hpi3
      have hpos_rest : 0 < (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) :=
        mul_pos (div_pos (sq_pos_of_pos hR) hlP_pos) hexp_pos
      have hprod_lt : (3 / Real.pi) * ((R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2)) <
          (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) := by
        have hmul := mul_lt_mul_of_pos_right h3pi_lt1 hpos_rest
        rwa [one_mul] at hmul
      have h1_lt_prod : (1 : ℝ) < (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) :=
        lt_trans h1_lt hprod_lt
      have hratio : lP ^ 2 / R ^ 2 < Real.exp (-((n + 4) / 2) * Real.log 2) := by
        have hfac : 0 < lP ^ 2 / R ^ 2 := div_pos hlP_pos (sq_pos_of_pos hR)
        have hmul := mul_lt_mul_of_pos_left h1_lt_prod hfac
        have hcancel : lP ^ 2 / R ^ 2 * ((R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2)) =
            Real.exp (-((n + 4) / 2) * Real.log 2) := by
          field_simp [hlP_pos.ne', hR.ne']
        linarith
      have hpos_lhs : 0 < lP ^ 2 / R ^ 2 := div_pos hlP_pos (sq_pos_of_pos hR)
      have hlog_lt := Real.log_lt_log hpos_lhs hratio
      rw [Real.log_exp] at hlog_lt
      have hlog_lhs : Real.log (lP ^ 2 / R ^ 2) = -2 * Real.log (R / lP) := by
        have hrew : lP ^ 2 / R ^ 2 = ((R / lP) ^ 2)⁻¹ := by
          field_simp [hlP_pos_val.ne', hR.ne']
        rw [hrew, Real.log_inv, Real.log_pow]
        ring
      rw [hlog_lhs] at hlog_lt
      have hdiv : (n + 4) / 2 < 2 * (Real.log (R / lP) / Real.log 2) := by
        have hmul2 : ((n + 4) / 2) * Real.log 2 <
            (2 * (Real.log (R / lP) / Real.log 2)) * Real.log 2 := by
          have hrew2 : (2 * (Real.log (R / lP) / Real.log 2)) * Real.log 2 =
              2 * Real.log (R / lP) := by
            field_simp [hln2.ne']
          linarith
        exact lt_of_mul_lt_mul_right hmul2 hln2.le
      linarith
  -- Unconditional Carruthers--Nieto periodic RMS bound (for all states with 0 < Δ(sin θ)):
  have hCN_strict : (Real.pi / (eta * Area)) * |meanCos| < dSin := by
    by_cases hmne : meanCos = 0
    · simp [hmne, hdSin]
    · have hmc_pos : 0 < |meanCos| := abs_pos.mpr hmne
      rw [← h7, ← h6, hlP_sq]
      have hstrict : ℏ * G / c ^ 3 / R ^ 2 < ℏ * c / (2 * R * E) := by
        have hden1 : 0 < c ^ 3 * R ^ 2 := by positivity
        have hden2 : 0 < 2 * R * E := by positivity
        have h1' : ℏ * G / c ^ 3 / R ^ 2 = ℏ * G / (c ^ 3 * R ^ 2) := by ring
        rw [h1', div_lt_div_iff₀ hden1 hden2]
        have hmul : 2 * G * E < R * c ^ 4 := (div_lt_iff₀ (by positivity : (0 : ℝ) < c ^ 4)).mp hnoncoll
        have hpos_fac : 0 < ℏ * R := by positivity
        have hprod := mul_lt_mul_of_pos_left hmul hpos_fac
        have hl : ℏ * G * (2 * R * E) = (ℏ * R) * (2 * G * E) := by ring
        have hr : ℏ * c * (c ^ 3 * R ^ 2) = (ℏ * R) * (R * c ^ 4) := by ring
        rw [hl, hr]
        exact hprod
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hstrict hmc_pos) hCN
  have halpha_pos : 0 < alpha := Real.sqrt_pos.mpr (by linarith)
  have halpha_le1 : alpha ≤ 1 := by
    calc alpha ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have h9 : ehrenfestHorizon G c (alpha * lamL) S_orb Phi_vac =
      ehrenfestHorizon G c lamL S_orb Phi_vac / alpha := by
    unfold ehrenfestHorizon
    field_simp [halpha_pos.ne', hlam.ne']
  have h10 : ehrenfestHorizon G c lamL S_orb Phi_vac ≤
      ehrenfestHorizon G c (alpha * lamL) S_orb Phi_vac := by
    rw [h9]
    have hPhi_eq : Phi_vac = ℏ * G / c ^ 2 := by
      dsimp only [Phi_vac]; rw [hlP_sq]; field_simp [hc.ne']
    have hrat : G * S_orb / (c ^ 2 * Phi_vac) = S_orb / ℏ := by
      rw [hPhi_eq]; field_simp [hℏ.ne', hG.ne', hc.ne']
    have hehr_pos : 0 < ehrenfestHorizon G c lamL S_orb Phi_vac := by
      unfold ehrenfestHorizon
      rw [hrat]
      have hlogpos : 0 < Real.log (S_orb / ℏ) := Real.log_pos ((one_lt_div hℏ).mpr hS)
      positivity
    rw [le_div_iff₀ halpha_pos]
    exact mul_le_of_le_one_right hehr_pos.le halpha_le1
  have h11a : alpha * (h_mu / Real.log 2) ≤ alpha * u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) := by
    have hML_rew : h_mu / Real.log 2 ≤ u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) := by
      rwa [h3, h4] at hML_dyn
    have hmul := mul_le_mul_of_nonneg_left hML_rew halpha_pos.le
    linarith [show alpha * (u_sys * (c ^ 2 * R / (Real.pi * Phi_vac))) =
      alpha * u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) by ring]
  have h11b : alpha * u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) <
      alpha * (c ^ 2 * R / (Real.pi * Phi_vac)) := by
    have hmul := mul_lt_mul_of_pos_left h5 halpha_pos
    linarith [show alpha * (u_sys * (c ^ 2 * R / (Real.pi * Phi_vac))) =
      alpha * u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) by ring]
  have h11c : alpha * (h_mu / Real.log 2) ≤ h_mu / Real.log 2 := by
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hrate : 0 < h_mu / Real.log 2 := by positivity
    exact mul_le_of_le_one_left hrate.le halpha_le1
  exact ⟨h1, h2a, h2b, h2c, h3, h4, h5, h6, h7, hK_strict, h8b, hCN_strict, h9, h10, h11a, h11b, h11c⟩

/-- **Parallel Multi-Pointer and Multi-Shot Portal Censorship** (`thm:planck_aperture_portal`(iii)):
1. For ANY finite family `J` of Dirichlet-confined pointers (`1 ≤ K j` for all `j ∈ J`) sharing
   non-collapsed total energy budget `∑ j ∈ J, (K j : ℝ) < R² / (2 ℓ_P²)`, the union-bound hit
   probability across all `J` pointers still enforces the IDENTICAL single-shot bit ceiling
   `n < 4 log₂(R / ℓ_P) - 4` (using `2 K_j + 1 ≤ 3 K_j` and `3 / (2 π) < 1 / 2`).
2. Repeating `N ≥ 1` sequential orthogonal shots (each obeying per-shot ceiling
   `p_shot < (1 / 2) (R² / ℓ_P²) 2^{-(n+4)/2}`) shifts the union-bound ceiling at most
   logarithmically in `N`: `n < 4 log₂(R / ℓ_P) - 4 + 2 log₂(N)`.
3. **End-to-end derivation of the per-shot ceiling from `(K, R, ℓ_P)`**: for ANY `K : ℕ` obeying
   `2 K < R² / ℓ_P²`, under the explicit sharp hypothesis `1 ≤ K ∨ 2 / π ≤ R² / ℓ_P²`
   (in particular whenever `1 ≤ K` or `√2 · ℓ_P ≤ R`), the `S¹` bandlimited hit probability obeys
   `((2 K + 1) / π) * arctan(2^{-(n+4)/2}) < (1 / 2) (R² / ℓ_P²) 2^{-(n+4)/2}`, so `N ≥ 1`
   sequential shots unconditionally enforce `n < 4 log₂(R / ℓ_P) - 4 + 2 log₂(N)`. -/
theorem planck_aperture_parallel_and_multishot_censorship
    (R lP n : ℝ) (hR : 0 < R) (hlP : 0 < lP) :
    -- (1) J parallel confined pointers sharing total energy E < c^4 R / (2 G)
    (∀ {ι : Type*} (J : Finset ι) (K : ι → ℕ),
      (∀ j ∈ J, 1 ≤ K j) →
      (∑ j ∈ J, (K j : ℝ)) < R ^ 2 / (2 * lP ^ 2) →
      (1 : ℝ) / 2 ≤ ∑ j ∈ J,
        (((2 * K j + 1 : ℕ) : ℝ) / Real.pi) * Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2)) →
      n < 4 * (Real.log (R / lP) / Real.log 2) - 4) ∧
    -- (2) N sequential orthogonal shots over finite duration T (general per-shot ceiling)
    (∀ (N p_shot : ℝ), 1 ≤ N →
      p_shot < (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) →
      (1 : ℝ) / 2 ≤ N * p_shot →
      n < 4 * (Real.log (R / lP) / Real.log 2) - 4 + 2 * (Real.log N / Real.log 2)) ∧
    -- (3) End-to-end per-shot ceiling & multi-shot bound directly from K and (1 ≤ K ∨ 2/π ≤ R²/ℓ_P²)
    (∀ (K : ℕ) (N : ℝ), 1 ≤ N →
      2 * (K : ℝ) < R ^ 2 / lP ^ 2 →
      (1 ≤ K ∨ 2 / Real.pi ≤ R ^ 2 / lP ^ 2) →
      (((2 * K + 1 : ℕ) : ℝ) / Real.pi) * Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2)) <
        (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) ∧
      ((1 : ℝ) / 2 ≤ N * ((((2 * K + 1 : ℕ) : ℝ) / Real.pi) *
          Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2))) →
        n < 4 * (Real.log (R / lP) / Real.log 2) - 4 + 2 * (Real.log N / Real.log 2))) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_pos : 0 < Real.exp (-((n + 4) / 2) * Real.log 2) := Real.exp_pos _
  have hpart2 : ∀ (N p_shot : ℝ), 1 ≤ N →
      p_shot < (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) →
      (1 : ℝ) / 2 ≤ N * p_shot →
      n < 4 * (Real.log (R / lP) / Real.log 2) - 4 + 2 * (Real.log N / Real.log 2) := by
    intro N p_shot hN1 hpshot haim
    have hN_pos : 0 < N := by linarith
    have hhalf_lt : (1 / 2 : ℝ) <
        N * ((1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2)) :=
      lt_of_le_of_lt haim (mul_lt_mul_of_pos_left hpshot hN_pos)
    have h1_lt : 1 < N * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) := by linarith
    have hfac : 0 < lP ^ 2 / (N * R ^ 2) := by positivity
    have hratio : lP ^ 2 / (N * R ^ 2) < Real.exp (-((n + 4) / 2) * Real.log 2) := by
      have hmul := mul_lt_mul_of_pos_left h1_lt hfac
      have hcancel : lP ^ 2 / (N * R ^ 2) *
          (N * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2)) =
          Real.exp (-((n + 4) / 2) * Real.log 2) := by field_simp [hN_pos.ne', hlP.ne', hR.ne']
      linarith
    have hlog_lt := Real.log_lt_log hfac hratio
    rw [Real.log_exp] at hlog_lt
    have hlog_lhs : Real.log (lP ^ 2 / (N * R ^ 2)) = -2 * Real.log (R / lP) - Real.log N := by
      have hrew : lP ^ 2 / (N * R ^ 2) = (N * (R / lP) ^ 2)⁻¹ := by
        field_simp [hN_pos.ne', hlP.ne', hR.ne']
      rw [hrew, Real.log_inv, Real.log_mul hN_pos.ne' (by positivity), Real.log_pow]
      ring
    rw [hlog_lhs] at hlog_lt
    have hdiv : (n + 4) / 2 < 2 * (Real.log (R / lP) / Real.log 2) + (Real.log N / Real.log 2) := by
      have hmul2 : ((n + 4) / 2) * Real.log 2 <
          (2 * (Real.log (R / lP) / Real.log 2) + (Real.log N / Real.log 2)) * Real.log 2 := by
        have hrew2 : (2 * (Real.log (R / lP) / Real.log 2) + (Real.log N / Real.log 2)) * Real.log 2 =
            2 * Real.log (R / lP) + Real.log N := by field_simp [hln2.ne']
        linarith
      exact lt_of_mul_lt_mul_right hmul2 hln2.le
    linarith
  refine ⟨?_, hpart2, ?_⟩
  · intro ι J K hKge1 hsumK haim
    have harctan : Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2)) <
        Real.exp (-((n + 4) / 2) * Real.log 2) := Real.arctan_lt_self hexp_pos
    have hterm_le : ∀ j ∈ J,
        (((2 * K j + 1 : ℕ) : ℝ) / Real.pi) *
          Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2)) ≤
        (3 * (K j : ℝ) / Real.pi) * Real.exp (-((n + 4) / 2) * Real.log 2) := by
      intro j hj
      have h1 : ((2 * K j + 1 : ℕ) : ℝ) ≤ 3 * (K j : ℝ) := by
        have hnat : 2 * K j + 1 ≤ 3 * K j := by have := hKge1 j hj; omega
        exact_mod_cast hnat
      have h2 : (((2 * K j + 1 : ℕ) : ℝ) / Real.pi) ≤ 3 * (K j : ℝ) / Real.pi :=
        div_le_div_of_nonneg_right h1 hpi_pos.le
      have h3 : 0 ≤ Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2)) :=
        (Real.arctan_pos.mpr hexp_pos).le
      exact le_trans (mul_le_mul_of_nonneg_right h2 h3)
        (mul_le_mul_of_nonneg_left harctan.le (by positivity))
    have hsum_le : ∑ j ∈ J,
          (((2 * K j + 1 : ℕ) : ℝ) / Real.pi) *
            Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2)) ≤
        (3 / Real.pi) * (∑ j ∈ J, (K j : ℝ)) * Real.exp (-((n + 4) / 2) * Real.log 2) := by
      calc ∑ j ∈ J, (((2 * K j + 1 : ℕ) : ℝ) / Real.pi) *
              Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2))
          ≤ ∑ j ∈ J, (3 * (K j : ℝ) / Real.pi) * Real.exp (-((n + 4) / 2) * Real.log 2) :=
            Finset.sum_le_sum hterm_le
        _ = (3 / Real.pi) * (∑ j ∈ J, (K j : ℝ)) * Real.exp (-((n + 4) / 2) * Real.log 2) := by
            rw [← Finset.sum_mul, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by ring
    have hstrict1 : (3 / Real.pi) * (∑ j ∈ J, (K j : ℝ)) * Real.exp (-((n + 4) / 2) * Real.log 2) <
        (3 / Real.pi) * (R ^ 2 / (2 * lP ^ 2)) * Real.exp (-((n + 4) / 2) * Real.log 2) := by
      have hpos_fac : 0 < 3 / Real.pi := by positivity
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsumK hpos_fac) hexp_pos
    have h3pi_lt1 : 3 / Real.pi < 1 := (div_lt_one hpi_pos).mpr hpi3
    have hstrict2 : (3 / Real.pi) * (R ^ 2 / (2 * lP ^ 2)) * Real.exp (-((n + 4) / 2) * Real.log 2) <
        (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) := by
      have hrew : (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) = 1 * (R ^ 2 / (2 * lP ^ 2)) := by ring
      rw [hrew]
      have hpos_rhs : 0 < (R ^ 2 / (2 * lP ^ 2)) * Real.exp (-((n + 4) / 2) * Real.log 2) := by
        positivity
      nlinarith
    have hhalf_lt : (1 / 2 : ℝ) < (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) :=
      lt_of_le_of_lt haim (lt_of_le_of_lt hsum_le (lt_trans hstrict1 hstrict2))
    have h1_lt : 1 < (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) := by linarith
    have hratio : lP ^ 2 / R ^ 2 < Real.exp (-((n + 4) / 2) * Real.log 2) := by
      have hfac : 0 < lP ^ 2 / R ^ 2 := by positivity
      have hmul := mul_lt_mul_of_pos_left h1_lt hfac
      have hcancel : lP ^ 2 / R ^ 2 * ((R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2)) =
          Real.exp (-((n + 4) / 2) * Real.log 2) := by field_simp [hlP.ne', hR.ne']
      linarith
    have hlog_lt := Real.log_lt_log (by positivity : 0 < lP ^ 2 / R ^ 2) hratio
    rw [Real.log_exp] at hlog_lt
    have hlog_lhs : Real.log (lP ^ 2 / R ^ 2) = -2 * Real.log (R / lP) := by
      have hrew : lP ^ 2 / R ^ 2 = ((R / lP) ^ 2)⁻¹ := by field_simp [hlP.ne', hR.ne']
      rw [hrew, Real.log_inv, Real.log_pow]; ring
    rw [hlog_lhs] at hlog_lt
    have hdiv : (n + 4) / 2 < 2 * (Real.log (R / lP) / Real.log 2) := by
      have hmul2 : ((n + 4) / 2) * Real.log 2 <
          (2 * (Real.log (R / lP) / Real.log 2)) * Real.log 2 := by
        have hrew2 : (2 * (Real.log (R / lP) / Real.log 2)) * Real.log 2 =
            2 * Real.log (R / lP) := by field_simp [hln2.ne']
        linarith
      exact lt_of_mul_lt_mul_right hmul2 hln2.le
    linarith
  · intro K N hN1 hKcap hcase
    have harctan : Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2)) <
        Real.exp (-((n + 4) / 2) * Real.log 2) := Real.arctan_lt_self hexp_pos
    have hpshot : (((2 * K + 1 : ℕ) : ℝ) / Real.pi) *
        Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2)) <
        (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) := by
      rcases hcase with hK1 | hR2pi
      · have h2k1 : ((2 * K + 1 : ℕ) : ℝ) ≤ 3 * (K : ℝ) := by
          have hnat : 2 * K + 1 ≤ 3 * K := by omega
          exact_mod_cast hnat
        have hcoeff_le : (((2 * K + 1 : ℕ) : ℝ) / Real.pi) ≤ 3 * (K : ℝ) / Real.pi :=
          div_le_div_of_nonneg_right h2k1 hpi_pos.le
        have hcoeff_lt : 3 * (K : ℝ) / Real.pi < (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) := by
          have hKlt : (K : ℝ) < (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) := by linarith
          have h3pi : 3 / Real.pi < 1 := (div_lt_one hpi_pos).mpr hpi3
          have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
          have h1 : (3 / Real.pi) * (K : ℝ) < 1 * (K : ℝ) := mul_lt_mul_of_pos_right h3pi hKpos
          have h2 : 3 * (K : ℝ) / Real.pi = (3 / Real.pi) * (K : ℝ) := by ring
          linarith
        have hcoeff_pos : 0 < (((2 * K + 1 : ℕ) : ℝ) / Real.pi) := by positivity
        calc (((2 * K + 1 : ℕ) : ℝ) / Real.pi) *
                Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2))
            < (((2 * K + 1 : ℕ) : ℝ) / Real.pi) * Real.exp (-((n + 4) / 2) * Real.log 2) :=
              mul_lt_mul_of_pos_left harctan hcoeff_pos
          _ ≤ (3 * (K : ℝ) / Real.pi) * Real.exp (-((n + 4) / 2) * Real.log 2) :=
              mul_le_mul_of_nonneg_right hcoeff_le hexp_pos.le
          _ < (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) :=
              mul_lt_mul_of_pos_right hcoeff_lt hexp_pos
      · by_cases hK0 : K = 0
        · subst hK0
          have hcoeff_le : (1 / Real.pi : ℝ) ≤ (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) := by
            have hrew : (1 / Real.pi : ℝ) = (1 / 2 : ℝ) * (2 / Real.pi) := by ring
            linarith
          have hinv_pos : (0 : ℝ) < 1 / Real.pi := by positivity
          calc (((2 * 0 + 1 : ℕ) : ℝ) / Real.pi) *
                  Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2))
              = (1 / Real.pi) * Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2)) := by norm_num
            _ < (1 / Real.pi) * Real.exp (-((n + 4) / 2) * Real.log 2) :=
                mul_lt_mul_of_pos_left harctan hinv_pos
            _ ≤ (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) :=
                mul_le_mul_of_nonneg_right hcoeff_le hexp_pos.le
        · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
          have h2k1 : ((2 * K + 1 : ℕ) : ℝ) ≤ 3 * (K : ℝ) := by
            have hnat : 2 * K + 1 ≤ 3 * K := by omega
            exact_mod_cast hnat
          have hcoeff_le : (((2 * K + 1 : ℕ) : ℝ) / Real.pi) ≤ 3 * (K : ℝ) / Real.pi :=
            div_le_div_of_nonneg_right h2k1 hpi_pos.le
          have hcoeff_lt : 3 * (K : ℝ) / Real.pi < (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) := by
            have hKlt : (K : ℝ) < (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) := by linarith
            have h3pi : 3 / Real.pi < 1 := (div_lt_one hpi_pos).mpr hpi3
            have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
            have h1 : (3 / Real.pi) * (K : ℝ) < 1 * (K : ℝ) := mul_lt_mul_of_pos_right h3pi hKpos
            have h2 : 3 * (K : ℝ) / Real.pi = (3 / Real.pi) * (K : ℝ) := by ring
            linarith
          have hcoeff_pos : 0 < (((2 * K + 1 : ℕ) : ℝ) / Real.pi) := by positivity
          calc (((2 * K + 1 : ℕ) : ℝ) / Real.pi) *
                  Real.arctan (Real.exp (-((n + 4) / 2) * Real.log 2))
              < (((2 * K + 1 : ℕ) : ℝ) / Real.pi) * Real.exp (-((n + 4) / 2) * Real.log 2) :=
                mul_lt_mul_of_pos_left harctan hcoeff_pos
            _ ≤ (3 * (K : ℝ) / Real.pi) * Real.exp (-((n + 4) / 2) * Real.log 2) :=
                mul_le_mul_of_nonneg_right hcoeff_le hexp_pos.le
            _ < (1 / 2 : ℝ) * (R ^ 2 / lP ^ 2) * Real.exp (-((n + 4) / 2) * Real.log 2) :=
                mul_lt_mul_of_pos_right hcoeff_lt hexp_pos
    exact ⟨hpshot, fun haim => hpart2 N _ hN1 hpshot haim⟩

/-- **General `d_ptr`-ary Pointer-Alphabet Margolus--Levitin Portal Ceiling and Throttling**
(`thm:planck_aperture_portal`(ii), `thm:three_body_capture_sbni`(iv), `cor:portal_throttling_landauer`(i)):
For any pointer alphabet size `d_ptr ≥ 2` (`log₂ d_ptr > 0`, specializing to `log₂ 2 = 1` in
`planck_aperture_portal_bounds`), non-collapsed self-gravity `u_sys = 2 G E / (c⁴ R) < 1`, and
background vacuum-bandwidth loading `u_bg ∈ [0, 1)` (`α = √(1 - u_bg)`), any chaotic fiber
pull-through rate obeying `h_μ / ln 2 ≤ (2 E / (π ℏ)) log₂ d_ptr` satisfies both the proper and
coordinate-throttled general-alphabet Planck-aperture ceilings. -/
theorem planck_aperture_portal_general_alphabet
    {ℏ G c R E u_bg h_mu d_ptr : ℝ}
    (hℏ : 0 < ℏ) (hG : 0 < G) (hc : 0 < c) (hR : 0 < R) (hE : 0 < E)
    (hnoncoll : 2 * G * E / c ^ 4 < R)
    (hu0 : 0 ≤ u_bg) (hu1 : u_bg < 1)
    (hmu : 0 < h_mu) (hd : 2 ≤ d_ptr)
    (hML_dyn : h_mu / Real.log 2 ≤ (2 * E / (Real.pi * ℏ)) * (Real.log d_ptr / Real.log 2)) :
    let lP := DynamicalFields.planckLength ℏ G c
    let Phi_vac := lP ^ 2 * c
    let u_sys := (2 * G * E / c ^ 4) / R
    let alpha := Real.sqrt (1 - u_bg)
    let log2d := Real.log d_ptr / Real.log 2
    (h_mu / Real.log 2 ≤ u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d) ∧
    (u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d < (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d) ∧
    (alpha * (h_mu / Real.log 2) ≤ alpha * u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d) ∧
    (alpha * u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d <
      alpha * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d) ∧
    (alpha * (h_mu / Real.log 2) ≤ h_mu / Real.log 2) := by
  dsimp only
  set lP := DynamicalFields.planckLength ℏ G c
  set Phi_vac := lP ^ 2 * c
  set u_sys := (2 * G * E / c ^ 4) / R
  set alpha := Real.sqrt (1 - u_bg)
  set log2d := Real.log d_ptr / Real.log 2
  have hlP_sq : lP ^ 2 = ℏ * G / c ^ 3 := by
    dsimp only [lP, DynamicalFields.planckLength]; exact Real.sq_sqrt (by positivity)
  have hPhi_pos : 0 < Phi_vac := by dsimp only [Phi_vac]; rw [hlP_sq]; positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogd : 0 < Real.log d_ptr := Real.log_pos (by linarith)
  have hlog2d : 0 < log2d := div_pos hlogd hln2
  have halpha_pos : 0 < alpha := Real.sqrt_pos.mpr (by linarith)
  have halpha_le1 : alpha ≤ 1 := by
    calc alpha ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hML_eq : 2 * E / (Real.pi * ℏ) = u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) := by
    dsimp only [u_sys, Phi_vac]; rw [hlP_sq]; field_simp [hℏ.ne', hG.ne', hc.ne', hR.ne', hpi.ne']
  have h1 : h_mu / Real.log 2 ≤ u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d := by
    rwa [hML_eq] at hML_dyn
  have h2 : u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d <
      (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d := by
    have hu_lt : u_sys < 1 := (div_lt_one hR).mpr hnoncoll
    have hfac : 0 < (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d := by positivity
    have hmul := mul_lt_mul_of_pos_right hu_lt hfac
    linarith [show u_sys * ((c ^ 2 * R / (Real.pi * Phi_vac)) * log2d) =
      u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d by ring]
  have h3 : alpha * (h_mu / Real.log 2) ≤ alpha * u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d := by
    have hmul := mul_le_mul_of_nonneg_left h1 halpha_pos.le
    linarith [show alpha * (u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d) =
      alpha * u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d by ring]
  have h4 : alpha * u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d <
      alpha * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d := by
    have hmul := mul_lt_mul_of_pos_left h2 halpha_pos
    linarith [show alpha * (u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d) =
      alpha * u_sys * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d by ring,
      show alpha * ((c ^ 2 * R / (Real.pi * Phi_vac)) * log2d) =
      alpha * (c ^ 2 * R / (Real.pi * Phi_vac)) * log2d by ring]
  have h5 : alpha * (h_mu / Real.log 2) ≤ h_mu / Real.log 2 :=
    mul_le_of_le_one_left (div_pos hmu hln2).le halpha_le1
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **First-Passage Ehrenfest Bracket & Coordinate Lapse Scaling**
(`thm:three_body_capture_sbni`(iv), `cor:portal_throttling_landauer`(i), `eq:lyapunov_ehrenfest_aperture`):
Given any two-sided finite-time stretch bracket `C_- * δ₀ * exp(λ_L * t_hit) ≤ L_orb ≤ C_+ * δ₀ * exp(λ_L * t_hit)`
with `0 < C_- ≤ C_+`, `0 < λ_L`, `0 < δ₀`, `0 < L_orb`, and constant background lapse `α ∈ (0, 1]`,
proves that the actual first-passage time `t_hit` lies in the exact additive-offset interval around
`t_ref = (1 / λ_L) * ln(L_orb / δ₀)` and that coordinate lapse `1 / α` scales both bracket endpoints identically. -/
theorem ehrenfest_first_passage_bracket
    {lamL delta0 L_orb C_minus C_plus t_hit alpha : ℝ}
    (hlam : 0 < lamL) (hd0 : 0 < delta0) (hL : 0 < L_orb)
    (hCm : 0 < C_minus) (hC_le : C_minus ≤ C_plus)
    (hlo : C_minus * delta0 * Real.exp (lamL * t_hit) ≤ L_orb)
    (hhi : L_orb ≤ C_plus * delta0 * Real.exp (lamL * t_hit))
    (halpha : 0 < alpha) :
    let t_ref := (1 / lamL) * Real.log (L_orb / delta0)
    (t_ref - (1 / lamL) * Real.log C_plus ≤ t_hit) ∧
    (t_hit ≤ t_ref - (1 / lamL) * Real.log C_minus) ∧
    ((t_ref - (1 / lamL) * Real.log C_plus) / alpha ≤ t_hit / alpha) ∧
    (t_hit / alpha ≤ (t_ref - (1 / lamL) * Real.log C_minus) / alpha) := by
  dsimp only
  have hCp : 0 < C_plus := lt_of_lt_of_le hCm hC_le
  have hexp_pos : 0 < Real.exp (lamL * t_hit) := Real.exp_pos _
  have hdiv_hi : L_orb / (C_plus * delta0) ≤ Real.exp (lamL * t_hit) := by
    rw [div_le_iff₀ (mul_pos hCp hd0)]
    linarith [show Real.exp (lamL * t_hit) * (C_plus * delta0) =
      C_plus * delta0 * Real.exp (lamL * t_hit) by ring]
  have hdiv_lo : Real.exp (lamL * t_hit) ≤ L_orb / (C_minus * delta0) := by
    rw [le_div_iff₀ (mul_pos hCm hd0)]
    linarith [show Real.exp (lamL * t_hit) * (C_minus * delta0) =
      C_minus * delta0 * Real.exp (lamL * t_hit) by ring]
  have hlog_hi : Real.log (L_orb / (C_plus * delta0)) ≤ lamL * t_hit := by
    have h := Real.log_le_log (div_pos hL (mul_pos hCp hd0)) hdiv_hi
    rwa [Real.log_exp] at h
  have hlog_lo : lamL * t_hit ≤ Real.log (L_orb / (C_minus * delta0)) := by
    have h := Real.log_le_log hexp_pos hdiv_lo
    rwa [Real.log_exp] at h
  have hlog_split_p : Real.log (L_orb / (C_plus * delta0)) = Real.log (L_orb / delta0) - Real.log C_plus := by
    have hrew : L_orb / (C_plus * delta0) = (L_orb / delta0) / C_plus := by field_simp [hCp.ne', hd0.ne']
    rw [hrew, Real.log_div (div_pos hL hd0).ne' hCp.ne']
  have hlog_split_m : Real.log (L_orb / (C_minus * delta0)) = Real.log (L_orb / delta0) - Real.log C_minus := by
    have hrew : L_orb / (C_minus * delta0) = (L_orb / delta0) / C_minus := by field_simp [hCm.ne', hd0.ne']
    rw [hrew, Real.log_div (div_pos hL hd0).ne' hCm.ne']
  rw [hlog_split_p] at hlog_hi
  rw [hlog_split_m] at hlog_lo
  have hinv_pos : 0 < 1 / lamL := one_div_pos.mpr hlam
  have h1 : (1 / lamL) * Real.log (L_orb / delta0) - (1 / lamL) * Real.log C_plus ≤ t_hit := by
    have hm := mul_le_mul_of_nonneg_left hlog_hi hinv_pos.le
    have hcancel : (1 / lamL) * (lamL * t_hit) = t_hit := by field_simp [hlam.ne']
    linarith [hcancel, show (1 / lamL) * (Real.log (L_orb / delta0) - Real.log C_plus) =
      (1 / lamL) * Real.log (L_orb / delta0) - (1 / lamL) * Real.log C_plus by ring]
  have h2 : t_hit ≤ (1 / lamL) * Real.log (L_orb / delta0) - (1 / lamL) * Real.log C_minus := by
    have hm := mul_le_mul_of_nonneg_left hlog_lo hinv_pos.le
    have hcancel : (1 / lamL) * (lamL * t_hit) = t_hit := by field_simp [hlam.ne']
    linarith [hcancel, show (1 / lamL) * (Real.log (L_orb / delta0) - Real.log C_minus) =
      (1 / lamL) * Real.log (L_orb / delta0) - (1 / lamL) * Real.log C_minus by ring]
  exact ⟨h1, h2, div_le_div_of_nonneg_right h1 halpha.le, div_le_div_of_nonneg_right h2 halpha.le⟩

/-- **Least First-Passage Existence (IVT + Compactness) and Ehrenfest Bracket**
(`thm:three_body_capture_sbni`(iv), `cor:portal_throttling_landauer`(i), `eq:lyapunov_ehrenfest_aperture`):
Under the explicit starting condition `0 < δ₀ < L_orb` (`κ < √(S_orb / ℏ)`), distortion constants
`0 < C_- ≤ 1 ≤ C_+`, continuity of `δ` on `[0, T]` with `T = (1 / λ_L) * ln(L_orb / (C_- * δ₀))`,
initial width `δ(0) = δ₀`, and the two-sided stretch bracket on `[0, T]`, proves via the
Intermediate Value Theorem and compactness of `[0, T] ∩ δ⁻¹({L_orb})` that `0 < T` and there exists
a strictly positive **least** hitting time `t_hit ∈ (0, T]` with `δ(t_hit) = L_orb`, minimal among
all hits in `[0, T]` (`∀ s ∈ [0, T], δ(s) = L_orb → t_hit ≤ s`) and strictly sub-threshold prior to
`t_hit` (`∀ s ∈ [0, t_hit), δ(s) < L_orb`), obeying both the logarithmic bracket around `t_ref` and
its `1 / α` coordinate lapse scaling. -/
theorem ehrenfest_first_passage_exists_and_bracket
    {lamL delta0 L_orb C_minus C_plus alpha : ℝ}
    {delta : ℝ → ℝ}
    (hlam : 0 < lamL) (hd0 : 0 < delta0) (hstart : delta0 < L_orb)
    (hCm : 0 < C_minus) (hCm_le1 : C_minus ≤ 1) (h1_leCp : 1 ≤ C_plus)
    (halpha : 0 < alpha)
    (hcont : ContinuousOn delta (Set.Icc 0 ((1 / lamL) * Real.log (L_orb / (C_minus * delta0)))))
    (hinit : delta 0 = delta0)
    (hbrack : ∀ t ∈ Set.Icc 0 ((1 / lamL) * Real.log (L_orb / (C_minus * delta0))),
      C_minus * delta0 * Real.exp (lamL * t) ≤ delta t ∧
      delta t ≤ C_plus * delta0 * Real.exp (lamL * t)) :
    let T := (1 / lamL) * Real.log (L_orb / (C_minus * delta0))
    let t_ref := (1 / lamL) * Real.log (L_orb / delta0)
    0 < T ∧
    ∃ t_hit ∈ Set.Icc 0 T,
      0 < t_hit ∧
      delta t_hit = L_orb ∧
      (∀ s ∈ Set.Icc 0 T, delta s = L_orb → t_hit ≤ s) ∧
      (∀ s ∈ Set.Ico 0 t_hit, delta s < L_orb) ∧
      (t_ref - (1 / lamL) * Real.log C_plus ≤ t_hit) ∧
      (t_hit ≤ t_ref - (1 / lamL) * Real.log C_minus) ∧
      ((t_ref - (1 / lamL) * Real.log C_plus) / alpha ≤ t_hit / alpha) ∧
      (t_hit / alpha ≤ (t_ref - (1 / lamL) * Real.log C_minus) / alpha) := by
  dsimp only
  set T := (1 / lamL) * Real.log (L_orb / (C_minus * delta0)) with hT_def
  have hL : 0 < L_orb := lt_trans hd0 hstart
  have hCmd0_pos : 0 < C_minus * delta0 := mul_pos hCm hd0
  have hCmd0_lt : C_minus * delta0 < L_orb := by
    calc C_minus * delta0 ≤ 1 * delta0 := mul_le_mul_of_nonneg_right hCm_le1 hd0.le
      _ = delta0 := one_mul _
      _ < L_orb := hstart
  have hratio_gt1 : 1 < L_orb / (C_minus * delta0) := (one_lt_div hCmd0_pos).mpr hCmd0_lt
  have hlog_pos : 0 < Real.log (L_orb / (C_minus * delta0)) := Real.log_pos hratio_gt1
  have hT_pos : 0 < T := mul_pos (one_div_pos.mpr hlam) hlog_pos
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT_pos.le, le_rfl⟩
  have hdeltaT_ge : L_orb ≤ delta T := by
    have hloT := (hbrack T hT_mem).1
    have hlamT : lamL * T = Real.log (L_orb / (C_minus * delta0)) := by
      rw [hT_def]
      field_simp [hlam.ne']
    have hexpT : Real.exp (lamL * T) = L_orb / (C_minus * delta0) := by
      rw [hlamT, Real.exp_log (div_pos hL hCmd0_pos)]
    rw [hexpT] at hloT
    have hcancel : C_minus * delta0 * (L_orb / (C_minus * delta0)) = L_orb := by
      field_simp [hCmd0_pos.ne']
    linarith
  have hmem_Icc : L_orb ∈ Set.Icc (delta 0) (delta T) := by
    rw [hinit]
    exact ⟨hstart.le, hdeltaT_ge⟩
  obtain ⟨t_iv, ht_iv_mem, hhit_iv⟩ := intermediate_value_Icc hT_pos.le hcont hmem_Icc
  let S : Set ℝ := Set.Icc 0 T ∩ delta ⁻¹' {L_orb}
  have hS_nonempty : S.Nonempty := ⟨t_iv, ht_iv_mem, hhit_iv⟩
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
  obtain ⟨t_hit, ht_S, ht_least⟩ := hS_compact.exists_isLeast hS_nonempty
  have ht_mem : t_hit ∈ Set.Icc 0 T := ht_S.1
  have hhit_eq : delta t_hit = L_orb := ht_S.2
  have ht_min : ∀ s ∈ Set.Icc 0 T, delta s = L_orb → t_hit ≤ s :=
    fun s hs_mem hs_eq => ht_least ⟨hs_mem, hs_eq⟩
  have ht_pos : 0 < t_hit := by
    rcases eq_or_lt_of_le ht_mem.1 with h0 | hpos
    · exfalso
      rw [← h0, hinit] at hhit_eq
      linarith
    · exact hpos
  have ht_sub : ∀ s ∈ Set.Ico 0 t_hit, delta s < L_orb := by
    intro s hs
    by_contra hnotlt
    have hge : L_orb ≤ delta s := not_lt.mp hnotlt
    have hs_le_T : s ≤ T := le_trans hs.2.le ht_mem.2
    have hsub_Icc : Set.Icc 0 s ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hs_le_T
    have hmem_s : L_orb ∈ Set.Icc (delta 0) (delta s) := by
      rw [hinit]
      exact ⟨hstart.le, hge⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hs.1 (hcont.mono hsub_Icc) hmem_s
    have hle : t_hit ≤ u := ht_min u (hsub_Icc hu_mem) hu_eq
    linarith [hu_mem.2, hs.2]
  have hb := hbrack t_hit ht_mem
  rw [hhit_eq] at hb
  have hC_le : C_minus ≤ C_plus := le_trans hCm_le1 h1_leCp
  have hres := ehrenfest_first_passage_bracket hlam hd0 hL hCm hC_le hb.1 hb.2 halpha
  exact ⟨hT_pos, t_hit, ht_mem, ht_pos, hhit_eq, ht_min, ht_sub,
    hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-! ### Part 6: Squeezed Ehrenfest Ceiling, Planck-Aperture Mass-Ratio Caps, & Spectral Phase Reduction -/

/-- **Absolute Squeezed Ehrenfest Predictability Ceiling, Planck-Aperture Mass-Ratio Ceiling
(`1 AU ≤ 304` bits, `R_H ≤ 403` bits), and Spectral Phase-Reduction Identity**
(`prop:three_body_no_fast_forwarding`, `eq:squeezed_ehrenfest_cap`, `eq:mass_ratio_aperture_cap`):
1. *Squeezed Ehrenfest factor-of-2 ceiling:* For any symplectically paired hyperbolic coordinates
   obeying `du0 * ds0 ≥ omega_us * hbar / 2` confined to the macroscopic orbital cell `ds0 ≤ P_orb`,
   Heisenberg uncertainty enforces `du0 ≥ omega_us * hbar / (2 * P_orb)` and caps the first-passage
   horizon under `C_minus * du0 * exp(lamL * t_Ehr) ≤ L_orb` at
   `t_Ehr ≤ (1/lamL) ln(2 S_orb / (C_minus omega_us hbar)) = 2 t_coh + (1/lamL) ln(2 / (C_minus omega_us))`,
   so arbitrary quantum squeezing can at most double the coherent Ehrenfest time.
2. *Planck-aperture mass-ratio ceiling on `3`-body QBF encodings:* Inside any non-collapsed sphere
   of radius `R` with Compton-localized `m1` (`hbar / (m1 c) ≤ R`) and non-collapsed `m3`
   (`2 G m3 / c^2 < R`), `m3 / m1 < R^2 / (2 lP^2) = c R^2 / (2 Phi_vac)`, forcing
   `n < 2 log₂(R / lP) - 1` whenever `2^n ≤ m3 / m1`, with exact rational kernel certificates
   `n ≤ 304` inside `1 AU` and `n ≤ 403` across the entire Hubble sphere `R_H`.
3. *Exact spectral phase-reduction invariance:* For any eigenenergy `E_k`, integer winding `q : ℤ`,
   and target time `t`, reducing `E_k t / hbar` modulo `2 π` preserves `exp(-i E_k t / hbar)`
   identically (grounding both $N = 2$ Pauli `SO(4)` $O(\mathrm{poly}(\log t))$ fast-forwarding
   and the finite-$D$ spectral fast-forwarding scope boundary past the Heisenberg time). -/
theorem three_body_squeezed_ehrenfest_and_mass_ratio_caps
    {lamL L_orb P_orb hbar G c lP Phi_vac C_minus omega_us du0 ds0 t_Ehr R m1 m3 : ℝ}
    (hlam : 0 < lamL) (hL : 0 < L_orb) (hP : 0 < P_orb)
    (hhbar : 0 < hbar) (hG : 0 < G) (hc : 0 < c) (hlP : 0 < lP) (hPhi : 0 < Phi_vac)
    (hCm : 0 < C_minus) (hom : 0 < omega_us) (hdu0 : 0 < du0)
    (hR : 0 < R) (hm1 : 0 < m1)
    (hlP_sq : lP ^ 2 = hbar * G / c ^ 3)
    (hPhi_def : Phi_vac = lP ^ 2 * c)
    (hHeis : omega_us * hbar / 2 ≤ du0 * ds0)
    (hBox : ds0 ≤ P_orb)
    (hStretch : C_minus * du0 * Real.exp (lamL * t_Ehr) ≤ L_orb)
    (hCompton : hbar / (m1 * c) ≤ R)
    (hNoBH : 2 * G * m3 / c ^ 2 < R) :
    let S_orb := L_orb * P_orb
    let t_coh := (1 / (2 * lamL)) * Real.log (S_orb / hbar)
    let t_max := (1 / lamL) * Real.log (2 * S_orb / (C_minus * omega_us * hbar))
    (omega_us * hbar / (2 * P_orb) ≤ du0) ∧
    (t_Ehr ≤ t_max) ∧
    (t_max = (1 / lamL) * Real.log (2 * G * S_orb / (C_minus * omega_us * c ^ 2 * Phi_vac))) ∧
    (t_max = 2 * t_coh + (1 / lamL) * Real.log (2 / (C_minus * omega_us))) ∧
    (m3 / m1 < R ^ 2 / (2 * lP ^ 2)) ∧
    (R ^ 2 / (2 * lP ^ 2) = c * R ^ 2 / (2 * Phi_vac)) ∧
    (∀ n : ℕ, (2 : ℝ) ^ n ≤ m3 / m1 →
      (n : ℝ) < 2 * (Real.log (R / lP) / Real.log 2) - 1) ∧
    (let rAU : ℚ := (1495978707 * 10 ^ 43 : ℚ) / 1616255
     (2 : ℚ) ^ 304 < rAU ^ 2 / 2 ∧ rAU ^ 2 / 2 < (2 : ℚ) ^ 305 ∧
     (∀ n : ℕ, (2 : ℚ) ^ n < rAU ^ 2 / 2 ↔ n ≤ 304)) ∧
    (let rH : ℚ := (13725 * 10 ^ 63 : ℚ) / 1616255
     (2 : ℚ) ^ 403 < rH ^ 2 / 2 ∧ rH ^ 2 / 2 < (2 : ℚ) ^ 404 ∧
     (∀ n : ℕ, (2 : ℚ) ^ n < rH ^ 2 / 2 ↔ n ≤ 403)) ∧
    (∀ (Ek t : ℝ) (q : ℤ),
      Complex.exp (-Complex.I * (((Ek * t / hbar + (q : ℝ) * (2 * Real.pi)) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((Ek * t / hbar : ℝ) : ℂ))) := by
  dsimp only
  have hS : 0 < L_orb * P_orb := mul_pos hL hP
  have hhbar_eq : hbar = c ^ 2 / G * Phi_vac := by
    rw [hPhi_def, hlP_sq]
    field_simp [hG.ne', hc.ne']
  have hdu0_lb : omega_us * hbar / (2 * P_orb) ≤ du0 := by
    rw [div_le_iff₀ (by positivity)]
    calc omega_us * hbar = 2 * (omega_us * hbar / 2) := by ring
      _ ≤ 2 * (du0 * ds0) := by linarith
      _ ≤ 2 * (du0 * P_orb) := by nlinarith
      _ = du0 * (2 * P_orb) := by ring
  have ht_le : t_Ehr ≤ (1 / lamL) * Real.log (2 * (L_orb * P_orb) / (C_minus * omega_us * hbar)) := by
    have hden_pos : 0 < C_minus * omega_us * hbar := by positivity
    have hexp_le : Real.exp (lamL * t_Ehr) ≤ 2 * (L_orb * P_orb) / (C_minus * omega_us * hbar) := by
      rw [le_div_iff₀ hden_pos]
      have h1 : C_minus * (omega_us * hbar / (2 * P_orb)) * Real.exp (lamL * t_Ehr) ≤ L_orb := by
        calc C_minus * (omega_us * hbar / (2 * P_orb)) * Real.exp (lamL * t_Ehr)
            ≤ C_minus * du0 * Real.exp (lamL * t_Ehr) := by
              have hA : 0 ≤ C_minus * Real.exp (lamL * t_Ehr) := by positivity
              have hB := mul_le_mul_of_nonneg_right hdu0_lb hA
              linarith
          _ ≤ L_orb := hStretch
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * P_orb)
      have hEq : C_minus * (omega_us * hbar / (2 * P_orb)) * Real.exp (lamL * t_Ehr) * (2 * P_orb) =
          Real.exp (lamL * t_Ehr) * (C_minus * omega_us * hbar) := by
        field_simp [hP.ne']
      linarith
    have hlog := Real.log_le_log (Real.exp_pos (lamL * t_Ehr)) hexp_le
    rw [Real.log_exp] at hlog
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlam]
    linarith
  have ht_phi :
      (1 / lamL) * Real.log (2 * (L_orb * P_orb) / (C_minus * omega_us * hbar)) =
      (1 / lamL) * Real.log (2 * G * (L_orb * P_orb) / (C_minus * omega_us * c ^ 2 * Phi_vac)) := by
    congr 1
    congr 1
    rw [hhbar_eq]
    field_simp [hG.ne', hc.ne', hCm.ne', hom.ne', hPhi.ne']
  have ht_double :
      (1 / lamL) * Real.log (2 * (L_orb * P_orb) / (C_minus * omega_us * hbar)) =
      2 * ((1 / (2 * lamL)) * Real.log (L_orb * P_orb / hbar)) +
        (1 / lamL) * Real.log (2 / (C_minus * omega_us)) := by
    have hsplit : 2 * (L_orb * P_orb) / (C_minus * omega_us * hbar) =
        (L_orb * P_orb / hbar) * (2 / (C_minus * omega_us)) := by
      field_simp [hhbar.ne', hCm.ne', hom.ne']
    rw [hsplit, Real.log_mul (div_pos hS hhbar).ne' (by positivity)]
    field_simp [hlam.ne']
  have hm_ratio : m3 / m1 < R ^ 2 / (2 * lP ^ 2) := by
    have hm1_lb : hbar / (c * R) ≤ m1 := by
      have h1 := (div_le_iff₀ (mul_pos hm1 hc)).mp hCompton
      rw [div_le_iff₀ (mul_pos hc hR)]
      linarith
    have hm3_ub : m3 < c ^ 2 * R / (2 * G) := by
      have h1 := (div_lt_iff₀ (pow_pos hc 2)).mp hNoBH
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hstep1 : m3 / m1 < (c ^ 2 * R / (2 * G)) / (hbar / (c * R)) := by
      have hpos_lb : 0 < hbar / (c * R) := by positivity
      calc m3 / m1 < (c ^ 2 * R / (2 * G)) / m1 := div_lt_div_of_pos_right hm3_ub hm1
        _ ≤ (c ^ 2 * R / (2 * G)) / (hbar / (c * R)) :=
            div_le_div_of_nonneg_left (by positivity) hpos_lb hm1_lb
    have hstep2 : (c ^ 2 * R / (2 * G)) / (hbar / (c * R)) = R ^ 2 / (2 * lP ^ 2) := by
      rw [hlP_sq]
      field_simp [hG.ne', hc.ne', hhbar.ne']
    linarith
  have hR_phi : R ^ 2 / (2 * lP ^ 2) = c * R ^ 2 / (2 * Phi_vac) := by
    rw [hPhi_def]
    field_simp [hc.ne', hlP.ne']
  have h_bit_cap : ∀ n : ℕ, (2 : ℝ) ^ n ≤ m3 / m1 →
      (n : ℝ) < 2 * (Real.log (R / lP) / Real.log 2) - 1 := by
    intro n hn
    have hpow_lt : (2 : ℝ) ^ n < R ^ 2 / (2 * lP ^ 2) := lt_of_le_of_lt hn hm_ratio
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_lt := Real.log_lt_log (by positivity) hpow_lt
    rw [Real.log_pow] at hlog_lt
    have hrew : R ^ 2 / (2 * lP ^ 2) = (R / lP) ^ 2 / 2 := by
      field_simp [hlP.ne']
    rw [hrew, Real.log_div (by positivity) (by norm_num), Real.log_pow] at hlog_lt
    have hdiv := (lt_div_iff₀ hlog2_pos).mpr hlog_lt
    have hrhs : ((2 : ℕ) * Real.log (R / lP) - Real.log 2) / Real.log 2 =
        2 * (Real.log (R / lP) / Real.log 2) - 1 := by
      push_cast
      field_simp [hlog2_pos.ne']
    linarith
  have hAU_enc :
      let rAU : ℚ := (1495978707 * 10 ^ 43 : ℚ) / 1616255
      (2 : ℚ) ^ 304 < rAU ^ 2 / 2 ∧ rAU ^ 2 / 2 < (2 : ℚ) ^ 305 ∧
      (∀ n : ℕ, (2 : ℚ) ^ n < rAU ^ 2 / 2 ↔ n ≤ 304) := by
    dsimp only
    have hlo : (2 : ℚ) ^ 304 < ((1495978707 * 10 ^ 43 : ℚ) / 1616255) ^ 2 / 2 := by
      rw [show (304 : ℕ) = 100 * 3 + 4 by rfl, pow_add, pow_mul]; norm_num
    have hhi : ((1495978707 * 10 ^ 43 : ℚ) / 1616255) ^ 2 / 2 < (2 : ℚ) ^ 305 := by
      rw [show (305 : ℕ) = 100 * 3 + 5 by rfl, pow_add, pow_mul]; norm_num
    refine ⟨hlo, hhi, ?_⟩
    intro n
    constructor
    · intro hlt
      by_contra hnot
      have hge : 305 ≤ n := by omega
      have hpow : (2 : ℚ) ^ 305 ≤ (2 : ℚ) ^ n := pow_le_pow_right₀ (by norm_num) hge
      exact not_lt_of_ge hpow (lt_trans hlt hhi)
    · intro hle
      have hpow : (2 : ℚ) ^ n ≤ (2 : ℚ) ^ 304 := pow_le_pow_right₀ (by norm_num) hle
      exact lt_of_le_of_lt hpow hlo
  have hH_enc :
      let rH : ℚ := (13725 * 10 ^ 63 : ℚ) / 1616255
      (2 : ℚ) ^ 403 < rH ^ 2 / 2 ∧ rH ^ 2 / 2 < (2 : ℚ) ^ 404 ∧
      (∀ n : ℕ, (2 : ℚ) ^ n < rH ^ 2 / 2 ↔ n ≤ 403) := by
    dsimp only
    have hlo : (2 : ℚ) ^ 403 < ((13725 * 10 ^ 63 : ℚ) / 1616255) ^ 2 / 2 := by
      rw [show (403 : ℕ) = 100 * 4 + 3 by rfl, pow_add, pow_mul]; norm_num
    have hhi : ((13725 * 10 ^ 63 : ℚ) / 1616255) ^ 2 / 2 < (2 : ℚ) ^ 404 := by
      rw [show (404 : ℕ) = 100 * 4 + 4 by rfl, pow_add, pow_mul]; norm_num
    refine ⟨hlo, hhi, ?_⟩
    intro n
    constructor
    · intro hlt
      by_contra hnot
      have hge : 404 ≤ n := by omega
      have hpow : (2 : ℚ) ^ 404 ≤ (2 : ℚ) ^ n := pow_le_pow_right₀ (by norm_num) hge
      exact not_lt_of_ge hpow (lt_trans hlt hhi)
    · intro hle
      have hpow : (2 : ℚ) ^ n ≤ (2 : ℚ) ^ 403 := pow_le_pow_right₀ (by norm_num) hle
      exact lt_of_le_of_lt hpow hlo
  have hphase : ∀ (Ek t : ℝ) (q : ℤ),
      Complex.exp (-Complex.I * (((Ek * t / hbar + (q : ℝ) * (2 * Real.pi)) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((Ek * t / hbar : ℝ) : ℂ)) := by
    intro Ek t q
    have harg : -Complex.I * (((Ek * t / hbar + (q : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) =
        (-Complex.I * ((Ek * t / hbar : ℝ) : ℂ)) + ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact ⟨hdu0_lb, ht_le, ht_phi, ht_double, hm_ratio, hR_phi, h_bit_cap, hAU_enc, hH_enc, hphase⟩

end OctonionicReality
