import Ising.Shared.Isotropic.Partition.ModTwoDescent
import Ising.PaperI.Isotropic.Independence.Pfaffian
import Ising.PaperI.Isotropic.Independence.Minor
import Ising.Shared.Isotropic.Partition.NonHolonomicity
import Ising.PaperI.Isotropic.Independence.OddRoot
import Ising.Shared.Isotropic.Partition.PartitionSeries
import Ising.PaperI.Isotropic.Independence.InvolB
import Ising.PaperI.Isotropic.Independence.Quadratic
import Ising.PaperI.Isotropic.Independence.Section
import Ising.PaperI.Isotropic.Independence.Growth
import Ising.PaperI.Isotropic.Independence.Extract
import Ising.PaperI.Isotropic.Independence.PoleInv
import Ising.PaperI.Isotropic.Independence.BaseBound
import Ising.PaperI.Isotropic.Independence.MeromorphicDerivatives
import Ising.PaperI.Isotropic.Independence.HilbertAlg
import Ising.PaperI.Isotropic.Independence.Noether

/-!
# Audit 3, isotropic part (tex l.1320-2251): final statements per audit entry

Leaf module of the `CombQI` files. For every entry of
`IsingNonDFinite_data/evidence/combined_2026_11_30/AUDIT3_not_F_2026_12_01.txt` in the range
THp1 – HIp2 (the isotropic theorems and their proofs in
`manuscript/ising_obstructions_combined.tex`) and for the five reformulations that the audit
found lossy, one theorem `combQI_main_*` restates the assertion of the manuscript; its docstring
gives the audit identifier and the tex lines. The proofs are in the files named in each
docstring; `IsingNonDFinite_data/evidence/audit3_2026_12_01/HANDOFF_QI.md` has the table.

Notation: `Ω = 𝔽₂⸨y⸩`, `𝔽 = 𝔽₂(y)`, `𝐲 = y ∈ Ω`, `𝕄 = 𝔽₂[B_1, B_2, …]`.
-/

set_option autoImplicit false

open PowerSeries

universe u v

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝐲" => HahnSeries.single (1 : ℤ) (1 : ZMod 2)
local notation "𝕄" => MvPolynomial ℕ (ZMod 2)

/-! ## Lemma `lem:descent` (priority entries) -/

/-- **Audit L-DS2** (tex l.2168-2172, Lemma `lem:descent`, second assertion): for
`f_1, …, f_s ∈ ℤ_(2)⟦z⟧`, `dim_{𝔽₂(z)} Span {f̄_i} ≤ dim_{ℚ(z)} Span {f_i}`. Proved in
`CombQIDescent.lean` (`combQI_descent_modTwo_finrank`). -/
theorem combQI_main_LDS2 {ι : Type*} [Finite ι] (f : ι → PowerSeries combQI_ZLoc) :
    Module.finrank (RatFunc (ZMod 2)) (Submodule.span (RatFunc (ZMod 2)) (Set.range fun i ↦
        (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map combQI_ZLoc_red (f i)) :
          LaurentSeries (ZMod 2)))) ≤
      Module.finrank (RatFunc ℚ) (Submodule.span (RatFunc ℚ) (Set.range fun i ↦
        (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map combQI_ZLoc_toRat (f i)) :
          LaurentSeries ℚ))) :=
  combQI_descent_modTwo_finrank f

/-- **Audit L-DS3** (tex l.2173, Lemma `lem:descent`, constant-field clause, `𝔽₂` versus `ℚ`):
for `f_1, …, f_s ∈ ℤ_(2)⟦z⟧`, `dim_{𝔽₂} Span {f̄_i} ≤ dim_ℚ Span {f_i}`. Proved in
`CombQIDescent.lean` (`combQI_descent_modTwo_finrank_const`); the `ℂ` versus `ℚ` clause is
`combR_descent_finrank_const`. -/
theorem combQI_main_LDS3 {ι : Type*} [Finite ι] (f : ι → PowerSeries combQI_ZLoc) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i ↦
        (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map combQI_ZLoc_red (f i)) :
          LaurentSeries (ZMod 2)))) ≤
      Module.finrank ℚ (Submodule.span ℚ (Set.range fun i ↦
        (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map combQI_ZLoc_toRat (f i)) :
          LaurentSeries ℚ))) :=
  combQI_descent_modTwo_finrank_const f

/-! ## Low-temperature slices and the determinant reduction -/

/-- **Audit LSp** (tex l.1329-1335, proof of `lt:cor:slices`): the finite-minor argument. A
matrix with rows indexed by `ℕ` and independent columns has a nonzero full-size minor, and
series over `ℚ[Q]` that are independent over `ℚ[Q]` stay independent over `ℂ` after
specialisation at a transcendental `Q₀`. Proved in `CombQIMinor.lean`. -/
theorem combQI_main_LSp :
    (∀ {K : Type} [Field K] {n : ℕ} (M : ℕ → Fin n → K),
      (∀ c : Fin n → K, (∀ N, ∑ j, M N j * c j = 0) → c = 0) →
        ∃ r : Fin n → ℕ, (Matrix.of fun i j ↦ M (r i) j).det ≠ 0) ∧
      ∀ {n : ℕ} (g : Fin n → PowerSeries (Polynomial ℚ)),
        (∀ p : Fin n → Polynomial ℚ, ∑ j, PowerSeries.C (p j) * g j = 0 → ∀ j, p j = 0) →
        ∀ {Q₀ : ℂ}, Transcendental ℚ Q₀ → LinearIndependent ℂ fun j ↦
          PowerSeries.map ((Polynomial.aeval Q₀ : Polynomial ℚ →ₐ[ℚ] ℂ) : Polynomial ℚ →+* ℂ)
            (g j) :=
  ⟨fun M hM ↦ combQI_exists_minor M hM,
    fun g hg _ hQ ↦ combQI_specialize_linearIndependent g hg hQ⟩

/-- **Audit DTp2** (tex l.1393-1403, proof of `prop:det`):
`Pf M = Σ_{∂A=0} z^{|A|} Π_a (d_A(a) - 1)!! = Σ_{∂A=0} z^{|A|} = D̄_X` for the half-edge matrix
`M = B + z (Uᵗ U + I)` over a reduced ring of characteristic two. Proved in
`CombQIPfaffian.lean`. -/
theorem combQI_main_DTp2 {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [CommRing A]
    [CharP A 2] [IsReduced A] (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (z : A) (w : Sym2 (evenDetDart E) → A)
    (hw : ∀ h k, w s(h, k) = combQI_halfEdgeMat A E z h k) :
    evenDetHaf w =
        ∑ S ∈ E.powerset.filter (fun S ↦ ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card),
          z ^ S.card *
            ∏ a : V, ((Nat.doubleFactorial ((S.filter (fun e ↦ a ∈ e)).card - 1) : ℕ) : A) ∧
      ∑ S ∈ E.powerset.filter (fun S ↦ ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card),
          z ^ S.card *
            ∏ a : V, ((Nat.doubleFactorial ((S.filter (fun e ↦ a ∈ e)).card - 1) : ℕ) : A) =
        ∑ S ∈ E.powerset.filter (fun S ↦ ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card),
          z ^ S.card :=
  combQI_pfaffian_halfEdge E hE z w hw

/-- **Audit DTp9** (tex l.1441-1445, proof of `prop:det`): for odd `v`, a unit
`U₀ ∈ 1 + zℤ_(2)⟦z⟧` has exactly one `v`th root in `1 + zℤ_(2)⟦z⟧`; its coefficients satisfy
the recursion of the manuscript; and the reduction of the root is the constant-one `v`th root
of the reduction. Proved in `CombQIOddRoot.lean`. -/
theorem combQI_main_DTp9 {v : ℕ} (hv : Odd v) (U : PowerSeries combQI_ZLoc)
    (hU : constantCoeff U = 1) :
    ∃ r : PowerSeries combQI_ZLoc, (constantCoeff r = 1 ∧ r ^ v = U) ∧
      (∀ s : PowerSeries combQI_ZLoc, constantCoeff s = 1 ∧ s ^ v = U → s = r) ∧
      (∀ n : ℕ, 1 ≤ n → (v : combQI_ZLoc) * coeff n r =
        coeff n U - coeff n ((trunc n r : PowerSeries combQI_ZLoc) ^ v)) ∧
      constantCoeff (PowerSeries.map combQI_ZLoc_red r) = 1 ∧
      PowerSeries.map combQI_ZLoc_red r ^ v = PowerSeries.map combQI_ZLoc_red U ∧
      ∀ s : PowerSeries (ZMod 2), constantCoeff s = 1 →
        s ^ v = PowerSeries.map combQI_ZLoc_red U → s = PowerSeries.map combQI_ZLoc_red r := by
  obtain ⟨r, hr, huniq⟩ := combQI_oddRoot_ZLoc hv U hU
  exact ⟨r, hr, huniq, fun n hn ↦ combQI_root_recursion U r hr.1 hr.2 n hn,
    combQI_oddRoot_reduction hv U r hr.1 hr.2⟩

/-! ## Theta extraction and the derivative fields -/

/-- **Audit EXp3** (tex l.1562-1572, proof of `lem:extract`): the compositional inverse
`V = T⁻¹` of the universal series `T`, its recursion `v_1 = 1`,
`v_n = Σ_j B_j⁸ [t^n](V^{8j} + V^{8j+1})`, and the weight bound `wt(v_n) ≤ (8/7)(n - 1)`
(`7 wt ≤ 8 (n - 1)`). Proved in `CombQIExtract.lean`. -/
theorem combQI_main_EXp3 :
    (combQI_T.subst combQI_V : PowerSeries 𝕄) = X ∧
      (combQI_V.subst combQI_T : PowerSeries 𝕄) = X ∧ coeff 1 combQI_V = 1 ∧
      (∀ n : ℕ, 2 ≤ n → coeff n combQI_V = ∑ j ∈ Finset.Icc 1 (n / 8),
        MvPolynomial.X j ^ 8 *
          (coeff n (combQI_V ^ (8 * j)) + coeff n (combQI_V ^ (8 * j + 1)))) ∧
      ∀ n : ℕ, 1 ≤ n → combI2_Wt (8 * (n - 1)) (coeff n combQI_V) :=
  ⟨combQI_T_subst_V, combQI_V_subst_T, combQI_V_coeff_one, combQI_V_rec, combQI_V_Wt⟩

/-- **Audit BC2** (tex l.1727, l.1737): `u_{3,1}² + u_{3,1} = x`; the unique quadratic subfield
of `K_d` is `K_2 = 𝔽₂(x, u_{3,1})`; every nontrivial intermediate field of `K_d/𝔽₂(x)` contains
`K_2`. Proved in `CombQIQuadratic.lean`. -/
theorem combQI_main_BC2 :
    thetaTowerU combI2_q0 1 1 ^ 2 + thetaTowerU combI2_q0 1 1 = combI2_x ∧
      (∀ (n : ℕ) (F : IntermediateField 𝔽 Ω), F ≤ thetaTowerField combI2_q0 n →
        Module.finrank 𝔽 F = 2 → F = thetaTowerField combI2_q0 1) ∧
      ∀ (n : ℕ) (F : IntermediateField 𝔽 Ω), F ≤ thetaTowerField combI2_q0 n → F ≠ ⊥ →
        thetaTowerField combI2_q0 1 ≤ F :=
  ⟨combQI_u31_sq, combQI_quadratic_unique, combQI_K2_le⟩

/-- **Audit ACp6** (tex l.1854-1869, proof of `prop:actual`): the last involution `σ_N` of
`L_N/L_{N/2}` in the coordinate `y` (`combQI_sigmaY m`, `N = 2^{m+1}`) satisfies
`σ_N(y^j a_j(U)) = y^j a_j(U) + 1_{j ≥ N/2} (1+y)^{-N/2} y^{j-N/2} a_{j-N/2}(U)`. Proved in
`CombQIInvol.lean`; the displays on `w(v)^{N/2}` and `σ_N 𝓡_B` are in `CombQIInvolB.lean`. -/
theorem combQI_main_ACp6 (m j : ℕ) (hj : j < 2 ^ (m + 1)) :
    combQI_sigmaY m ((𝐲 : Ω) ^ j * modTwoJet artTower_Uy j) =
      (𝐲 : Ω) ^ j * modTwoJet artTower_Uy j +
        if 2 ^ m ≤ j then ((1 + 𝐲 : Ω)⁻¹) ^ 2 ^ m *
          ((𝐲 : Ω) ^ (j - 2 ^ m) * modTwoJet artTower_Uy (j - 2 ^ m)) else 0 :=
  combQI_sigmaY_cleared_jet m j hj

/-- **Audit ACp7** (tex l.1870-1876, equation `eq:invol`): `σ_N S_j = S_j` for `j < N/2` and
`σ_N S_j = S_j + S_{j-N/2}` for `N/2 ≤ j < N`. Proved in `CombQIInvol.lean`. -/
theorem combQI_main_ACp7 (m j : ℕ) (hj : j < 2 ^ (m + 1)) :
    combQI_sigmaY m (artTower_S j) =
      artTower_S j + if 2 ^ m ≤ j then artTower_S (j - 2 ^ m) else 0 :=
  combQI_sigmaY_S m j hj

/-! ## Poles and growth -/

/-- **Audit POp3** (tex l.2001-2015, proof of `prop:pole`): the compositional inverse `v(w)` of
`w(v) = b(y(1+v))/b(y) - 1` has `pole([w^n] v(w)) ≤ 2n - 1`, and under the assumption
`pole(y^j a_j(U)) ≤ (4d+2) j` (`j < N = 8d`) one has `pole(B_j(b)) ≤ (4d+3) j` (norm units:
poles multiplied by `N`). Proved in `CombQIPoleInv.lean`. -/
theorem combQI_main_POp3 :
    (∀ n : ℕ, 1 ≤ n → (coeff n combQI_bIncInv).intDegree ≤ 2 * (n : ℤ) - 1) ∧
      ∀ (m : ℕ) (v : AddValuation (artTower_Ly (m + 3)) (WithTop ℤ)), artTowerC4_IsInfty v →
        (∀ j : ℕ, j < 2 ^ (m + 3) →
          artTowerC4_Good v ((4 * 2 ^ m + 2) * (j : ℚ) * 2 ^ (m + 3))
            (𝐲 ^ j * modTwoJet artTower_Uy j)) →
        ∀ j : ℕ, j < 2 ^ (m + 3) →
          artTowerC4_Good v ((4 * 2 ^ m + 3) * (j : ℚ) * 2 ^ (m + 3))
            (modTwoJetsC combI2_psi (X * (1 + X) ^ 3) j) :=
  ⟨combQI_bIncInv_intDegree, fun m v hv hU ↦ combQI_pole_B m v hv hU⟩

/-- **Audit POp6** (tex l.2034-2051, proof of `prop:pole`): the Lucas sum
`Σ_{i<D} C(n,i) ≡ [D ∣ n] mod 2`; `r_D = (Σ_{i<D} (-y)^i a_i(U))⁻¹ ∈ L_D`; `U = r_D · R₀(y^D)`
with `R₀(y^D) ∈ 1 + y^D 𝔽₂⟦y^D⟧`; and `a_j(U) = a_j(r_D)` for `j < D` (`D = 2^k`). Proved in
`CombQISection.lean`. -/
theorem combQI_main_POp6 (k : ℕ) :
    (∀ n : ℕ, (∑ i ∈ Finset.range (2 ^ k), (Nat.choose n i : ZMod 2)) =
        if 2 ^ k ∣ n then 1 else 0) ∧
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (combQI_rD k) =
        (∑ i ∈ Finset.range (2 ^ k), (-𝐲) ^ i * modTwoJet artTower_Uy i)⁻¹ ∧
      HahnSeries.ofPowerSeries ℤ (ZMod 2) (combQI_rD k) ∈ artTower_Ly k ∧
      combQI_sectionD k =
        PowerSeries.expand (2 ^ k) (pow_ne_zero k two_ne_zero) (combQI_sectionRoot k) ∧
      ∀ j : ℕ, j < 2 ^ k → modTwoJet artTower_Uy j = modTwoJet (combQI_rD k) j :=
  ⟨fun n ↦ combQI_lucas_sum k n, combQI_rD_coe_neg k, combQI_rD_mem k,
    combQI_sectionD_eq_expand k, fun j hj ↦ combQI_jet_rD k j hj⟩

/-- **Audit GRp3** (tex l.2114-2128, proof of `thm:growth`): for dyadic `d = 2^{n-3} ≥ 4` there
is `1 ≤ j < 8d` with, for `Z = S_j`, `e = [𝔽₂(y, Z) : 𝔽₂(y)]`, `h = e · pole_∞ Z`, `w = 3j`:
`e (4d+3) j < h`, `dim 𝒲_U(13h) ≥ h³/(8we)` and `dim 𝒲_U(13h)/(13h)² > (4d+3)/4056`. Proved in
`CombQIGrowth.lean`. -/
theorem combQI_main_GRp3 (n : ℕ) (hn : 5 ≤ n) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2 ^ n ∧
      combQI_growthE j * ((4 * 2 ^ (n - 3) + 3) * j) < combQI_growthH j ∧
      combQI_growthH j ^ 3 ≤ 8 * (3 * j) * combQI_growthE j *
        Module.finrank (ZMod 2) (artTower_WeightSpan artTower_Uy (13 * combQI_growthH j)) ∧
      (4 * 2 ^ (n - 3) + 3) * (13 * combQI_growthH j) ^ 2 <
        4056 *
          Module.finrank (ZMod 2) (artTower_WeightSpan artTower_Uy (13 * combQI_growthH j)) :=
  combQI_growth_count n hn

/-- **Audit GRp5** (tex l.2135-2140, proof of `thm:growth`):
`[v^j](φ(y+v) - φ(y))^i = C(j-1, i-1) (1+y)^{-i-j}` for `j ≥ i ≥ 1`, and
`a_j(f)(φ(z)) = Σ_{i=1}^{j} C(j-1, i-1) (1+z)^{i+j} a_i(𝔍)(z)` for `f = 𝔍 ∘ φ`. Over `𝔽₂` the
sign `(-1)^{j-i}` of characteristic zero is `1`. Proved in `CombQIPhi.lean`. -/
theorem combQI_main_GRp5 :
    (∀ j i : ℕ, 1 ≤ i → i ≤ j → coeff j (combQI_phi_increment ^ i) =
        (Nat.choose (j - 1) (i - 1) : Ω) * ((1 + 𝐲 : Ω)⁻¹) ^ (i + j)) ∧
      ∀ (f : (ZMod 2)⟦X⟧) (j : ℕ), 1 ≤ j →
        modTwoJet (modTwoComp f artTower_Phi) j = ∑ i ∈ Finset.Icc 1 j,
          (Nat.choose (j - 1) (i - 1) : Ω) * ((1 + 𝐲 : Ω)⁻¹) ^ (i + j) *
            artTower_PhiL (modTwoJet f i) :=
  ⟨combQI_phi_increment_pow_coeff, combQI_jet_comp_phi_binomial⟩

/-! ## Non-holonomicity -/

/-- **Audit NHp1** (tex l.2189-2196, proof of `thm:nonhol`): the minimal orders over `ℂ(z)` and
`ℚ(z)` agree; for `G ∈ 1 + zℤ⟦z⟧` of minimal order `m`,
`dim_{ℚ(z)} Span {a_j(G)} = m`, and the reduced jets span a space of dimension `s ≤ m` over
`𝔽₂(z)`. Proved in `CombQINonhol.lean`. -/
theorem combQI_main_NHp1 (G : PowerSeries ℤ) (hG : constantCoeff G = 1) (m : ℕ) :
    (combQI_IsMinOrder (PowerSeries.map (algebraMap ℚ ℂ)
        (PowerSeries.map (Int.castRingHom ℚ) G)) m ↔
      combQI_IsMinOrder (PowerSeries.map (Int.castRingHom ℚ) G) m) ∧
    (combQI_IsMinOrder (PowerSeries.map (Int.castRingHom ℚ) G) m →
      Module.finrank (RatFunc ℚ) (Submodule.span (RatFunc ℚ) (Set.range fun j : ℕ ↦
        (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (Int.castRingHom ℚ) (hasseObsJet G j)) :
          LaurentSeries ℚ))) = m ∧
      Module.Finite (RatFunc (ZMod 2))
        (Submodule.span (RatFunc (ZMod 2)) (Set.range (hasseObsJetBar 2 G))) ∧
      Module.finrank (RatFunc (ZMod 2))
        (Submodule.span (RatFunc (ZMod 2)) (Set.range (hasseObsJetBar 2 G))) ≤ m) :=
  ⟨combQI_minOrder_descent _ m, fun hm ↦
    ⟨combQI_finrank_jets_eq_minOrder G hG m hm, combQI_reduced_jets_finrank_le G hG m hm⟩⟩

/-! ## Differential algebra and the weighted upper bound -/

/-- **Audit THp1** (tex l.1320, proof of `lt:cor:thermo`): for a derivation `D` of a field `L`
of characteristic zero preserving a subfield `K`: an element is differentially algebraic iff
`K⟨h⟩` has finite transcendence degree; the compositum of two such differential fields has
finite transcendence degree; differentially algebraic elements are closed under sums, products
and inverses; and if `D h` is differentially algebraic, so is `h`. Proved in
`CombQIDiffAlg.lean` (also differences, quotients, elements of `K`, `h ↦ D h`). -/
theorem combQI_main_THp1 {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero L]
    (D : Derivation ℤ L L)
    (hK : ∀ k : K, D (algebraMap K L k) ∈ Set.range (algebraMap K L)) :
    (∀ h : L, combQI_IsDiffAlg K D h ↔
      Algebra.trdeg K (combQI_diffField K D h) < Cardinal.aleph0) ∧
    (∀ f g : L, combQI_IsDiffAlg K D f → combQI_IsDiffAlg K D g →
      Algebra.trdeg K ↥(combQI_diffField K D f ⊔ combQI_diffField K D g) < Cardinal.aleph0 ∧
        combQI_IsDiffAlg K D (f + g) ∧ combQI_IsDiffAlg K D (f * g)) ∧
    (∀ f : L, combQI_IsDiffAlg K D f → combQI_IsDiffAlg K D f⁻¹) ∧
    ∀ h : L, combQI_IsDiffAlg K D (D h) → combQI_IsDiffAlg K D h :=
  ⟨fun h ↦ combQI_isDiffAlg_iff_trdeg D hK h,
    fun _ _ hf hg ↦ ⟨combQI_trdeg_sup_diffField_lt D hK hf hg, combQI_isDiffAlg_add D hK hf hg,
      combQI_isDiffAlg_mul D hK hf hg⟩,
    fun _ hf ↦ combQI_isDiffAlg_inv D hK hf, fun _ hd ↦ combQI_isDiffAlg_of_deriv D hK hd⟩

/-- **Audit HIp1** (tex l.2222-2240, proof of `lem:hilbert`): if `z, h, …, h^{(r)}` are
algebraically dependent over `ℚ` (`D z = 1`, `z` transcendental), there are `r₀ ≤ r` and a
relation `Q` with nonzero separant `s` such that `s · h^{(r₀+1)} = -(Q_z + Σ_{j<r₀} Q_{Y_j}
h^{(j+1)})`, the algebra `A = ℚ[z, h, …, h^{(r₀)}, s⁻¹]` is stable under `D`, and
`trdeg_ℚ A = r₀ + 1 ≤ r + 1`. Stated for a field `L` of characteristic zero with a derivation
(intended instance `L = ℚ⸨z⸩`); the manuscript's `dim A` is `trdeg_ℚ Frac A`, the form stated
here. Proved in `CombQIHilbertAlg.lean`; `combQI_hilbert_algebra_of_trdeg` has the literal
hypothesis `trdeg_{ℚ(z)} ℚ(z)⟨h⟩ ≤ r`. -/
theorem combQI_main_HIp1 {L : Type*} [Field L] [CharZero L] (D : Derivation ℚ L L) (z h : L)
    (hDz : D z = 1) (hz : Transcendental ℚ z) (r : ℕ)
    (hdep : ¬ AlgebraicIndependent ℚ (fun i : Fin (r + 2) ↦ combQI_jet D z h i)) :
    ∃ (r₀ : ℕ) (Q : MvPolynomial (Fin (r₀ + 2)) ℚ), r₀ ≤ r ∧
      AlgebraicIndependent ℚ (fun i : Fin (r₀ + 1) ↦ combQI_jet D z h i) ∧
      MvPolynomial.aeval (fun i : Fin (r₀ + 2) ↦ combQI_jet D z h i) Q = 0 ∧
      combQI_separant D z h Q ≠ 0 ∧
      combQI_separant D z h Q * combQI_jet D z h (r₀ + 2) =
        -(MvPolynomial.aeval (fun i : Fin (r₀ + 2) ↦ combQI_jet D z h i)
            (MvPolynomial.pderiv 0 Q) +
          ∑ j : Fin r₀, MvPolynomial.aeval (fun i : Fin (r₀ + 2) ↦ combQI_jet D z h i)
            (MvPolynomial.pderiv j.succ.castSucc Q) * combQI_jet D z h (j + 2)) ∧
      (∀ a ∈ combQI_hilbertAlg D z h Q, D a ∈ combQI_hilbertAlg D z h Q) ∧
      Algebra.trdeg ℚ ↥(combQI_hilbertAlg D z h Q) = ((r₀ + 1 : ℕ) : Cardinal) :=
  combQI_hilbert_algebra D z h hDz hz r hdep

/-- **Audit HIp2** (tex l.2241-2251, proof of `lem:hilbert`; Noether normalisation,
Eisenbud Theorem 13.3, for the instance used): for a domain `A` generated over a field `k` by
`x_1, …, x_q` and the filtration `A_n` by total degree in the `x_i`, with `s₀ = trdeg_k A`
(`= dim A`) there are `D`, `C₀ ≥ 1` with `dim_k A_n ≤ D · C(C₀ n + s₀, s₀)`. Proved in
`CombQINoether.lean` (`combQI_noether_expansion` is `A_n ⊆ Σ_k B_{≤ C₀ n} e_k`,
`combQI_noether_finrank_O` the `O((n+1)^s)` form). -/
theorem combQI_main_HIp2 {k : Type v} {A : Type u} [Field k] [CommRing A] [Algebra k A]
    [IsDomain A] {q : ℕ} (x : Fin q → A) (hx : Algebra.adjoin k (Set.range x) = ⊤) :
    ∃ s₀ D C₀ : ℕ, 1 ≤ C₀ ∧ (s₀ : Cardinal.{u}) = Algebra.trdeg k A ∧
      ∀ n : ℕ, Module.finrank k ↥(combQI_degFilt k x n) ≤ D * Nat.choose (C₀ * n + s₀) s₀ :=
  combQI_noether_finrank_le x hx

/-! ## Lossy reformulations completed -/

/-- **Reformulation (1), audit T-ME1..7** (tex l.246-255, `thm:mer`): with `𝕄 = Mer(ℂ)` the
subfield `combQI_merField` of `ℂ⸨z⸩` of Laurent expansions at `0` of functions meromorphic on
`ℂ` (`combQI_coe_merField`), `trdeg_𝕄 𝕄(h) = 1` for `h ∈ {F, H, G, P, 𝒰, 𝒵}`; here `𝒵` is the
named series `combQI_Z`. Proved in `CombQIMer.lean` from `artMer_main`. -/
theorem combQI_main_thm_mer :
    (combQI_merField : Set (LaurentSeries ℂ)) = combQI_merSet ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin artMerF) = 1 ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin artMerH) = 1 ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin artMerG) = 1 ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin artMerP) = 1 ∧
      (∀ J : ℂ, J ≠ 0 →
        Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin (artMerEnergy J)) = 1) ∧
      Algebra.trdeg ↥combQI_merField ↥(combQI_merAdjoin combQI_Z) = 1 :=
  ⟨combQI_coe_merField, combQI_thm_mer.1, combQI_thm_mer.2.1, combQI_thm_mer.2.2.1,
    combQI_thm_mer.2.2.2.1, combQI_thm_mer.2.2.2.2.1,
    combQI_thm_mer.2.2.2.2.2 combQI_Z combQI_Z_sq⟩

/-- **Reformulation (1), second clause** (tex l.252-255, `thm:mer`): the differential field
`ℂ(z)⟨Γ(z), ζ(z)⟩` is the subfield `combQI_gammaZetaField` of `ℂ⸨z⸩` generated by the
constants, `z` and the Laurent expansions at `0` of all derivatives of `Γ` and `ζ`; it is
stable under `d/dz`, contained in `Mer(ℂ)`, and each of `F, H, G, P, 𝒰, 𝒵` is transcendental
over it. Proved in `CombQIMer.lean` and `CombQIMerDeriv.lean`. -/
theorem combQI_main_thm_mer_gammaZeta :
    (∀ x ∈ combQI_gammaZetaField, LaurentSeries.derivative ℂ x ∈ combQI_gammaZetaField) ∧
      combQI_gammaZetaField ≤ combQI_merField ∧
      Transcendental ↥combQI_gammaZetaField (HahnSeries.ofPowerSeries ℤ ℂ artMerF) ∧
      Transcendental ↥combQI_gammaZetaField (HahnSeries.ofPowerSeries ℤ ℂ artMerH) ∧
      Transcendental ↥combQI_gammaZetaField (HahnSeries.ofPowerSeries ℤ ℂ artMerG) ∧
      Transcendental ↥combQI_gammaZetaField (HahnSeries.ofPowerSeries ℤ ℂ artMerP) ∧
      (∀ J : ℂ, J ≠ 0 → Transcendental ↥combQI_gammaZetaField
        (HahnSeries.ofPowerSeries ℤ ℂ (artMerEnergy J))) ∧
      Transcendental ↥combQI_gammaZetaField (HahnSeries.ofPowerSeries ℤ ℂ combQI_Z) :=
  ⟨fun _ hx ↦ combQI_gammaZetaField_derivative_mem hx, combQI_gammaZetaField_le,
    combQI_thm_mer_gammaZeta.1, combQI_thm_mer_gammaZeta.2.1, combQI_thm_mer_gammaZeta.2.2.1,
    combQI_thm_mer_gammaZeta.2.2.2.1, combQI_thm_mer_gammaZeta.2.2.2.2.1,
    combQI_thm_mer_gammaZeta.2.2.2.2.2 combQI_Z combQI_Z_sq⟩

/-- **Reformulation (2), audit T-IN1..4, P-R2** (tex l.237-244, `thm:indep`, `eq:rank2`,
`eq:rank3`): the transcendence degrees over `K = ℂ(z)`, inside `ℂ⸨z⸩`:
`trdeg_K K(H, H') = trdeg_K K(𝒰, 𝒰') = 2` and `trdeg_K K(F, F', F'') = trdeg_K K(P, P', P'') = 3`.
Proved in `CombQITrdeg.lean` from `artIndep_main`. -/
theorem combQI_main_thm_indep :
    Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepH,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepH)} :
            Set (LaurentSeries ℂ))) = 2 ∧
      (∀ J : ℂ, J ≠ 0 → Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ (artIndepEnergy J),
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (artIndepEnergy J))} :
            Set (LaurentSeries ℂ))) = 2) ∧
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepF,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepF),
          HahnSeries.ofPowerSeries ℤ ℂ
            (PowerSeries.derivative (PowerSeries.derivative artIndepF))} :
            Set (LaurentSeries ℂ))) = 3 ∧
      Algebra.trdeg (RatFunc ℂ) (IntermediateField.adjoin (RatFunc ℂ)
        ({HahnSeries.ofPowerSeries ℤ ℂ artIndepP,
          HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative artIndepP),
          HahnSeries.ofPowerSeries ℤ ℂ
            (PowerSeries.derivative (PowerSeries.derivative artIndepP))} :
            Set (LaurentSeries ℂ))) = 3 :=
  combQI_thm_indep_trdeg

/-- **Reformulation (3), audit I07 / T-NH1** (tex l.142-154, `eq:defs`): the partition function
per site as a named series `𝒵 = combQI_Z` with `𝒵(0) = 2`, `𝒵 = e^P`,
`𝒵² (1 - z²)³ = 4 G²`, and uniqueness of the branch. Proved in `CombQIPartition.lean`. -/
theorem combQI_main_partition :
    constantCoeff combQI_Z = 2 ∧
      combQI_Z = C (Complex.exp (Real.log 2 : ℂ)) *
        ((PowerSeries.exp ℂ).subst (artMerP - C (Real.log 2 : ℂ)) : PowerSeries ℂ) ∧
      combQI_Z ^ 2 * (1 - X ^ 2) ^ 3 = 4 * artMerG ^ 2 ∧
      (∀ Zs : PowerSeries ℂ, Zs ^ 2 * (1 - X ^ 2) ^ 3 = 4 * artMerG ^ 2 →
        constantCoeff Zs = 2 → Zs = combQI_Z) ∧
      artMerTranscendental combQI_Z :=
  ⟨combQI_Z_constantCoeff, combQI_Z_eq_exp, combQI_Z_sq, combQI_Z_unique,
    combQI_Z_transcendental⟩

/-- **Reformulation (4), audit L-DF4** (tex l.1915-1918 and l.1950-1956, `eq:basebound`): for
all `h ∈ L_d^*` and `j ≥ 1`, in norm units `V = -deg N_{L_d/𝔽₂(y)} = d · (-pole_∞)`,
`V(y^j D_y^{[j]} h / h) ≥ -(2j-1)(δ̃_d + 1 - d)` with the true different exponent `δ̃_d` of
`L_d/𝔽₂(y)` at infinity, hence `≥ -d (4d+2) j` by `combRD_deltaTilde_le`. Proved in
`CombQIBaseBound.lean` (with `CombQIBaseBoundGlue`, `CombQIBaseBoundMono`,
`CombQIBaseBoundDiff`): the valuation argument of `lem:local` (`combRD_hasse_core`) is applied
to `L_d` with the valuation of its place at infinity, without passing to the completion. -/
theorem combQI_main_basebound (n : ℕ) :
    (∀ h ∈ artTower_Ly n, h ≠ 0 → ∀ j : ℕ, 1 ≤ j →
      artTowerC3_Ge (artTower_Ly n) (algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h)
        (-(2 * j - 1) * ((combRD_deltaInf ↥(artTower_Ly n) : ℤ) + 1 - 2 ^ n))) ∧
      ∀ h ∈ artTower_Ly n, h ≠ 0 → ∀ j : ℕ, 1 ≤ j →
        artTowerC3_Ge (artTower_Ly n) (algebraMap 𝔽 Ω RatFunc.X ^ j * artTowerC3_D j h / h)
          (-(2 ^ n * (4 * 2 ^ n + 2) * j)) :=
  ⟨combQI_local_at_infty n, combQI_basebound n⟩

/-- **Reformulation (5), audit P-AC1, ACp1, ACp2, BC1, BC8** (tex l.1709-1811, Section 8 in the
coordinate `y`): `ψ(a) = (1+y) ψ(b)³` and the formula for `f` (`eq:psia`);
`𝔽₂(y)(a_j(ψ∘a)) = 𝔽₂(y)(a_j(ψ∘b)) = L_d`; `𝔽₂(y)(a_j(U) : j < N) = L_N = 𝔽₂(y) K_N`
(`eq:actualfield`); the truncated gauge relation `eq:trunc-gauge`. The gauge identity
`eq:Ugauge` in `y` is `combQI_Ugauge_y`. Proved in `CombQIYCoord.lean`. -/
theorem combQI_main_ycoord (n : ℕ) :
    modTwoComp combI2_psi combQI_a = (1 + X) * modTwoComp combI2_psi combQI_b ^ 3 ∧
      (1 + X) * modTwoComp combI2_psi combQI_b * modTwoComp modTwoJz artTower_Phi =
        modTwoComp modTwoD artTowerC4_s ^ 3 * modTwoComp modTwoD (artTowerC4_s ^ 3) ^ 9 ∧
      (modTwoJetField (modTwoComp combI2_psi combQI_a) (2 ^ n) =
          modTwoJetField (modTwoComp combI2_psi combQI_b) (2 ^ n) ∧
        modTwoJetField (modTwoComp combI2_psi combQI_b) (2 ^ n) = artTower_Ly n) ∧
      (artTower_Ly n = thetaTowerField (modTwoComp combI2_q0 combQI_b) n ∧
        artTower_Ly n = thetaTowerField artTowerC4_s n) ∧
      (X : PowerSeries Ω) ^ (8 * 2 ^ n) ∣
        modTwoNormTaylor artTower_Uy *
            modTwoNormTaylor (modTwoComp combI2_psi combQI_b) ^ (7 + 10 * thetaTowerMu n) -
          modTwoNormTaylor (combQI_Astar n) :=
  ⟨combQI_psi_a, combQI_f_eq, combQI_jetField_psi n, combQI_Ly_eq_thetaField n,
    combQI_trunc_gauge n⟩

end Ising3D
