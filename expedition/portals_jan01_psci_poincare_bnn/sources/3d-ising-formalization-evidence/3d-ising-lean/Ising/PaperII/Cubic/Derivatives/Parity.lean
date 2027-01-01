import Ising.PaperII.Cubic.Derivatives.Definitions
import Ising.PaperII.Cubic.BoundaryRecursion.Pressure

/-!
# Directional parity and the real pressure for all real couplings (stage AH)

`manuscript/cubic_ising_ams.tex`, tex 1766-1782 (inventory entry I48).

* `cubAH_even_card_dir`: an even edge set of lattice edges has an even number of edges in each
  direction. The proof is the spin change `σ_v ↦ (-1)^{v_i} σ_v` of the paper, applied to the
  high-temperature graphs: the character `χ(v) = (-1)^{v_i}` (`cubAH_oddSet`) multiplies the
  bond spin of an edge by `-1` exactly when the edge has direction `i`, while the product of the
  bond spins over an even edge set is `1`.
* `cubAH_P_even`, `cubAH_even_of_mem_support`: the cube polynomial `P^□_L` is even in each
  directional activity, `P^□_L(…, -t_i, …) = P^□_L(t)`, i.e. every monomial has even exponents.
* `cubAH_aeval_P_abs`, `cubAH_Zcube_abs`: hence `P^□_L(t) = P^□_L(|t|)` on `ℝ³`, and the cube
  partition function satisfies `Z_{C_N}(K) = Z_{C_N}(|K|)` (normalisation `Z = 2^{N³} ∏ cosh^{…}
  P^□_N(tanh K)` of stage AD).
* `cubAH_energy_spinChange`, `cubAH_Zcube_flip`: the spin change `σ_v ↦ (-1)^{v_i} σ_v` itself,
  `T ↦ T △ O_i` on minus sets, reverses the coupling `K_i`; hence reversing one directional
  coupling does not change `Z_{C_N}`.
* `cubAH_tendsto_p3`, `cubAH_p3_eq`: for every real `K`,
  `N⁻³ log Z_{C_N}(K) → p₃(K) = log 2 + Σ_i log cosh K_i + φ₃(|tanh K|)`, and this value is
  stage AD's `cubAD_p3 K` and the library's `pressure K 0`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-! ### The spin change `σ_v ↦ (-1)^{v_i} σ_v` -/

/-- The set `{v ∈ Λ : v_i odd}`: the minus set of the configuration `σ_v = (-1)^{v_i}` on `Λ`,
i.e. of the spin change `σ_v ↦ (-1)^{v_i} σ_v` applied to the all-plus configuration. -/
def cubAH_oddSet (Λ : Finset Site) (i : Fin 3) : Finset Site :=
  Λ.filter fun v ↦ Odd (v i)

/-- On `Λ`, the configuration with minus set `cubAH_oddSet Λ i` is `σ_v = (-1)^{v_i}`. -/
theorem cubAH_spin_oddSet {Λ : Finset Site} {v : Site} (hv : v ∈ Λ) (i : Fin 3) :
    spin (cubAH_oddSet Λ i) v = if Odd (v i) then -1 else 1 := by
  simp [spin, cubAH_oddSet, hv]

/-- The character `σ_v = (-1)^{v_i}` gives the bond spin `-1` on the lattice edges of direction
`i` and `+1` on the other lattice edges. -/
theorem cubAH_pairSpin_oddSet (Λ : Finset Site) (i : Fin 3) {e : Sym2 Site}
    (he : e ∈ latticeEdges Λ) :
    pairSpin (cubAH_oddSet Λ i) e = if cubAA_dir e = i then -1 else 1 := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
  rw [mem_bonds_iff] at hb
  rw [cubAA_dir_bond]
  simp only [pairSpin, Sym2.lift_mk]
  rw [cubAH_spin_oddSet hb.1, cubAH_spin_oddSet hb.2]
  have hcoord : (b.1 + unitVec b.2) i = b.1 i + if i = b.2 then 1 else 0 := by
    simp [unitVec, Pi.single_apply]
  rw [hcoord]
  by_cases hi : b.2 = i
  · subst hi
    by_cases ho : Odd (b.1 b.2)
    · have he : ¬ Even (b.1 b.2) := Int.not_even_iff_odd.2 ho
      simp [ho, he]
    · have he : Even (b.1 b.2) := Int.not_odd_iff_even.1 ho
      simp [ho, he]
  · have hi' : ¬ i = b.2 := fun h ↦ hi h.symm
    by_cases ho : Odd (b.1 i) <;> simp [ho, hi, hi']

/-- Over an even edge set `A` of lattice edges (`∂A = ∅`), the product of the bond spins of any
configuration is `1`: `∏_{e ∈ A} σ_e = ∏_v σ_v^{deg_A v}` and all degrees are even. -/
theorem cubAH_prod_pairSpin_eq_one (Λ : Finset Site) {A : Finset (Sym2 Site)}
    (hA : A ⊆ latticeEdges Λ) (hb : cubAA_bdry A = ∅) (T : Finset Site) :
    ∏ e ∈ A, pairSpin T e = 1 := by
  rw [cubAA_sp_prod_pairSpin Λ A (fun e he ↦ latticeEdges_valid Λ e (hA he)) T]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  have hev : Even (cubAA_deg A v) := by
    rw [← Nat.not_odd_iff_even, ← cubAA_mem_bdry, hb]
    exact Finset.notMem_empty v
  obtain ⟨k, hk⟩ := hev
  have hsq : spin T v ^ 2 = 1 := by
    unfold spin
    split_ifs <;> norm_num
  rw [hk, ← two_mul, pow_mul, hsq, one_pow]

/-- Directional parity of even edge sets (the cut/spin-change argument of tex 1766-1771): an even
set `A` of lattice edges (`∂A = ∅`) has an even number of edges in each direction `i`. -/
theorem cubAH_even_card_dir (Λ : Finset Site) {A : Finset (Sym2 Site)}
    (hA : A ⊆ latticeEdges Λ) (hb : cubAA_bdry A = ∅) (i : Fin 3) :
    Even (A.filter fun e ↦ cubAA_dir e = i).card := by
  have h1 := cubAH_prod_pairSpin_eq_one Λ hA hb (cubAH_oddSet Λ i)
  rw [Finset.prod_congr rfl (fun e he ↦ cubAH_pairSpin_oddSet Λ i (hA he)), Finset.prod_ite,
    Finset.prod_const, Finset.prod_const_one, mul_one] at h1
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 h1

/-! ### Parity of the cube polynomial -/

/-- The value of the cube polynomial at a point of any commutative ring:
`P^□_L(t) = Σ_{A ⊆ E(C_L), ∂A = ∅} ∏_{e ∈ A} t_{dir e}`. -/
theorem cubAH_aeval_P_eq_sum {R : Type*} [CommRing R] [Algebra ℤ R] (L : ℕ) (t : Fin 3 → R) :
    MvPolynomial.aeval t (cubAD_P L) =
      ∑ A ∈ (latticeEdges (cubAD_cube L)).powerset.filter (fun A ↦ cubAA_bdry A = ∅),
        ∏ e ∈ A, t (cubAA_dir e) := by
  rw [cubAD_P, MvPolynomial.aeval_rename, cubAA_P, map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [map_prod]
  simp [MvPolynomial.aeval_X]

/-- Sign invariance of the cube polynomial: if `c_j² = 1` for every direction, then
`P^□_L(c₁ t₁, c₂ t₂, c₃ t₃) = P^□_L(t₁, t₂, t₃)` over any commutative ring. -/
theorem cubAH_aeval_P_mul_sign {R : Type*} [CommRing R] [Algebra ℤ R] (L : ℕ) (c t : Fin 3 → R)
    (hc : ∀ j, c j ^ 2 = 1) :
    MvPolynomial.aeval (fun j ↦ c j * t j) (cubAD_P L) = MvPolynomial.aeval t (cubAD_P L) := by
  rw [cubAH_aeval_P_eq_sum, cubAH_aeval_P_eq_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise A cubAA_dir (fun e ↦ c (cubAA_dir e))]
  have hone : ∀ j : Fin 3, ∏ e ∈ A with cubAA_dir e = j, c (cubAA_dir e) = 1 := by
    intro j
    rw [Finset.prod_congr rfl (g := fun _ ↦ c j) (fun e he ↦ by
      rw [(Finset.mem_filter.1 he).2]), Finset.prod_const]
    obtain ⟨k, hk⟩ := cubAH_even_card_dir _ hA.1 hA.2 j
    rw [hk, ← two_mul, pow_mul, hc, one_pow]
  rw [Finset.prod_eq_one fun j _ ↦ hone j, one_mul]

/-- **Directional parity of `P^□_L`** (tex 1766-1771): the cube polynomial is even in each
directional activity, `P^□_L(…, -t_i, …) = P^□_L(t)` in `ℤ[t₁, t₂, t₃]`. -/
theorem cubAH_P_even (L : ℕ) (i : Fin 3) :
    MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℤ) i
      (-MvPolynomial.X i)) (cubAD_P L) = cubAD_P L := by
  have h := cubAH_aeval_P_mul_sign L (fun j ↦ if j = i then -1 else 1)
    (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℤ) (fun j ↦ by split_ifs <;> simp)
  rw [MvPolynomial.aeval_X_left_apply] at h
  have hf : Function.update (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) ℤ) i
      (-MvPolynomial.X i) = fun j ↦ (if j = i then -1 else 1) * MvPolynomial.X j := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [hf, h]

/-- **Directional parity of `P^□_L`, coefficient form**: every monomial `t^d` occurring in the
cube polynomial has even exponent `d_i` in each direction `i`. -/
theorem cubAH_even_of_mem_support (L : ℕ) {d : Fin 3 →₀ ℕ} (hd : d ∈ (cubAD_P L).support)
    (i : Fin 3) : Even (d i) := by
  set S := (latticeEdges (cubAD_cube L)).powerset.filter (fun A ↦ cubAA_bdry A = ∅)
  have hP : cubAD_P L = ∑ A ∈ S, MvPolynomial.monomial
      (∑ e ∈ A, Finsupp.single (cubAA_dir e) 1) (1 : ℤ) := by
    rw [← MvPolynomial.aeval_X_left_apply (cubAD_P L), cubAH_aeval_P_eq_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [MvPolynomial.monomial_sum_one]
    rfl
  rw [hP] at hd
  obtain ⟨A, hA, hdA⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hd)
  have hdeq := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hdA)
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  have hcard : d i = (A.filter fun e ↦ cubAA_dir e = i).card := by
    rw [hdeq, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_boole]
    rfl
  rw [hcard]
  exact cubAH_even_card_dir _ hA.1 hA.2 i

/-- On `ℝ³`, `P^□_L(t) = P^□_L(|t₁|, |t₂|, |t₃|)`. -/
theorem cubAH_aeval_P_abs (L : ℕ) (t : Fin 3 → ℝ) :
    MvPolynomial.aeval t (cubAD_P L) = MvPolynomial.aeval (fun j ↦ |t j|) (cubAD_P L) := by
  have ht : (fun j ↦ (if t j < 0 then -1 else 1) * |t j|) = t := by
    funext j
    by_cases h : t j < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (not_lt.1 h)]
  rw [← cubAH_aeval_P_mul_sign L (fun j ↦ if t j < 0 then -1 else 1) (fun j ↦ |t j|)
    (fun j ↦ by split_ifs <;> norm_num), ht]

/-! ### The partition function and the pressure for all real couplings -/

/-- `tanh |x| = |tanh x|`. -/
theorem cubAH_tanh_abs (x : ℝ) : Real.tanh |x| = |Real.tanh x| := by
  have hnn : ∀ y : ℝ, 0 ≤ y → 0 ≤ Real.tanh y := fun y hy ↦ by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 hy) (Real.cosh_pos _).le
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (hnn x h)]
  · have h1 := hnn (-x) (by linarith)
    rw [Real.tanh_neg] at h1
    rw [abs_of_neg h, Real.tanh_neg, abs_of_nonpos (by linarith)]

/-- The spin change turns every negative directional coupling into its absolute value on every
open cube (tex 1779-1781): `Z_{C_N}(K) = Z_{C_N}(|K₁|, |K₂|, |K₃|)` for every real `K`. Proved
through stage AD's normalisation `Z = 2^{N³} ∏_i cosh(K_i)^{N²(N-1)} P^□_N(tanh K)`, the evenness
of `cosh` and the directional parity of `P^□_N`. -/
theorem cubAH_Zcube_abs (N : ℕ) (K : Fin 3 → ℝ) :
    cubAD_Zcube N K = cubAD_Zcube N fun i ↦ |K i| := by
  rw [cubAD_pr_Zcube_eq, cubAD_pr_Zcube_eq]
  simp only [Real.cosh_abs, cubAH_tanh_abs]
  rw [cubAH_aeval_P_abs N (fun i ↦ Real.tanh (K i))]

/-- Changing spins by the configuration with minus set `O` multiplies them:
the configuration with minus set `T △ O` has spins `σ^T_v σ^O_v`. -/
theorem cubAH_spin_symmDiff (T O : Finset Site) (v : Site) :
    spin (symmDiff T O) v = spin T v * spin O v := by
  unfold spin
  by_cases h1 : v ∈ T <;> by_cases h2 : v ∈ O <;> simp [Finset.mem_symmDiff, h1, h2]

/-- The bond spins of `T △ O` are the products of those of `T` and of `O`. -/
theorem cubAH_pairSpin_symmDiff (T O : Finset Site) (e : Sym2 Site) :
    pairSpin (symmDiff T O) e = pairSpin T e * pairSpin O e := by
  induction e using Sym2.ind with
  | h u v =>
    simp only [pairSpin, Sym2.lift_mk, cubAH_spin_symmDiff]
    ring

/-- The spin change `σ_v ↦ (-1)^{v_i} σ_v` on the open cube (tex 1768-1770, 1779-1781): the
energy of the changed configuration `T △ O_i` at the couplings `K` is the energy of `T` at the
couplings with `K_i` reversed. -/
theorem cubAH_energy_spinChange (N : ℕ) (K : Fin 3 → ℝ) (i : Fin 3) (T : Finset Site) :
    ∑ e ∈ latticeEdges (cubAD_cube N),
        K (cubAA_dir e) * pairSpin (symmDiff T (cubAH_oddSet (cubAD_cube N) i)) e =
      ∑ e ∈ latticeEdges (cubAD_cube N),
        Function.update K i (-K i) (cubAA_dir e) * pairSpin T e := by
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [cubAH_pairSpin_symmDiff, cubAH_pairSpin_oddSet _ i he]
  by_cases h : cubAA_dir e = i
  · rw [h]
    simp
  · simp [h]

/-- Reversing the coupling of one direction does not change the cube partition function:
`Z_{C_N}(K₁, …, -K_i, …) = Z_{C_N}(K)`. The proof is the spin change `σ_v ↦ (-1)^{v_i} σ_v`,
a bijection `T ↦ T △ O_i` of the configurations of `C_N`. -/
theorem cubAH_Zcube_flip (N : ℕ) (K : Fin 3 → ℝ) (i : Fin 3) :
    cubAD_Zcube N (Function.update K i (-K i)) = cubAD_Zcube N K := by
  set O := cubAH_oddSet (cubAD_cube N) i
  have hO : O ⊆ cubAD_cube N := Finset.filter_subset _ _
  have hmem : ∀ T ∈ (cubAD_cube N).powerset, symmDiff T O ∈ (cubAD_cube N).powerset := by
    intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    intro v hv
    rcases Finset.mem_symmDiff.1 hv with ⟨hv1, -⟩ | ⟨hv1, -⟩
    · exact hT hv1
    · exact hO hv1
  unfold cubAD_Zcube cubAA_Z
  refine Finset.sum_nbij' (fun T ↦ symmDiff T O) (fun T ↦ symmDiff T O) hmem hmem
    (fun T _ ↦ symmDiff_symmDiff_cancel_right O T)
    (fun T _ ↦ symmDiff_symmDiff_cancel_right O T) fun T _ ↦ ?_
  rw [cubAH_energy_spinChange]

/-- **The real pressure for all real couplings** (tex 1772-1781): for every `K ∈ ℝ³`,
`N⁻³ log Z_{C_N}(K) → p₃(K) = log 2 + Σ_i log cosh K_i + φ₃(|tanh K|)`. -/
theorem cubAH_tendsto_p3 (K : Fin 3 → ℝ) :
    Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3) atTop
      (𝓝 (cubAH_p3 K)) := by
  have h := (cubAD_physical_pressure (fun i ↦ |K i|) (fun i ↦ abs_nonneg _)).1
  have e : (fun N : ℕ ↦ Real.log (cubAD_Zcube N fun i ↦ |K i|) / (N : ℝ) ^ 3) =
      fun N : ℕ ↦ Real.log (cubAD_Zcube N K) / (N : ℝ) ^ 3 :=
    funext fun N ↦ by rw [← cubAH_Zcube_abs]
  rw [e] at h
  simp only [Real.cosh_abs, cubAH_tanh_abs] at h
  exact h

/-- For every real `K`, the extended expression `p₃(K)` is stage AD's thermodynamic pressure
`cubAD_p3 K` and the library's pressure `pressure K 0`. -/
theorem cubAH_p3_eq (K : Fin 3 → ℝ) :
    cubAD_p3 K = cubAH_p3 K ∧ pressure K 0 = cubAH_p3 K :=
  ⟨(cubAH_tendsto_p3 K).limUnder_eq,
    tendsto_nhds_unique (cubAD_pr_tendsto_cube K) (cubAH_tendsto_p3 K)⟩

/-- For couplings `K_i ≥ 0` the extension agrees with eq. `bulk:physical-pressure`:
`p₃(K) = log 2 + Σ_i log cosh K_i + φ₃(tanh K)`. -/
theorem cubAH_p3_of_nonneg (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    cubAH_p3 K = Real.log 2 + ∑ i, Real.log (Real.cosh (K i)) +
      cubAD_phi3 fun i ↦ Real.tanh (K i) := by
  rw [← (cubAD_physical_pressure K hK).2.1]
  exact ((cubAH_p3_eq K).1).symm

end

end Ising3D
