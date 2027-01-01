import Ising.PaperII.MagneticField.CartierSystems.Bstar

/-!
# Stage ExAN: joint automaticity and the two-variable Frobenius system

Entry points for `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, one
per inventory entry of the stage:

* `exAN_main_J66b`: Theorem `field:local-auto`, clause (b) (tex l.789-790): the arrays
  `h_{i,k}` and `a_{m,k}` have effectively constructible finite joint binary kernels modulo
  every `2^p`;
* `exAN_main_J126`: the automaticity half of the proof (tex l.4087-4089): Cartier systems of the
  rational arrays, closure under products and multi-input affine summation, `L = 2m + 5` odd and
  `L^{-3}` periodic, exact stabilisation, automaticity of both Euler derivatives, index shift
  for `∂_v`;
* `exAN_main_J77d`: Theorem `field:transform`, clause (d) (tex l.855-856): the scaled array
  `b*_{n,j}`, extended by zero, has an effectively constructible finite joint binary kernel
  modulo every `2^p` (`exAN_bstar_auto`);
* `exAN_main_J127`: the two-variable Frobenius system `field:frobenius` (tex l.4091-4096), in
  generic form for every finite padding-invariant two-input system with output in `F₂`;
* `exAN_main_J82`: the assertion of tex l.880 for the machine of `b*`: its binary digit series
  are algebraic and separable over `F₂(U, V)`, they satisfy the joint Frobenius system, and the
  solution field has a faithful finite Galois representation.

Also proved in this stage (file `ExANBstar.lean`), for stage ExAO: `exAN_beta_col_isAuto`, the
automaticity of the columns `n ↦ β_{n,j} mod 2^p` of the unscaled coefficients.

Conventions: two-index arrays are functions `(Fin 2 → ℕ) → ZMod (2^p)`; index `0` is the first
paper index (the thermal order `i` or `m`, or `n` for `b*`), index `1` the second (the field
order `k`, or `j` for `b*`). "Effectively constructible finite joint binary kernel" is stated in
the effective form of the zero-field stage AO: an explicit finite system (`cubAL_StateSys 2`)
whose state set depends on `p` only, which produces the array (`cubAL_Gen`), is
padding-invariant (`cubAL_PadInv`) and has an explicit bound on its number of states;
`cubAL_IsAuto` (finite joint binary kernel) and the kernel bound follow.
-/

set_option autoImplicit false

namespace Ising3D

open scoped Matrix

/-- **Inventory J66, clause (b): Theorem `field:local-auto` (tex l.789-790), "for every fixed
`p ≥ 1`, both arrays have effectively constructible finite joint binary kernels modulo `2^p`;
the states read the paired binary digits of the two indices and are independent of the
subsequently requested indices".** For every `p` (the hypothesis `p ≥ 1` is not needed), for the
array `(i, k) ↦ h_{i,k} mod 2^p` of the thermal derivative `∂_v Φ` and the array
`(m, k) ↦ a_{m,k} mod 2^p` of the magnetic derivative `q ∂_q Φ` (equation
`field:ht-coefficients`; the arrays are characterised by the first clause of each block):
the explicit finite systems `exAN_hSys p`, `exAN_aSys p`, whose state sets `exAN_hState p`,
`exAN_aState p` depend on `p` only, read the paired binary digits of the two indices, least
significant first, and
* output the array entry for every common word length containing both binary expansions;
* are invariant under zero-digit padding;
* have at most `exAN_hBound p`, `exAN_aBound p` states (explicit functions of `p` and of the
  fixed local data);
* hence the arrays are jointly `2`-automatic, with at most that many kernel elements. -/
theorem exAN_main_J66b (p : ℕ) :
    ((∀ (i k : ℕ) (z : ℤ), exAI_hQ i k = z → exAN_hArr p ![i, k] = (z : ZMod (2 ^ p))) ∧
      cubAL_Gen (exAN_hSys p) (exAN_hInit p) (exAN_hArr p) ∧ cubAL_PadInv (exAN_hSys p) ∧
      Nat.card (exAN_hState p) ≤ exAN_hBound p ∧ cubAL_IsAuto (exAN_hArr p) ∧
      (cubAL_kernel (exAN_hArr p)).ncard ≤ exAN_hBound p) ∧
    ((∀ (m k : ℕ) (z : ℤ), exAI_aQ m k = z → exAN_aArr p ![m, k] = (z : ZMod (2 ^ p))) ∧
      cubAL_Gen (exAN_aSys p) (exAN_aInit p) (exAN_aArr p) ∧ cubAL_PadInv (exAN_aSys p) ∧
      Nat.card (exAN_aState p) ≤ exAN_aBound p ∧ cubAL_IsAuto (exAN_aArr p) ∧
      (cubAL_kernel (exAN_aArr p)).ncard ≤ exAN_aBound p) :=
  ⟨⟨fun i k z hz ↦ exAN_hArr_spec p i k z hz, (exAN_local_auto p).1⟩,
    fun m k z hz ↦ exAN_aArr_spec p m k z hz, (exAN_local_auto p).2⟩

/-- **Inventory J126 (automaticity), tex l.4087-4089.** Fix `p` and an Euler derivative
`𝒟 = x_i ∂_{x_i}` (`i = 0`: `v ∂_v`, `i = 1`: `q ∂_q`).
(1) "The local rational coefficient arrays have constructible finite joint kernels by theorem
`mod:thm-rational`": every array `ĝ_{lab} mod 2^p` of stage ExAM's normal form is produced on
`ℕ⁵` by the Cartier system `exAN_greenSys p lab`, padding-invariant, on a common state set with
at most `(2^p)^{(22μ_p + 1)(44μ_p + 1)^4}` numerator states.
(2) "Closure under products and the multi-input affine summation just proved constructs the
desired residue machine": every term of `exAM_terms p i` has an explicit system producing its
value, and the product system `exAN_nfSys p i` produces
`(m, k) ↦ [v^m q^k] 𝒟P_L/P_L mod 2^p` with `L = 2m + 5`.
(3) "The size `L = 2m + 5` [...] is odd, so multiplication by `L^{-3}` is periodic modulo
`2^p`": `L` is odd, `L³ · L^{-3} = 1`, `L^{-3}` has period `2^{p-1}` in `m`, and is produced by
a padding-invariant residue system.
(4) "It gives exactly the normalized stable coefficient by locality": the integer
`exAN_eulZ i m k` is the coefficient of `v^m q^k` of `𝒟 Φ`, and
`exAN_eulZ i m k · L³ = [v^m q^k] 𝒟P_L/P_L`.
(5) "This proves automaticity of both Euler derivatives": the product system
`exAN_eulRawSys p i` produces `(m, k) ↦ [v^m q^k] 𝒟 Φ mod 2^p`, which is jointly automatic.
(6) "For the ordinary thermal derivative, shift the thermal index by one using the affine
summation theorem": `[v^{m+1} q^k] v ∂_v Φ = h_{m,k}`, `[v^m q^k] q ∂_q Φ = a_{m,k}`, and the
substitution system `exAN_hRawSys p` produces `(i, k) ↦ h_{i,k} mod 2^p`. -/
theorem exAN_main_J126 (p : ℕ) (i : Fin 2) :
    ((∀ lab : exAM_Lab,
        cubAL_Gen (exAN_greenSys p lab) (exAN_greenInit p lab)
          (fun y ↦ ((exAM_ghat lab fun t ↦ (y t : ℤ) : ℤ) : ZMod (2 ^ p))) ∧
        cubAL_PadInv (exAN_greenSys p lab)) ∧
      Nat.card (cubAL_numState p (exAN_greenBound p)) ≤
        (2 ^ p) ^ ((22 * cubAL_mu p + 1) * (44 * cubAL_mu p + 1) ^ 4)) ∧
    ((∀ T ∈ exAM_terms p i,
        cubAL_Gen (exAN_termSys p T) (exAN_termInit p T) (exAM_termVal T)) ∧
      cubAL_Gen (exAN_nfSys p i) (exAN_nfInit p i)
        (fun n ↦ ((MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
          (exAL_logderZ (2 * n 0 + 5) i) : ℤ) : ZMod (2 ^ p)))) ∧
    ((∀ m : ℕ, Odd (2 * m + 5)) ∧
      (∀ n : Fin 2 → ℕ, ((2 * n 0 + 5 : ℕ) : ZMod (2 ^ p)) ^ 3 * exAN_Linv p n = 1) ∧
      (∀ n n₁ : Fin 2 → ℕ, n₁ 0 = n 0 + 2 ^ (p - 1) → exAN_Linv p n₁ = exAN_Linv p n) ∧
      cubAL_Gen (exAN_LinvSys p) (cubAO_linInit p) (exAN_Linv p) ∧
      cubAL_PadInv (exAN_LinvSys p)) ∧
    ((∀ m k : ℕ,
        MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k)
          (exAL_euler i exAI_Phi) = ((exAN_eulZ i m k : ℤ) : ℚ)) ∧
      ∀ n : Fin 2 → ℕ, exAN_eulZ i (n 0) (n 1) * ((2 * n 0 + 5 : ℕ) : ℤ) ^ 3 =
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
          (exAL_logderZ (2 * n 0 + 5) i)) ∧
    (cubAL_Gen (exAN_eulRawSys p i) (exAN_eulRawInit p i) (exAN_eulArr p i) ∧
      cubAL_IsAuto (exAN_eulArr p i)) ∧
    ((∀ m k : ℕ, exAN_eulZ 0 (m + 1) k = exAI_h m k) ∧
      (∀ m k : ℕ, exAN_eulZ 1 m k = exAI_a m k) ∧
      cubAL_Gen (exAN_hRawSys p) (exAN_hRawInit p) (exAN_hArr p)) :=
  ⟨⟨fun lab ↦ ⟨exAN_greenSys_gen p lab, exAN_greenSys_padInv p lab⟩,
      exAN_greenState_card_le p⟩,
    ⟨fun T hT ↦ exAN_termSys_gen p T (exAM_terms_WF p i T hT), exAN_nfSys_gen_logder p i⟩,
    ⟨exAN_L_odd, exAN_L_mul_Linv p, exAN_Linv_periodic p, exAN_LinvSys_gen p,
      exAN_LinvSys_padInv p⟩,
    ⟨fun m k ↦ by rw [exAL_coeff_euler, exAN_eulZ_cast], exAN_eulZ_spec i⟩,
    ⟨exAN_eulRawSys_gen p i, cubAL_isAuto_of_gen _ _ (exAN_eulRawSys_gen p i)⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, exAN_hRawSys_gen p⟩

/-- **Inventory J77, clause (d): Theorem `field:transform` (tex l.855-856), "the array
`b*_{n,j}` (extended by zero at `n = 0` and `j > 2n`) has an effectively constructible finite
joint binary kernel modulo every fixed `2^p`".** Here `b*_{n,j} = [d^j] B_n(1 - 4d)` is stage
ExAJ's `exAJ_bstar n j`, and `exAN_bstarArr p` is the array of the residues modulo `2^p`,
extended by zero (first clause; index `0` is `n`, index `1` is `j`). For every `p` the explicit
finite system `exAN_bstarSys p`, whose state set `exAN_bstarState p` depends on `p` only, reads
the paired binary digits of `(n, j)`, least significant first, and
* outputs the array entry for every common word length containing both binary expansions;
* is invariant under zero-digit padding;
* has at most `exAN_bstarBound p` states;
* hence the array is jointly `2`-automatic, with at most that many kernel elements.
The system is the bounded affine summation system (stage ExAD) of the division-free magnetic
transform `field:magnetic-transform` (stage ExAJ), fed by the system of the magnetic array
`a_{m,k} mod 2^p` and two Cartier systems of `1 - U(1 + V)` (tex l.866-867). -/
theorem exAN_main_J77d (p : ℕ) :
    (∀ nj : Fin 2 → ℕ, exAN_bstarArr p nj =
      if nj 0 = 0 ∨ 2 * nj 0 < nj 1 then 0
      else ((exAJ_bstar (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p))) ∧
    cubAL_Gen (exAN_bstarSys p) (exAN_bstarInit p) (exAN_bstarArr p) ∧
    cubAL_PadInv (exAN_bstarSys p) ∧ Nat.card (exAN_bstarState p) ≤ exAN_bstarBound p ∧
    cubAL_IsAuto (exAN_bstarArr p) ∧
    (cubAL_kernel (exAN_bstarArr p)).ncard ≤ exAN_bstarBound p :=
  ⟨exAN_bstarArr_eq_ite p, exAN_bstar_auto p⟩

/-- **Inventory J127 (tex l.4091-4096) and the generic part of J82 (tex l.880): the
two-variable Frobenius system `field:frobenius`**, for every finite padding-invariant system
`sys` reading pairs of binary digits with output in `F₂` (in the paper: a specified binary
digit of the output of the machine for `b*`, see `exAN_bstarDigitSys`). With `D_s ∈ F₂⟦U, V⟧`
the coefficient series of the state `s`, `K = F₂(U, V)`, `M = ∑_{i,j} U^i V^j T_{ij}`, `K̄` an
algebraic closure of `K` and `A` the algebraic closure of `K` in `Frac F₂⟦U, V⟧`:
1. `D_s = ∑_{i,j ∈ {0,1}} U^i V^j D_{δ_{ij}(s)}²` and `D_s(0, 0) = out(s)`;
2. "the constant terms select the formal solution": a family with these constant terms solving
   the system is `D`;
3. `D = M D^{[2]}` over `K`; the digit functions `D_s` are algebraic and separable over `K`,
   and generate a finite separable extension;
4. `K`-embeddings `ι : A → K̄` exist; for every one, `ι(D)` lies in the solution space `S_M` and
   every `ι(D_s)` in the solution field `N_M`;
5. "the corresponding solution field has a faithful finite Galois representation": `S_M` is a
   finite `F₂`-vector space of dimension `r ≤ |S|`, `N_M / K` is finite Galois, `Gal(N_M / K)`
   acts faithfully on `S_M`, embeds into `GL_r(F₂)` in every basis, and
   `[N_M : K] ≤ ∏_{i<r} (2^r - 2^i)`. -/
theorem exAN_main_J127 {S : Type*} [Fintype S] [DecidableEq S]
    (sys : cubAL_StateSys 2 S (ZMod 2)) (hpad : cubAL_PadInv sys) (Kbar : Type*) [Field Kbar]
    [Algebra exAN_K2 Kbar] [IsAlgClosure exAN_K2 Kbar] [Module (ZMod 2) Kbar] :
    ((∀ s, exAN_stateSeries sys s =
        ∑ ε : Fin 2 → Fin 2, MvPowerSeries.X 0 ^ (ε 0 : ℕ) * MvPowerSeries.X 1 ^ (ε 1 : ℕ) *
          exAN_stateSeries sys (sys.trans ε s) ^ 2) ∧
      ∀ s, MvPowerSeries.constantCoeff (exAN_stateSeries sys s) = sys.out s) ∧
    (∀ E : S → MvPowerSeries (Fin 2) (ZMod 2),
      (∀ s, MvPowerSeries.constantCoeff (E s) = sys.out s) →
      (∀ s, E s = ∑ ε : Fin 2 → Fin 2,
        MvPowerSeries.X 0 ^ (ε 0 : ℕ) * MvPowerSeries.X 1 ^ (ε 1 : ℕ) *
          E (sys.trans ε s) ^ 2) →
      E = exAN_stateSeries sys) ∧
    (exAN_stateFrac sys =
        (exAN_frobMat sys).map (algebraMap exAN_K2 exAN_L2) *ᵥ exAN_stateFrac sys ^ 2 ∧
      (∀ s, IsAlgebraic exAN_K2 (exAN_stateFrac sys s)) ∧
      (∀ s, IsSeparable exAN_K2 (exAN_stateFrac sys s)) ∧
      FiniteDimensional exAN_K2
        (IntermediateField.adjoin exAN_K2 (Set.range (exAN_stateFrac sys))) ∧
      Algebra.IsSeparable exAN_K2
        (IntermediateField.adjoin exAN_K2 (Set.range (exAN_stateFrac sys)))) ∧
    (Nonempty (algebraicClosure exAN_K2 exAN_L2 →ₐ[exAN_K2] Kbar) ∧
      ∀ (ι : algebraicClosure exAN_K2 exAN_L2 →ₐ[exAN_K2] Kbar)
        (v : S → algebraicClosure exAN_K2 exAN_L2),
        (∀ s, (v s : exAN_L2) = exAN_stateFrac sys s) →
          (fun s ↦ ι (v s)) ∈ cubAP_SolSet exAN_K2 Kbar (exAN_frobMat sys) ∧
            ∀ s, ι (v s) ∈ cubAP_NM exAN_K2 Kbar (exAN_frobMat sys)) ∧
    (Finite (cubAP_SolSet exAN_K2 Kbar (exAN_frobMat sys)) ∧
      Nat.card (cubAP_SolSet exAN_K2 Kbar (exAN_frobMat sys)) =
        2 ^ cubAP_solDim exAN_K2 Kbar (exAN_frobMat sys) ∧
      cubAP_solDim exAN_K2 Kbar (exAN_frobMat sys) ≤ Fintype.card S ∧
      FiniteDimensional exAN_K2 (cubAP_NM exAN_K2 Kbar (exAN_frobMat sys)) ∧
      IsGalois exAN_K2 (cubAP_NM exAN_K2 Kbar (exAN_frobMat sys)) ∧
      Function.Injective (cubAP_galRep exAN_K2 Kbar (exAN_frobMat sys)) ∧
      (∀ b : Module.Basis (Fin (cubAP_solDim exAN_K2 Kbar (exAN_frobMat sys))) (ZMod 2)
          (cubAP_SolSet exAN_K2 Kbar (exAN_frobMat sys)),
        Function.Injective (cubAP_galMatrix exAN_K2 Kbar (exAN_frobMat sys) b)) ∧
      Module.finrank exAN_K2 (cubAP_NM exAN_K2 Kbar (exAN_frobMat sys)) ≤
        ∏ i ∈ Finset.range (cubAP_solDim exAN_K2 Kbar (exAN_frobMat sys)),
          (2 ^ cubAP_solDim exAN_K2 Kbar (exAN_frobMat sys) - 2 ^ i)) :=
  exAN_frobenius sys hpad Kbar

/-- **Inventory J82 (tex l.880): "the binary digit series in the contracted coordinate are
algebraic in characteristic two and their joint Frobenius system has finite Galois
representations"**, for the machine of the scaled array `b*` (the coefficients of
`B_n(1 - 4d)` in the contracted coordinate `d`). Fix a precision `p`, a binary digit `i`, and
let `sys = exAN_bstarDigitSys p i` be the machine `exAN_bstarSys p` with output the digit
`ε_{p,i}`; let `K = F₂(U, V)` and `K̄` an algebraic closure of `K`.
1. The coefficient series of the distinguished state is the digit series of `b*`:
   `∑_{n,j} ε_{p,i}(b*_{n,j} mod 2^p) U^n V^j` (the array extended by zero).
2. The coefficient series `D_s` of all states satisfy the joint Frobenius system
   `D_s = ∑_{i,j ∈ {0,1}} U^i V^j D_{δ_{ij}(s)}²` (equation `field:frobenius`).
3. Every `D_s` is algebraic and separable over `K`.
4. The solution field `N_M` of the system is a finite Galois extension of `K`, its Galois group
   acts faithfully on the finite `F₂`-vector space `S_M` of solutions, and every `K`-embedding
   into `K̄` of the algebraic closure of `K` in `Frac F₂⟦U, V⟧` maps every `D_s` into `N_M`.
All clauses of `exAN_main_J127` hold for `sys` (apply it to `exAN_bstarDigitSys_padInv p i`).
The non-assertions of tex l.880 (no automaticity claim for the unscaled or the product arrays,
no analyticity claim) are not formalised. -/
theorem exAN_main_J82 (p i : ℕ) (Kbar : Type*) [Field Kbar] [Algebra exAN_K2 Kbar]
    [IsAlgClosure exAN_K2 Kbar] [Module (ZMod 2) Kbar] :
    (∀ n : Fin 2 → ℕ,
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
          (exAN_stateSeries (exAN_bstarDigitSys p i) (exAN_bstarInit p)) =
        cubAP_digit p i (exAN_bstarArr p n)) ∧
    (∀ s, exAN_stateSeries (exAN_bstarDigitSys p i) s =
      ∑ ε : Fin 2 → Fin 2, MvPowerSeries.X 0 ^ (ε 0 : ℕ) * MvPowerSeries.X 1 ^ (ε 1 : ℕ) *
        exAN_stateSeries (exAN_bstarDigitSys p i) ((exAN_bstarDigitSys p i).trans ε s) ^ 2) ∧
    (∀ s, IsAlgebraic exAN_K2 (exAN_stateFrac (exAN_bstarDigitSys p i) s) ∧
      IsSeparable exAN_K2 (exAN_stateFrac (exAN_bstarDigitSys p i) s)) ∧
    (FiniteDimensional exAN_K2
        (cubAP_NM exAN_K2 Kbar (exAN_frobMat (exAN_bstarDigitSys p i))) ∧
      IsGalois exAN_K2 (cubAP_NM exAN_K2 Kbar (exAN_frobMat (exAN_bstarDigitSys p i))) ∧
      Function.Injective (cubAP_galRep exAN_K2 Kbar (exAN_frobMat (exAN_bstarDigitSys p i))) ∧
      Finite (cubAP_SolSet exAN_K2 Kbar (exAN_frobMat (exAN_bstarDigitSys p i))) ∧
      ∀ (ι : algebraicClosure exAN_K2 exAN_L2 →ₐ[exAN_K2] Kbar)
        (a : algebraicClosure exAN_K2 exAN_L2) (s : exAN_bstarState p),
        (a : exAN_L2) = exAN_stateFrac (exAN_bstarDigitSys p i) s →
          ι a ∈ cubAP_NM exAN_K2 Kbar (exAN_frobMat (exAN_bstarDigitSys p i))) := by
  obtain ⟨⟨h1, -⟩, -, ⟨-, halg, hsep, -, -⟩, ⟨-, hemb⟩, hfin, -, -, hfd, hgal, hinj, -, -⟩ :=
    exAN_frobenius (exAN_bstarDigitSys p i) (exAN_bstarDigitSys_padInv p i) Kbar
  refine ⟨exAN_bstar_digitSeries p i, h1, fun s ↦ ⟨halg s, hsep s⟩, hfd, hgal, hinj, hfin,
    fun ι a s ha ↦ ?_⟩
  have hmem : ∀ t, exAN_stateFrac (exAN_bstarDigitSys p i) t ∈
      algebraicClosure exAN_K2 exAN_L2 := fun t ↦ mem_algebraicClosure_iff.mpr (halg t)
  have h := (hemb ι (fun t ↦ ⟨exAN_stateFrac (exAN_bstarDigitSys p i) t, hmem t⟩)
    fun _ ↦ rfl).2 s
  have e : a = ⟨exAN_stateFrac (exAN_bstarDigitSys p i) s, hmem s⟩ := Subtype.ext ha
  rw [e]
  exact h

end Ising3D
