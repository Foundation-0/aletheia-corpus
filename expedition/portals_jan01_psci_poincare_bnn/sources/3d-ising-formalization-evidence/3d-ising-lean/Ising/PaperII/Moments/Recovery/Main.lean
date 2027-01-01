import Ising.PaperII.Moments.Recovery.Product
import Ising.PaperII.Moments.Recovery.Scheme
import Ising.PaperII.Moments.Recovery.Density

/-!
# Stage ExAF: entry points (heights, exact recovery, residue scheme)

Leaf of stage ExAF of the formalisation of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` ("On the exact solution
of the three-dimensional Ising model"). One entry point per inventory entry of the stage; every
statement is universally quantified and nothing is evaluated.

* J36 (c), (d), (e) (tex 569-573), Theorem ons:height: the height bound (ons:height-bound),
  exact recovery, the residue scheme: `exAF_main_J36`;
* J37 (tex 577-585), (ons:residues), (ons:recovery): `exAF_main_J37`;
* J38 (tex 586-589), the arithmetic kernel (ons:arithmetic-kernel): `exAF_main_J38`;
* J53 (h) (tex 728-731), Theorem field:global, (field:height): `exAF_main_J53`;
* J101 (tex 3918-3922), the zero-free estimate (ons:zero-free-field) and `|q_m(y)| ≤ 34^m`:
  `exAF_main_J101`;
* J102 (tex 3923-3926), (ons:C-bound): `exAF_main_J102`;
* J103 (tex 3926-3933), the binomial chain for the coefficients of `B_n`: `exAF_main_J103`;
* J104 (tex 3934), the computation of the residues modulo `2^{9n}`: `exAF_main_J104`;
* J105 (tex 3939), the density, the Catalan inverse, the transform `D`, the sharper bounds:
  `exAF_main_J105`;
* J106 (tex 3940-3942), (field:B-height-proof): `exAF_main_J106`;
* J109 (tex 3955), the heights of the product polynomials `A_n`: `exAF_main_J109`.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

/-- **J36 (c), (d), (e): Theorem ons:height** (tex 569-573). For every `n ≥ 1`:
(c) the coefficients of `B_n` satisfy `|[y^k] B_n| < 2^{8n} ≤ 2^{9n-1}` (ons:height-bound);
(d) "`B_n` is recovered exactly by (ons:residues)-(ons:recovery)": for every integer
representative `r` of the residue `b_{n,k}`, `bal_{2^{9n}}(r) = [y^k] B_n`, and
`B_n = Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})`;
(e) "the residues can be computed directly modulo `2^{9n}` by the rooted recursion
(ons:local-moment)": for every finite `V` containing the lattice ball of radius `n - 1` about
the origin, the scheme of `exAF_residue_scheme` (rooted quotient of the root polynomials
`exAH_QVo V 0`, `exAH_QV V` modulo `2^{9n}`, then (ons:moment-poly), then the truncated
`(1-y)^{-n}`) outputs `C_n` modulo `2^{9n}` and every residue `b_{n,k}`, `0 ≤ k ≤ 2n`.
Clauses (a), (b) are `exAE_main_J36`. -/
theorem exAF_main_J36 (n : ℕ) (hn : 1 ≤ n) :
    (∀ k : ℕ, |(exAE_B n).coeff k| < 2 ^ (8 * n) ∧ (2 : ℤ) ^ (8 * n) ≤ 2 ^ (9 * n - 1)) ∧
    ((∀ (k : ℕ) (r : ℤ), (r : ZMod (2 ^ (9 * n))) = exAF_b n k →
        exAA_bal (2 ^ (9 * n)) r = (exAE_B n).coeff k) ∧
      exAE_B n = ∑ k ∈ Finset.range (2 * n + 1),
        C (exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ)) * X ^ k) ∧
    ∀ V : Finset Site, exAH_ball 0 (n - 1) ⊆ V →
      (∀ m : ℕ, 1 ≤ m → m ≤ n →
        exAF_schemeQ n V m = (exAE_q m).map (Int.castRingHom (ZMod (2 ^ (9 * n))))) ∧
      exAF_schemeC n V = (exAE_C n).map (Int.castRingHom (ZMod (2 ^ (9 * n)))) ∧
      ∀ k : ℕ, k ≤ 2 * n → exAF_schemeB n V k = exAF_b n k :=
  ⟨fun k ↦ ⟨(exAF_height n hn k).1, (exAF_height n hn k).2.1⟩,
    ⟨fun k r hr ↦ exAF_recovery n hn k r hr, exAF_B_eq_sum n hn⟩,
    fun V hV ↦ ⟨(exAF_residue_scheme n hn V hV).2.1, (exAF_residue_scheme n hn V hV).2.2.1,
      (exAF_residue_scheme n hn V hV).2.2.2.1⟩⟩

/-- **J37** (tex 577-585, (ons:residues), (ons:recovery)). The residue is
`b_{n,k} = [y^k] B_n mod 2^{9n}`; for `n ≥ 1` the balanced residue
`bal_m(r) = r - m ⌊r/m + 1/2⌋`, `m = 2^{9n}`, of ANY integer representative `r` of `b_{n,k}` is
the coefficient `[y^k] B_n`; on the canonical representative it is the balanced-residue operation
`cubAQ_bal` of Theorem bulk:recovery; and `B_n(y) = Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})`
(ons:recovery), as polynomials and at every real `y`. -/
theorem exAF_main_J37 (n : ℕ) (hn : 1 ≤ n) :
    (∀ k : ℕ, exAF_b n k = (((exAE_B n).coeff k : ℤ) : ZMod (2 ^ (9 * n)))) ∧
    (∀ (k : ℕ) (r : ℤ), (r : ZMod (2 ^ (9 * n))) = exAF_b n k →
      exAA_bal (2 ^ (9 * n)) r = (exAE_B n).coeff k) ∧
    (∀ k : ℕ, cubAQ_bal (9 * n) ((exAF_b n k).val : ℤ) = (exAE_B n).coeff k) ∧
    exAE_B n = ∑ k ∈ Finset.range (2 * n + 1),
      C (exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ)) * X ^ k ∧
    ∀ y : ℝ, ∑ k ∈ Finset.range (2 * n + 1),
      y ^ k * (exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ) : ℝ) = aeval y (exAE_B n) := by
  refine ⟨fun k ↦ rfl, fun k r hr ↦ exAF_recovery n hn k r hr, fun k ↦ ?_, exAF_B_eq_sum n hn,
    fun y ↦ exAF_inner_sum n hn y⟩
  have : NeZero (2 ^ (9 * n)) := ⟨by positivity⟩
  rw [← exAF_bal_val n hn k]
  refine (exAA_bal_eq_cubAQ_bal (9 * n) (by omega) _ (Int.natCast_nonneg _) ?_).symm
  exact_mod_cast ZMod.val_lt (exAF_b n k)

/-- **J38** (tex 586-589, (ons:arithmetic-kernel)). The arithmetic generating kernel
`A_iso(y, ξ) = Σ_{n ≥ 1} ξ^n Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})` (the definition `exAF_Aiso`)
is `Σ_{n ≥ 1} ξ^n B_n(y)`; the series has this sum whenever it is summable, in particular at
`y = e^{-4K}`, `ξ = d(K) x` for `K ≥ 0` and `0 ≤ x < 1`. -/
theorem exAF_main_J38 :
    (∀ y ξ : ℝ, exAF_Aiso y ξ = ∑' n : ℕ, ξ ^ (n + 1) * ∑ k ∈ Finset.range (2 * (n + 1) + 1),
      y ^ k * (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ)) ∧
    (∀ y ξ : ℝ, exAF_Aiso y ξ = ∑' n : ℕ, ξ ^ (n + 1) * aeval y (exAE_B (n + 1))) ∧
    (∀ y ξ : ℝ, Summable (fun n : ℕ ↦ ξ ^ (n + 1) * aeval y (exAE_B (n + 1))) →
      HasSum (fun n : ℕ ↦ ξ ^ (n + 1) * aeval y (exAE_B (n + 1))) (exAF_Aiso y ξ)) ∧
    ∀ K x : ℝ, 0 ≤ K → 0 ≤ x → x < 1 →
      HasSum (fun n : ℕ ↦ (exAE_d K * x) ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)))
        (exAF_Aiso (exAE_y K) (exAE_d K * x)) :=
  ⟨fun _ _ ↦ rfl, exAF_Aiso_eq, exAF_Aiso_hasSum,
    fun K x hK hx0 hx1 ↦ exAF_Aiso_hasSum_phys K hK x hx0 hx1⟩

/-- **J53 (h): Theorem field:global, (field:height)** (tex 728-731). "Both polynomial families
satisfy the strict coefficient bounds `|[y^k] B_n(y)| < 2^{8n-1}`, `|[y^k] A_n(y)| < 2^{8n-1}`",
for every `n ≥ 1` and every `k`. -/
theorem exAF_main_J53 (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(exAE_B n).coeff k| < 2 ^ (8 * n - 1) ∧ |(exAE_A n).coeff k| < 2 ^ (8 * n - 1) :=
  exAF_field_height n hn k

/-- **J101** (tex 3918-3922, (ons:zero-free-field)). On a finite simple graph `(V, E)` of maximum
degree six, with vertex activities `a_v` (the paper's `a_v = y³ t_v`) and interaction factor
`y⁻¹` for every occupied adjacent pair, `|y| = 1`: if `|a_v| ≤ 1/34` for all `v`, then the
polynomial `Q^mag` is nonzero, `(1/34)(13/11)^6 < 1/12`, and for every vertex `v` the polynomial
is the deletion polynomial plus the occupied contribution, the deletion polynomial is nonzero
and the ratio `R_v` obeys `|R_v| ≤ (1/34)(13/11)^6`. Taking all `t_v = t`:
`Q(y, t) = Σ_S t^{|S|} y^{3|S| - e(S)}` has no zeros in `|t| ≤ 1/34` for `|y| = 1`. Finally
`|q_m(y)| ≤ 34^m` for `|y| = 1` and every `m`. -/
theorem exAF_main_J101 :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)),
      (∀ e ∈ E, ¬ e.IsDiag) → (∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ 6) →
      ∀ y : ℂ, ‖y‖ = 1 →
        (∀ a : V → ℂ, (∀ v, ‖a v‖ ≤ 1 / 34) →
          exAF_gas E y a ≠ 0 ∧ (1 / 34 * (13 / 11) ^ 6 : ℝ) < 1 / 12 ∧
          ∀ v : V, exAF_gas E y a = exAF_gasFree E y a v + exAF_gasOcc E y a v ∧
            exAF_gasFree E y a v ≠ 0 ∧
            ‖exAF_gasOcc E y a v / exAF_gasFree E y a v‖ ≤ 1 / 34 * (13 / 11) ^ 6) ∧
        ∀ t : ℂ, ‖t‖ ≤ 1 / 34 →
          ∑ S : Finset V, t ^ S.card * y ^ (3 * S.card - exAF_edgesIn E S) ≠ 0) ∧
    ∀ (m : ℕ) (y : ℂ), ‖y‖ = 1 → ‖aeval y (exAE_q m)‖ ≤ 34 ^ m := by
  refine ⟨fun V _ _ E hE hdeg y hy ↦ ⟨fun a ha ↦ ?_, fun t ht ↦ ?_⟩,
    fun m y hy ↦ exAF_q_bound m y hy⟩
  · obtain ⟨h1, h2, h3⟩ := exAF_zero_free E hE hdeg y hy a ha
    exact ⟨h1, h2, fun v ↦ ⟨(h3 v).1, (h3 v).2.1, (h3 v).2.2.1⟩⟩
  · have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
    rw [← exAF_gas_uniform E hE hdeg y hy0 t]
    exact (exAF_zero_free E hE hdeg y hy _ fun _ ↦ by
      rwa [norm_mul, norm_pow, hy, one_pow, one_mul]).1

/-- **J102** (tex 3923-3926, (ons:C-bound)). For `n ≥ 1`:
`max_{|y|=1} |C_n(y)| ≤ (2 + 34 + 34⁻¹)^n < 37^n`, and Cauchy's estimate bounds each coefficient
of `C_n` by `37^n`. -/
theorem exAF_main_J102 (n : ℕ) (hn : 1 ≤ n) :
    (∀ y : ℂ, ‖y‖ = 1 → ‖aeval y (exAE_C n)‖ ≤ (2 + 34 + 1 / 34) ^ n) ∧
    (2 + 34 + 1 / 34 : ℝ) ^ n < 37 ^ n ∧
    ∀ k : ℕ, |(((exAE_C n).coeff k : ℤ) : ℝ)| < 37 ^ n :=
  exAF_C_bound n hn

/-- **J103** (tex 3926-3933). For `n ≥ 1` and `0 ≤ k ≤ 2n`:
`|[y^k] B_n| < 37^n Σ_{j=0}^{k} binom(n+j-1, j) = 37^n binom(n+k, k) ≤ 37^n binom(3n, n)
≤ (37 · 27/4)^n = (999/4)^n < 2^{8n}`. -/
theorem exAF_main_J103 (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n) :
    |(((exAE_B n).coeff k : ℤ) : ℝ)| <
      37 ^ n * ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℝ) ∧
    (37 : ℝ) ^ n * ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℝ) =
      37 ^ n * (Nat.choose (n + k) k : ℝ) ∧
    (37 : ℝ) ^ n * (Nat.choose (n + k) k : ℝ) ≤ 37 ^ n * (Nat.choose (3 * n) n : ℝ) ∧
    (37 : ℝ) ^ n * (Nat.choose (3 * n) n : ℝ) ≤ (37 * (27 / 4)) ^ n ∧
    ((37 : ℝ) * (27 / 4)) ^ n = (999 / 4) ^ n ∧ ((999 : ℝ) / 4) ^ n < 2 ^ (8 * n) :=
  exAF_B_coeff_chain n hn k hk

/-- **J104** (tex 3934). "To construct the residues without prior knowledge of the integer
polynomial, compute (ons:local-moment) and (ons:moment-poly) in `(ℤ/2^{9n})[y]/(y^{2n+1})`,
truncating the `t` series at degree `n` in the former. The half central binomial coefficient is
formed as an integer before reduction. Multiply by the truncated `(1-y)^{-n}` […]. This gives
every `b_{n,k}` directly; (ons:height-bound) establishes exact recovery by the balanced
operation." For `n ≥ 1` and every finite `V` containing the lattice ball of radius `n - 1` about
the origin: the full statement `exAF_residue_scheme`, together with the two truncation facts
(only `t^0, …, t^n` enter `[t^m]` of the rooted quotient for `m ≤ n`; `exAF_invTrunc n` inverts
`(1-y)^n` modulo `y^{2n+1}`). -/
theorem exAF_main_J104 (n : ℕ) (hn : 1 ≤ n) (V : Finset Site) (hV : exAH_ball 0 (n - 1) ⊆ V) :
    ((∀ m : ℕ, exAF_schemeQ n V m = -PowerSeries.coeff m
        ((((exAH_QVo V 0).map (Polynomial.mapRingHom (Int.castRingHom (ZMod (2 ^ (9 * n))))) :
            Polynomial (Polynomial (ZMod (2 ^ (9 * n))))) :
            PowerSeries (Polynomial (ZMod (2 ^ (9 * n))))) *
          PowerSeries.invOfUnit
            (((exAH_QV V).map (Polynomial.mapRingHom (Int.castRingHom (ZMod (2 ^ (9 * n))))) :
              Polynomial (Polynomial (ZMod (2 ^ (9 * n))))) :
              PowerSeries (Polynomial (ZMod (2 ^ (9 * n))))) 1)) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ n →
        exAF_schemeQ n V m = (exAE_q m).map (Int.castRingHom (ZMod (2 ^ (9 * n))))) ∧
      exAF_schemeC n V = (exAE_C n).map (Int.castRingHom (ZMod (2 ^ (9 * n)))) ∧
      (∀ k : ℕ, k ≤ 2 * n → exAF_schemeB n V k = exAF_b n k) ∧
      ∀ k : ℕ, k ≤ 2 * n →
        exAA_bal (2 ^ (9 * n)) ((exAF_schemeB n V k).val : ℤ) = (exAE_B n).coeff k) ∧
    (∀ m : ℕ, m ≤ n → PowerSeries.coeff m (exAF_rootRatio (ZMod (2 ^ (9 * n))) V 0) =
      PowerSeries.coeff m
        (((PowerSeries.trunc (n + 1) (exAF_rootQo (ZMod (2 ^ (9 * n))) V 0) :
            Polynomial (Polynomial (ZMod (2 ^ (9 * n))))) :
            PowerSeries (Polynomial (ZMod (2 ^ (9 * n))))) *
          PowerSeries.invOfUnit
            ((PowerSeries.trunc (n + 1) (exAF_rootQ (ZMod (2 ^ (9 * n))) V) :
              Polynomial (Polynomial (ZMod (2 ^ (9 * n))))) :
              PowerSeries (Polynomial (ZMod (2 ^ (9 * n))))) 1)) ∧
    ∀ k : ℕ, k ≤ 2 * n →
      ((1 - X) ^ n * exAF_invTrunc n).coeff k = if k = 0 then 1 else 0 :=
  ⟨exAF_residue_scheme n hn V hV, fun m hm ↦ exAF_rootRatio_coeff_trunc _ V 0 n m hm,
    fun k hk ↦ exAF_invTrunc_spec n k hk⟩

/-- **J105** (tex 3939). (i) On every finite simple graph of maximum degree six (the tori of the
paper are such graphs) the density `ρ = (ζ/N) ∂_ζ log Q^mag` satisfies `|ρ(y, ζ)| ≤ 1/11` for
`|y| = 1`, `|ζ| ≤ 1/34`; (ii) `|ξ| ≤ 1/37` implies `|ζ(ξ)| ≤ 1/34` for the Catalan inverse
`ζ(ξ)`, with `1/37 < 34/1225 = ξ(1/34)`; (iii) hence the transform
`D = ζ/(1-ζ) - (1+ζ)/(1-ζ) ρ` of (field:D-transform) satisfies
`|D(y, ξ)| ≤ 1/33 + 35/(33·11) < 2/11` for `|y| = 1`, `|ξ| ≤ 1/37`; (iv) for `n ≥ 1` the stable
coefficient `D_n = C_n` satisfies `|C_n(y)| ≤ (2/11) 37^n` on `|y| = 1` and, by the maximum
modulus principle, on `|y| ≤ 1`; (v) `|B_n(y)| ≤ (2/11) 111^n` on `|y| = 2/3`. -/
theorem exAF_main_J105 :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)),
      (∀ e ∈ E, ¬ e.IsDiag) → (∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ 6) →
      ∀ y : ℂ, ‖y‖ = 1 →
        (∀ ζ : ℂ, ‖ζ‖ ≤ 1 / 34 → ‖exAF_gasRho E y ζ‖ ≤ 1 / 11) ∧
        ∀ ξ : ℂ, ‖ξ‖ ≤ 1 / 37 → ‖exAF_gasD E y ξ‖ ≤ 1 / 33 + 35 / (33 * 11)) ∧
    (∀ ξ : ℂ, ‖ξ‖ ≤ 1 / 37 →
      ‖exAF_zeta ξ‖ ≤ 1 / 34 ∧ exAF_zeta ξ = ξ * (1 + exAF_zeta ξ) ^ 2) ∧
    ((1 / 37 : ℝ) < 34 / 1225 ∧ (34 / 1225 : ℝ) = (1 / 34) / (1 + 1 / 34) ^ 2) ∧
    (1 / 33 + 35 / (33 * 11) : ℝ) < 2 / 11 ∧
    ∀ n : ℕ, 1 ≤ n →
      (∀ y : ℂ, ‖y‖ ≤ 1 → ‖aeval y (exAE_C n)‖ ≤ 2 / 11 * 37 ^ n) ∧
      ∀ y : ℂ, ‖y‖ = 2 / 3 → ‖aeval y (exAE_B n)‖ ≤ 2 / 11 * 111 ^ n :=
  ⟨fun V _ _ E hE hdeg y hy ↦ ⟨fun ζ hζ ↦ exAF_gasRho_norm_le E hE hdeg y ζ hy hζ,
      fun ξ hξ ↦ (exAF_gasD_norm_le E hE hdeg y ξ hy hξ).1⟩,
    exAF_zeta_spec, exAF_cb_const, by norm_num, exAF_D_bound⟩

/-- **J106** (tex 3940-3942, (field:B-height-proof)). For `n ≥ 1` and every `k`:
`|[y^k] B_n| ≤ (2/11) (999/4)^n < 2^{8n-1}`. -/
theorem exAF_main_J106 (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(((exAE_B n).coeff k : ℤ) : ℝ)| ≤ 2 / 11 * (999 / 4) ^ n ∧
    (2 / 11 * (999 / 4) ^ n : ℝ) < 2 ^ (8 * n - 1) ∧
    |(exAE_B n).coeff k| < 2 ^ (8 * n - 1) :=
  ⟨exAF_B_coeff_le n hn k, exAF_ht_const n hn (2 / 11) (by norm_num), (exAF_height n hn k).2.2⟩

/-- **J109** (tex 3955). For `n ≥ 1`: `|A_n(y)| ≤ 111^n/(3n)` on the circle `|y| = 2/3`, and
for every `k`, `|[y^k] A_n| ≤ (999/4)^n/(3n) < 2^{8n-1}`. The constants of the induction:
`m (3m)^{-r} ≤ 3^{-r} 2^{1-r}` for `m, r ≥ 2`, and
`2/11 + Σ_{m ∣ n, m < n} m (3m)^{-n/m} ≤ 1/3` (the paper's `2/11 + 1/27 + 1/15 < 1/3` for
`n ≥ 3` and `2/11 + 1/9 < 1/3` for `n = 2`). -/
theorem exAF_main_J109 (n : ℕ) (hn : 1 ≤ n) :
    (∀ y : ℂ, ‖y‖ = 2 / 3 → ‖aeval y (exAE_A n)‖ ≤ 111 ^ n / (3 * n)) ∧
    (∀ k : ℕ, |(((exAE_A n).coeff k : ℤ) : ℝ)| ≤ (999 / 4) ^ n / (3 * n)) ∧
    ((999 : ℝ) / 4) ^ n / (3 * n) < 2 ^ (8 * n - 1) ∧
    (∀ k : ℕ, |(exAE_A n).coeff k| < 2 ^ (8 * n - 1)) ∧
    (∀ m r : ℕ, 2 ≤ m → 2 ≤ r →
      (m : ℝ) * (1 / (3 * (m : ℝ))) ^ r ≤ (1 / 3) ^ r * (1 / 2) ^ (r - 1)) ∧
    2 / 11 + ∑ m ∈ n.properDivisors, (m : ℝ) * (1 / (3 * (m : ℝ))) ^ (n / m) ≤ 1 / 3 ∧
    ((2 : ℝ) / 11 + 1 / 27 + 1 / 15 < 1 / 3 ∧ (2 : ℝ) / 11 + 1 / 9 < 1 / 3) :=
  ⟨(exAF_A_height n hn).1, (exAF_A_height n hn).2.1, (exAF_A_height n hn).2.2.1,
    (exAF_A_height n hn).2.2.2, exAF_pb_term_le, exAF_pb_divisor_sum n hn, by norm_num⟩

end Ising3D
