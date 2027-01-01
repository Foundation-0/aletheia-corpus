import Ising.PaperII.Automata.TransitionSystems.Cartier
import Ising.PaperII.Automata.TransitionSystems.SysOps

/-!
# Stage AL: binary kernels and rational coefficient arrays modulo `2^p`

Entry points for `manuscript/cubic_ising_ams.tex`, Section `mod:sec-cartier` (tex 2424-2586),
one per inventory entry:

* `cubAL_main_I65`: Definition `mod:def-kernel` (binary sections, binary kernel, `2`-automatic,
  coefficient sections of series), tex 2427-2446;
* `cubAL_main_I66`: finite kernel if and only if finite LSD-first transition system with output,
  with zero-digit padding invariance, tex 2448-2457;
* `cubAL_main_I67`: Lemma `mod:lem-kernel-operations`, tex 2459-2475;
* `cubAL_main_I68`: Lemma `mod:lem-denominator`, tex 2480-2507;
* `cubAL_main_I69`: Theorem `mod:thm-rational`, tex 2513-2575;
* `cubAL_main_I70`: the uniform bounds `D_z = 18μ_p`, `D_{X_i} = 36μ_p` for a common
  denominator, tex 2577-2586 (generic form; the Green-matrix instance needs stage AK).

All statements are generic (no Ising content) and fully proved.
-/

set_option autoImplicit false

namespace Ising3D

open MvPolynomial

universe u v

/-- Inventory I65, Definition `mod:def-kernel` (tex 2427-2446). For an array `f : ℕ^d → R` and a
digit vector `ε ∈ {0,1}^d`, the binary section is `(Λ_ε f)(n) = f(2n + ε)`; the binary kernel is
`K₂(f) = {n ↦ f(2^e n + r) : e ∈ ℕ, r ∈ {0, …, 2^e - 1}^d}`; `f` is `2`-automatic when `K₂(f)` is
finite; for a series `F = ∑ f(n) X^n` the coefficient section is
`Λ_ε F(X) = ∑ f(2n + ε) X^n`, whose coefficient array is `Λ_ε` of that of `F`. (The paper takes
`R` a finite ring; the definitions need no hypothesis on `R`.) -/
theorem cubAL_main_I65 {d : ℕ} {R S : Type*} [Semiring S] :
    (∀ (ε : Fin d → Fin 2) (f : (Fin d → ℕ) → R) (n : Fin d → ℕ),
        cubAL_section ε f n = f (fun i ↦ 2 * n i + (ε i : ℕ))) ∧
    (∀ f g : (Fin d → ℕ) → R, g ∈ cubAL_kernel f ↔
        ∃ e : ℕ, ∃ r : Fin d → ℕ, (∀ i, r i < 2 ^ e) ∧
          g = fun n ↦ f (fun i ↦ 2 ^ e * n i + r i)) ∧
    (∀ f : (Fin d → ℕ) → R, cubAL_IsAuto f ↔ (cubAL_kernel f).Finite) ∧
    (∀ (ε : Fin d → Fin 2) (F : MvPowerSeries (Fin d) S) (m : Fin d →₀ ℕ),
        MvPowerSeries.coeff m (cubAL_seriesSection ε F) =
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ 2 * m i + (ε i : ℕ)) F) ∧
    (∀ (ε : Fin d → Fin 2) (F : MvPowerSeries (Fin d) S),
        cubAL_coeffArray (cubAL_seriesSection ε F) = cubAL_section ε (cubAL_coeffArray F)) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun ε F m ↦ cubAL_coeff_seriesSection ε F m,
    cubAL_coeffArray_seriesSection⟩

/-- Inventory I66, the paragraph after Definition `mod:def-kernel` (tex 2448-2457).
(1) `f` has a finite binary kernel if and only if a finite transition system with output, reading
the simultaneous binary digits of the indices from least to most significant, zero-digit padding
invariant (`out (trans 0 s) = out s`), produces `f` for every common word length containing the
binary expansions of the indices. (2) Explicitly: the kernel elements as states, `Λ_ε` as the
transition labelled `ε`, and `g ↦ g(0)` as output give such a system, padding-invariant because
`(Λ_0 g)(0) = g(0)`. (3) Conversely every finite system producing `f` (padding invariance is not
needed) gives a finite binary kernel, with at most as many elements as states. -/
theorem cubAL_main_I66 {d : ℕ} {R : Type v} (f : (Fin d → ℕ) → R) :
    (cubAL_IsAuto f ↔ ∃ (S : Type v) (_ : Finite S) (sys : cubAL_StateSys d S R) (s₀ : S),
        cubAL_PadInv sys ∧ cubAL_Gen sys s₀ f) ∧
    (cubAL_PadInv (cubAL_kernelSys f) ∧
        cubAL_Gen (cubAL_kernelSys f) ⟨f, cubAL_self_mem_kernel f⟩ f) ∧
    (∀ (S : Type u) [Finite S] (sys : cubAL_StateSys d S R) (s₀ : S), cubAL_Gen sys s₀ f →
        cubAL_IsAuto f ∧ (cubAL_kernel f).ncard ≤ Nat.card S) :=
  ⟨cubAL_isAuto_iff_sys f, ⟨cubAL_kernelSys_padInv f, cubAL_kernelSys_gen f _⟩,
    fun _ _ sys s₀ h ↦ ⟨cubAL_isAuto_of_gen sys s₀ h, cubAL_kernel_ncard_le sys s₀ h⟩⟩

/-- Inventory I67, Lemma `mod:lem-kernel-operations` (tex 2459-2475). Finite binary kernels are
preserved by finite sums, finite products, coordinate projections and maps of the output set
(more generally by every map `Φ` of finitely many arrays); a function depending only on the
residues of its indices modulo `2^a` has a finite binary kernel. (The paper takes the output
ring finite; this is not needed.) -/
theorem cubAL_main_I67 {d : ℕ} :
    (∀ {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (f : ι → (Fin d → ℕ) → R),
        (∀ j ∈ s, cubAL_IsAuto (f j)) → cubAL_IsAuto (∑ j ∈ s, f j)) ∧
    (∀ {ι R : Type*} [CommMonoid R] (s : Finset ι) (f : ι → (Fin d → ℕ) → R),
        (∀ j ∈ s, cubAL_IsAuto (f j)) → cubAL_IsAuto (∏ j ∈ s, f j)) ∧
    (∀ {d' : ℕ} {R : Type*} (π : Fin d' → Fin d) (g : (Fin d' → ℕ) → R),
        cubAL_IsAuto g → cubAL_IsAuto (fun n : Fin d → ℕ ↦ g (fun j ↦ n (π j)))) ∧
    (∀ {R R' : Type*} (φ : R → R') (f : (Fin d → ℕ) → R),
        cubAL_IsAuto f → cubAL_IsAuto (fun n ↦ φ (f n))) ∧
    (∀ {ι R R' : Type*} [Finite ι] (f : ι → (Fin d → ℕ) → R) (Φ : (ι → R) → R'),
        (∀ j, cubAL_IsAuto (f j)) → cubAL_IsAuto (fun n ↦ Φ (fun j ↦ f j n))) ∧
    (∀ {R : Type*} (a : ℕ) (f : (Fin d → ℕ) → R),
        (∀ n m : Fin d → ℕ, (∀ i, n i % 2 ^ a = m i % 2 ^ a) → f n = f m) →
          cubAL_IsAuto f) :=
  ⟨fun s f h ↦ cubAL_isAuto_finset_sum s f h, fun s f h ↦ cubAL_isAuto_finset_prod s f h,
    fun π _ h ↦ cubAL_isAuto_proj π h, fun φ _ h ↦ cubAL_isAuto_comp φ h,
    fun f Φ h ↦ cubAL_isAuto_comb f Φ h, fun a f h ↦ cubAL_isAuto_of_residue a f h⟩

/-- Inventory I68, Lemma `mod:lem-denominator` (tex 2480-2507). For `Q ∈ ℤ[X_1, …, X_d]` and
`μ_p = 2^{p-1}`: `Q(X)^{2μ_p} ≡ Q(X_1², …, X_d²)^{μ_p} (mod 2^p)`, both as divisibility by `2^p`
in `ℤ[X]` and as an equality in `ZMod (2^p)[X]`. The paper assumes `Q(0) = 1`; the congruence
holds for every `Q` (and trivially for `p = 0`). -/
theorem cubAL_main_I68 {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (p : ℕ) :
    (2 : MvPolynomial (Fin d) ℤ) ^ p ∣ Q ^ (2 * cubAL_mu p) - (expand 2 Q) ^ cubAL_mu p ∧
    MvPolynomial.map (Int.castRingHom (ZMod (2 ^ p))) (Q ^ (2 * cubAL_mu p)) =
      MvPolynomial.map (Int.castRingHom (ZMod (2 ^ p))) ((expand 2 Q) ^ cubAL_mu p) :=
  ⟨cubAL_denominator_dvd Q p, cubAL_denominator_congr Q p⟩

/-- Inventory I69, Theorem `mod:thm-rational` (tex 2513-2575). Let `P, Q ∈ ℤ[X_1, …, X_d]` with
`Q(0) = 1`, `D = Q^{μ_p}`, `N_0 = P Q^{μ_p - 1}`, `D_i = max(deg_{X_i} N_0, μ_p deg_{X_i} Q)`
(`cubAL_D`). Then, over `ZMod (2^p)`:
(1) the numerator transition `N ↦ Λ_ε(N D) mod 2^p` (`cubAL_cartier`) represents `Λ_ε` on
`N/D`: if `F D = N` then `(Λ_ε F) D = Λ_ε(N D)`; and the initial state represents `P/Q`:
`(P/Q mod 2^p) · D = N_0 mod 2^p`;
(2) it preserves the degree bounds `deg_{X_i} N ≤ D_i`;
(3) there are at most `(2^p)^{∏_i (D_i + 1)}` numerator states;
(4) the explicit finite system `cubAL_ratSys P Q p` (numerator states, Cartier transitions,
output `N(0)`) is padding-invariant and produces the coefficient array of `P/Q` modulo `2^p`
from the initial state `N_0 mod 2^p`;
(5) hence that coefficient array has a finite binary kernel, with at most
`(2^p)^{∏_i (D_i + 1)}` elements. -/
theorem cubAL_main_I69 {d : ℕ} (P Q : MvPolynomial (Fin d) ℤ)
    (hQ : MvPolynomial.constantCoeff Q = 1) (p : ℕ) :
    ((∀ (ε : Fin d → Fin 2) (N : MvPolynomial (Fin d) (ZMod (2 ^ p)))
        (F : MvPowerSeries (Fin d) (ZMod (2 ^ p))),
        F * (cubAL_denP Q p : MvPowerSeries (Fin d) (ZMod (2 ^ p))) = N →
          cubAL_seriesSection ε F * (cubAL_denP Q p : MvPowerSeries (Fin d) (ZMod (2 ^ p))) =
            (cubAL_cartier Q p ε N : MvPowerSeries (Fin d) (ZMod (2 ^ p)))) ∧
      MvPowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) (cubAL_ratSeries P Q) *
          (cubAL_denP Q p : MvPowerSeries (Fin d) (ZMod (2 ^ p))) =
        (MvPolynomial.map (Int.castRingHom (ZMod (2 ^ p))) (P * Q ^ (cubAL_mu p - 1)) :
          MvPowerSeries (Fin d) (ZMod (2 ^ p)))) ∧
    (∀ (ε : Fin d → Fin 2) (N : MvPolynomial (Fin d) (ZMod (2 ^ p))),
        (∀ i, degreeOf i N ≤ cubAL_D P Q p i) →
          ∀ i, degreeOf i (cubAL_cartier Q p ε N) ≤ cubAL_D P Q p i) ∧
    Nat.card (cubAL_numState p (cubAL_D P Q p)) ≤ (2 ^ p) ^ ∏ i, (cubAL_D P Q p i + 1) ∧
    (cubAL_PadInv (cubAL_ratSys P Q p) ∧
      cubAL_Gen (cubAL_ratSys P Q p) (cubAL_initState P Q p) (cubAL_ratArray P Q p)) ∧
    (cubAL_IsAuto (cubAL_ratArray P Q p) ∧
      (cubAL_kernel (cubAL_ratArray P Q p)).ncard ≤ (2 ^ p) ^ ∏ i, (cubAL_D P Q p i + 1)) :=
  ⟨⟨fun ε N F hF ↦ cubAL_cartier_spec Q p ε N F hF,
      cubAL_map_mul_denP p (cubAL_mul_ratSeries P hQ)⟩,
    fun ε _ hN ↦ cubAL_degreeOf_cartier_le_bound Q p _ (cubAL_D_admissible P Q p) ε hN,
    cubAL_numState_card_le p _,
    ⟨cubAL_cartierSys_padInv hQ p _ _, cubAL_rational_gen P Q hQ p⟩,
    cubAL_rational_isAuto P Q hQ p⟩

/-- Inventory I70, the uniform bounds after Theorem `mod:thm-rational` (tex 2577-2586), in
generic form. For a common denominator `Q(z, X_1, X_2, X_3)` with `Q(0) = 1`, `deg_z Q ≤ 18`,
`deg_{X_i} Q ≤ 36`, and every numerator `P` with `deg_z P ≤ 17`, `deg_{X_i} P ≤ 34` (the degree
bounds of the determinant and the adjugate of the ordinary Green symbol, tex 2419-2422): the
bounds `D_i` of Theorem `mod:thm-rational` are at most `D_z = 18μ_p`, `D_{X_i} = 36μ_p`, and one
Cartier system with these uniform bounds (independent of `P` and of the requested indices)
produces the coefficient array of `P/Q` modulo `2^p`. The instance `Q = det Â(zX_1X_2X_3, X)`,
`P` = adjugate entries is left to stage AO, after stage AK proves those degree bounds. -/
theorem cubAL_main_I70 (Q : MvPolynomial (Fin 4) ℤ) (hQ : MvPolynomial.constantCoeff Q = 1)
    (hQz : degreeOf 0 Q ≤ 18) (hQX : ∀ i : Fin 4, i ≠ 0 → degreeOf i Q ≤ 36) (p : ℕ) :
    (cubAL_greenBound p 0 = 18 * cubAL_mu p ∧
      ∀ i : Fin 4, i ≠ 0 → cubAL_greenBound p i = 36 * cubAL_mu p) ∧
    ∀ (P : MvPolynomial (Fin 4) ℤ) (hPz : degreeOf 0 P ≤ 17)
      (hPX : ∀ i : Fin 4, i ≠ 0 → degreeOf i P ≤ 34),
      (∀ i, cubAL_D P Q p i ≤ cubAL_greenBound p i) ∧
        cubAL_Gen
          (cubAL_cartierSys Q p (cubAL_greenBound p)
            (cubAL_uniform_admissible p cubAL_greenDeg (cubAL_le_greenDeg hQz hQX)))
          (cubAL_uniformInit P Q p cubAL_greenDeg
            (cubAL_le_greenDeg (hPz.trans (by norm_num))
              fun i hi ↦ (hPX i hi).trans (by norm_num))
            (cubAL_le_greenDeg hQz hQX))
          (cubAL_ratArray P Q p) :=
  ⟨cubAL_greenBound_eq p, fun P hPz hPX ↦ cubAL_green_uniform Q hQ hQz hQX p P hPz hPX⟩

end Ising3D
