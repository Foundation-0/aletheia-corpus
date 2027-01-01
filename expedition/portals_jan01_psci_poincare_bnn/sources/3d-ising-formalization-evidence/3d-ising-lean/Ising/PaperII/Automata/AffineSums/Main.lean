import Ising.PaperII.Automata.AffineSums.Args
import Ising.PaperII.Automata.AffineSums.Fibre

/-!
# Stage ExAD: generic automata (several retained indices, affine substitutions, finite fibres)

Entry points for `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, the
generic parts of tex 4085 and tex 4128, one per inventory entry:

* `exAD_main_J125` (tex 4085): bounded affine summation with several retained indices
  `n = (n_1, …, n_b)`, fibre bound `C (1 + ∑_i n_i)` and padding `2^a > C (b + 1)`, and
  closure under bounded affine substitutions of the indices; the two halves in the form used
  by later stages (explicit padding-invariant system with a state bound) are
  `exAD_affSum_multi` and `exAD_affArgs_multi`;
* `exAD_main_J132` (tex 4128, generic lemma): a synchronized binary recognizable relation in
  two indices with finite fibres over the first index has a bound `n ≤ C (m + 1)`
  (`exAD_finite_fibre` in `ExADFibre.lean` is the support form).

All statements are generic (no Ising content) and fully proved. Arrays, kernels and systems are
those of the stages AL and AM of the cubic campaign (`cubAL_kernel`, `cubAL_IsAuto`,
`cubAL_StateSys`, `cubAL_Gen`, `cubAL_PadInv`, `cubAM_AffRel`, `cubAM_Holds`); index tuples of
`ℕ^{b+d}` are written `Fin.append n x`, with `n ∈ ℕ^b` retained and `x ∈ ℕ^d` summed.
"Effectively constructible finite joint binary kernel" is stated as an explicit finite system
(`def`) producing the array, zero-digit padding-invariant, with a proved bound on the number of
states; finiteness of the kernel is a corollary.
-/

set_option autoImplicit false

namespace Ising3D

open Matrix

universe u v

/-- Bounded affine summation with several retained indices, effective form (plan name
`exAD_affSum_multi`; paper, tex 4085; the version with `b` retained indices of the library
`cubAM_main_I73`). Let `R` be a finite commutative semiring, let the finite system `sysw`
produce the weight `w : ℕ^{b+d} → R`, let `S` be an affine relation on `ℕ^{b+d}` with
`(n, x) ∈ S ⇒ x_i ≤ C (1 + ∑_j n_j)`, and let `2^a > C (b + 1)`. Then the explicit system
`exAD_affSumReachSys sysw sw S a` (row vectors in the orbit of the initial one under the `2^b`
transfer matrices `T_ε`, output `u T_0^a v`) produces `n ↦ ∑_{x : (n, x) ∈ S} w(n, x)` on
`ℕ^b`, is zero-digit padding-invariant, and has at most `|R|^{|Sw| · cubAM_relCard S}` states;
the sum has a finite joint binary kernel with at most that many elements. -/
theorem exAD_affSum_multi {b d : ℕ} {R : Type v} [CommSemiring R] [Fintype R] {Sw : Type u}
    [Fintype Sw] [DecidableEq Sw] (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw)
    {w : (Fin (b + d) → ℕ) → R} (hw : cubAL_Gen sysw sw w) (S : cubAM_AffRel (b + d)) (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (a : ℕ) (ha : C * (b + 1) < 2 ^ a) :
    cubAL_Gen (exAD_affSumReachSys sysw sw S a) (exAD_affSumReachInit sysw sw S a)
        (exAD_affSum S w) ∧
      cubAL_PadInv (exAD_affSumReachSys sysw sw S a) ∧
      Nat.card (exAD_AffSumReach sysw sw S a) ≤
        Fintype.card R ^ (Fintype.card Sw * cubAM_relCard S) ∧
      cubAL_IsAuto (exAD_affSum S w) ∧
      (cubAL_kernel (exAD_affSum S w)).ncard ≤
        Fintype.card R ^ (Fintype.card Sw * cubAM_relCard S) := by
  obtain ⟨g1, g2, g3⟩ := exAD_affSumReachSys_spec sysw sw hw S C hC a ha
  obtain ⟨h1, h2⟩ := exAD_affSum_isAuto_of_gen sysw sw hw S C hC
  exact ⟨g1, g2, g3, h1, h2⟩

/-- Closure under bounded affine substitutions of the indices, effective form (plan name
`exAD_affArgs_multi`; paper, tex 4085, last sentence; the version with `b` retained indices of
the library `cubAM_main_I74`, in its corrected form). Let `R` be a finite commutative semiring,
let the finite systems `sys j` produce the restrictions to `ℕ^{k_j}` of `G_j : ℤ^{k_j} → R`,
let `A_{j,t}` be affine forms on `ℕ^{b+d}`, let `S` be an affine relation with
`(n, x) ∈ S ⇒ x_i ≤ C (1 + ∑_j n_j)`, let every term with `(n, x) ∈ S` and
`∏_j G_j(A_j(n, x)) ≠ 0` have `0 ≤ A_{j,t}(n, x) ≤ B (1 + ∑_j n_j)`, and let
`2^a > max(C, B) (b + 1)`. Then the subsystem of the reachable states of the explicit system
`exAD_prodArgSys` produces `n ↦ ∑_{x : (n, x) ∈ S} ∏_j G_j(A_j(n, x))` on `ℕ^b`, is zero-digit
padding-invariant, and has at most
`|R|^{(∏_j |S_j|) · cubAM_relCard (exAD_argRel S (exAD_prodForms A) B)}` states; the sum has a
finite joint binary kernel with at most that many elements. -/
theorem exAD_affArgs_multi {b d r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u}
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] {R : Type v} [CommSemiring R] [Fintype R]
    (sys : ∀ j, cubAL_StateSys (k j) (S j) R) (s : ∀ j, S j) (G : ∀ j, (Fin (k j) → ℤ) → R)
    (hG : ∀ j, cubAL_Gen (sys j) (s j) fun y ↦ G j fun t ↦ (y t : ℤ))
    (Srel : cubAM_AffRel (b + d)) (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds Srel (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (A : ∀ j, Fin (k j) → cubAM_AffForm (b + d)) (B : ℕ)
    (hprov : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds Srel (Fin.append n x) →
      ∏ j, G j (fun t ↦ cubAM_formEval (A j t) (Fin.append n x)) ≠ 0 →
        ∀ j t, 0 ≤ cubAM_formEval (A j t) (Fin.append n x) ∧
          cubAM_formEval (A j t) (Fin.append n x) ≤ B * (1 + ∑ i, (n i : ℤ)))
    (a : ℕ) (ha : max C B * (b + 1) < 2 ^ a) :
    cubAL_Gen
        (cubAO_reachSys (exAD_prodArgSys sys Srel A B a) (exAD_prodArgInit s Srel A B))
        (cubAO_reachInit (exAD_prodArgSys sys Srel A B a) (exAD_prodArgInit s Srel A B))
        (exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m) ∧
      cubAL_PadInv
        (cubAO_reachSys (exAD_prodArgSys sys Srel A B a) (exAD_prodArgInit s Srel A B)) ∧
      Nat.card (cubAO_Reach (exAD_prodArgSys sys Srel A B a) (exAD_prodArgInit s Srel A B)) ≤
        Fintype.card R ^ ((∏ j, Fintype.card (S j)) *
          cubAM_relCard (exAD_argRel Srel (exAD_prodForms A) B)) ∧
      cubAL_IsAuto (exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m) ∧
      (cubAL_kernel
          (exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m)).ncard ≤
        Fintype.card R ^ ((∏ j, Fintype.card (S j)) *
          cubAM_relCard (exAD_argRel Srel (exAD_prodForms A) B)) := by
  obtain ⟨g1, g2, g3⟩ := exAD_prodArgSys_reach sys s G hG Srel C hC A B hprov a ha
  obtain ⟨h1, h2⟩ := exAD_prodArgSys_isAuto sys s G hG Srel C hC A B hprov
  exact ⟨g1, g2, g3, h1, h2⟩

/-- Inventory J125 (tex 4085): "the bounded affine summation theorem `mod:thm-affine-sums` holds
also with several retained indices `n = (n_1, …, n_b)` and fiber bound `C (1 + ∑_i n_i)`. Use
their common binary length `ℓ` and choose a fixed extra padding `a` with `2^a > C (b + 1)`. The
matrix construction uses one matrix `T_ε` for each retained digit vector `ε ∈ {0,1}^b`. The
same uniqueness of padded encodings proves the weighted-word formula and its invariance under
extra zero padding. Initial row vectors range over a finite set, so their orbit under the `2^b`
matrices constructs the joint kernel. This also proves closure under bounded affine
substitutions of the indices as in corollary `mod:cor-affine-arguments`."

PART I (summation; the library `cubAM_main_I73` with `b` retained indices). Let `R` be a finite
commutative ring, `w : ℕ^{b+d} → R` and `S` an affine relation on `ℕ^{b+d}` with
`(n, x) ∈ S ⇒ x_i ≤ C (1 + ∑_j n_j)`, and `f(n) = ∑_{x : (n, x) ∈ S} w(n, x)` for `n ∈ ℕ^b`
(`exAD_affSum`).
(I.1) If a finite system `sysw` produces `w`, then for every `a` with `2^a > C (b + 1)`:
the common binary length `exAD_len n` is the least `ℓ` with all `n_j < 2^ℓ`; the weighted-word
formula `f(n) = u T_{ε_0} ⋯ T_{ε_{ℓ-1}} T_0^a v` holds at the common binary length and at every
larger `ℓ` (invariance under extra zero padding), with one transfer matrix `T_ε = exAD_affT` for
each retained digit vector `ε ∈ {0,1}^b`, `ε_i` the digit vectors of `n`, `u` the initial row
vector and `v = exAD_affV`; the explicit finite system `exAD_affSumSys` (row vectors,
`u ↦ u T_ε`, output `u T_0^a v`) produces `f` for every sufficient common word length; the
sections `n ↦ f(2^e n + r)` come from the row vectors `u T_{ρ_0} ⋯ T_{ρ_{e-1}}` in the orbit of
`u` under the `2^b` matrices; the system has `|R|^{|Sw| · cubAM_relCard S}` states; its
restriction `exAD_affSumReachSys` to the orbit of `u` produces `f`, is zero-digit
padding-invariant and has at most that many states; and `f` has a finite joint binary kernel
with at most that many elements.
(I.2) If `w` merely has a finite binary kernel, `f` has a finite joint binary kernel with at
most `|R|^{|K₂(w)| · cubAM_relCard S}` elements.

PART II (substitutions; the library `cubAM_main_I74` with `b` retained indices, in its corrected
form). Let `G_j : ℤ^{k_j} → R` (`j < r`) be arrays whose restrictions to `ℕ^{k_j}` are
automatic, `A_{j,t}` affine forms on `ℕ^{b+d}`, `S` as above, and assume that every term with
`(n, x) ∈ S` and `∏_j G_j(A_j(n, x)) ≠ 0` has `0 ≤ A_{j,t}(n, x) ≤ B (1 + ∑_j n_j)`. Then
`n ↦ ∑_{x : (n, x) ∈ S} ∏_j G_j(A_j(n, x))` on `ℕ^b`:
(II.1) for explicit finite systems producing the `G_j`, is produced by the explicit finite
system `exAD_prodArgSys` (for every `a` with `max(C, B) (b + 1) < 2^a`), whose subsystem of
reachable states also produces it, is zero-digit padding-invariant and has at most
`|R|^{(∏_j |S_j|) · cubAM_relCard (exAD_argRel S (exAD_prodForms A) B)}` states (the number of
states of `exAD_prodArgSys`); the sum has a finite joint binary kernel with at most that many
elements;
(II.2) has a finite joint binary kernel whenever the restrictions of the `G_j` have finite
binary kernels;
(II.3) with no summed index (`d = 0`): if every nonzero product `∏_j G_j(A_j(n))` has
`0 ≤ A_{j,t}(n) ≤ B (1 + ∑_i n_i)`, then `n ↦ ∏_j G_j(A_j(n))` is produced by the explicit
system for every `a` with `B (b + 1) < 2^a`, and it has a finite joint binary kernel whenever
the `G_j` have.
The values of `G_j` at negative arguments are arbitrary (they only occur in zero terms). -/
theorem exAD_main_J125 :
    ((∀ {b d : ℕ} {R : Type v} [CommRing R] [Fintype R] {Sw : Type u} [Fintype Sw]
        [DecidableEq Sw] (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw)
        (w : (Fin (b + d) → ℕ) → R), cubAL_Gen sysw sw w →
        ∀ (S : cubAM_AffRel (b + d)) (C : ℕ),
        (∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
          ∀ i, x i ≤ C * (1 + ∑ j, n j)) →
        ∀ a : ℕ, C * (b + 1) < 2 ^ a →
          (∀ n : Fin b → ℕ, exAD_affSum S w n =
            ∑ᶠ x ∈ {x : Fin d → ℕ | cubAM_Holds S (Fin.append n x)}, w (Fin.append n x)) ∧
          (∀ (n : Fin b → ℕ) (ℓ : ℕ), exAD_len n ≤ ℓ ↔ ∀ j, n j < 2 ^ ℓ) ∧
          (∀ (ℓ : ℕ) (n : Fin b → ℕ), exAD_len n ≤ ℓ →
            exAD_affSum S w n =
              exAD_affSumInit sw S ⬝ᵥ
                (((List.ofFn fun i : Fin ℓ ↦ exAD_affT sysw S (cubAM_word ℓ n i)).prod *
                  exAD_affT sysw S (0 : Fin b → Fin 2) ^ a) *ᵥ exAD_affV sysw S)) ∧
          cubAL_Gen (exAD_affSumSys sysw S a) (exAD_affSumInit sw S) (exAD_affSum S w) ∧
          (∀ (e : ℕ) (r : Fin b → ℕ), (∀ j, r j < 2 ^ e) → ∀ (ℓ : ℕ) (n : Fin b → ℕ),
            (∀ j, n j < 2 ^ ℓ) →
              exAD_affSum S w (fun j ↦ 2 ^ e * n j + r j) =
                (exAD_affSumSys sysw S a).out
                  (cubAL_run (exAD_affSumSys sysw S a).trans ℓ n
                    (exAD_affSumInit sw S ᵥ*
                      (List.ofFn fun i : Fin e ↦ exAD_affT sysw S (cubAM_word e r i)).prod))) ∧
          Fintype.card (Sw × cubAM_RelState S → R) =
            Fintype.card R ^ (Fintype.card Sw * cubAM_relCard S) ∧
          cubAL_Gen (exAD_affSumReachSys sysw sw S a) (exAD_affSumReachInit sysw sw S a)
            (exAD_affSum S w) ∧
          cubAL_PadInv (exAD_affSumReachSys sysw sw S a) ∧
          Nat.card (exAD_AffSumReach sysw sw S a) ≤
            Fintype.card R ^ (Fintype.card Sw * cubAM_relCard S) ∧
          cubAL_IsAuto (exAD_affSum S w) ∧
          (cubAL_kernel (exAD_affSum S w)).ncard ≤
            Fintype.card R ^ (Fintype.card Sw * cubAM_relCard S)) ∧
      (∀ {b d : ℕ} {R : Type v} [CommRing R] [Fintype R] (w : (Fin (b + d) → ℕ) → R),
        cubAL_IsAuto w → ∀ (S : cubAM_AffRel (b + d)) (C : ℕ),
        (∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
          ∀ i, x i ≤ C * (1 + ∑ j, n j)) →
          cubAL_IsAuto (exAD_affSum S w) ∧
          (cubAL_kernel (exAD_affSum S w)).ncard ≤
            Fintype.card R ^ ((cubAL_kernel w).ncard * cubAM_relCard S))) ∧
    ((∀ {b d r : ℕ} {k : Fin r → ℕ} {R : Type v} [CommRing R] [Fintype R] {S : Fin r → Type u}
        [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] (sys : ∀ j, cubAL_StateSys (k j) (S j) R)
        (s : ∀ j, S j) (G : ∀ j, (Fin (k j) → ℤ) → R),
        (∀ j, cubAL_Gen (sys j) (s j) fun y ↦ G j fun t ↦ (y t : ℤ)) →
        ∀ (Srel : cubAM_AffRel (b + d)) (C : ℕ),
        (∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds Srel (Fin.append n x) →
          ∀ i, x i ≤ C * (1 + ∑ j, n j)) →
        ∀ (A : ∀ j, Fin (k j) → cubAM_AffForm (b + d)) (B : ℕ),
        (∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds Srel (Fin.append n x) →
          ∏ j, G j (fun t ↦ cubAM_formEval (A j t) (Fin.append n x)) ≠ 0 →
            ∀ j t, 0 ≤ cubAM_formEval (A j t) (Fin.append n x) ∧
              cubAM_formEval (A j t) (Fin.append n x) ≤ B * (1 + ∑ i, (n i : ℤ))) →
          (∀ a : ℕ, max C B * (b + 1) < 2 ^ a →
            cubAL_Gen (exAD_prodArgSys sys Srel A B a) (exAD_prodArgInit s Srel A B)
              (exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m) ∧
            cubAL_Gen
              (cubAO_reachSys (exAD_prodArgSys sys Srel A B a) (exAD_prodArgInit s Srel A B))
              (cubAO_reachInit (exAD_prodArgSys sys Srel A B a) (exAD_prodArgInit s Srel A B))
              (exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m) ∧
            cubAL_PadInv
              (cubAO_reachSys (exAD_prodArgSys sys Srel A B a) (exAD_prodArgInit s Srel A B)) ∧
            Nat.card
                (cubAO_Reach (exAD_prodArgSys sys Srel A B a) (exAD_prodArgInit s Srel A B)) ≤
              Fintype.card R ^ ((∏ j, Fintype.card (S j)) *
                cubAM_relCard (exAD_argRel Srel (exAD_prodForms A) B))) ∧
          Fintype.card
              ((Unit × ∀ j, S j) × cubAM_RelState (exAD_argRel Srel (exAD_prodForms A) B) →
                R) =
            Fintype.card R ^ ((∏ j, Fintype.card (S j)) *
              cubAM_relCard (exAD_argRel Srel (exAD_prodForms A) B)) ∧
          cubAL_IsAuto
            (exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m) ∧
          (cubAL_kernel
              (exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m)).ncard ≤
            Fintype.card R ^ ((∏ j, Fintype.card (S j)) *
              cubAM_relCard (exAD_argRel Srel (exAD_prodForms A) B))) ∧
      (∀ {b d r : ℕ} {k : Fin r → ℕ} {R : Type v} [CommRing R] [Fintype R]
        (G : ∀ j, (Fin (k j) → ℤ) → R),
        (∀ j, cubAL_IsAuto fun y ↦ G j fun t ↦ (y t : ℤ)) →
        ∀ (Srel : cubAM_AffRel (b + d)) (C : ℕ),
        (∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds Srel (Fin.append n x) →
          ∀ i, x i ≤ C * (1 + ∑ j, n j)) →
        ∀ (A : ∀ j, Fin (k j) → cubAM_AffForm (b + d)) (B : ℕ),
        (∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds Srel (Fin.append n x) →
          ∏ j, G j (fun t ↦ cubAM_formEval (A j t) (Fin.append n x)) ≠ 0 →
            ∀ j t, 0 ≤ cubAM_formEval (A j t) (Fin.append n x) ∧
              cubAM_formEval (A j t) (Fin.append n x) ≤ B * (1 + ∑ i, (n i : ℤ))) →
          cubAL_IsAuto
            (exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m)) ∧
      (∀ {b r : ℕ} {k : Fin r → ℕ} {R : Type v} [CommRing R] [Fintype R]
        (G : ∀ j, (Fin (k j) → ℤ) → R) (A : ∀ j, Fin (k j) → cubAM_AffForm b) (B : ℕ),
        (∀ n : Fin b → ℕ, ∏ j, G j (fun t ↦ cubAM_formEval (A j t) n) ≠ 0 →
          ∀ j t, 0 ≤ cubAM_formEval (A j t) n ∧
            cubAM_formEval (A j t) n ≤ B * (1 + ∑ i, (n i : ℤ))) →
          (∀ {S : Fin r → Type u} [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
            (sys : ∀ j, cubAL_StateSys (k j) (S j) R) (s : ∀ j, S j),
            (∀ j, cubAL_Gen (sys j) (s j) fun y ↦ G j fun t ↦ (y t : ℤ)) →
            ∀ a : ℕ, B * (b + 1) < 2 ^ a →
              cubAL_Gen (exAD_prodArgSys (b := b) (d := 0) sys (cubAM_relTrue b) A B a)
                (exAD_prodArgInit (b := b) (d := 0) s (cubAM_relTrue b) A B)
                (fun n ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) n)) ∧
          ((∀ j, cubAL_IsAuto fun y ↦ G j fun t ↦ (y t : ℤ)) →
            cubAL_IsAuto (fun n : Fin b → ℕ ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) n)))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun sysw sw w hw S C hC a ha ↦ ?_, fun w hw S C hC ↦ exAD_affSum_isAuto hw S C hC⟩
    obtain ⟨h1, h2⟩ := exAD_affSum_isAuto_of_gen sysw sw hw S C hC
    obtain ⟨g1, g2, g3⟩ := exAD_affSumReachSys_spec sysw sw hw S C hC a ha
    exact ⟨exAD_affSum_def S w, exAD_len_le_iff,
      fun ℓ n hn ↦ exAD_affSum_eq_word sysw sw hw S C hC a ha ℓ n ((exAD_len_le_iff n ℓ).1 hn),
      exAD_affSum_gen sysw sw hw S C hC a ha,
      fun e r hr ℓ n hn ↦ exAD_affSum_section sysw sw hw S C hC a ha e r hr ℓ n hn,
      exAD_affSumSys_card S, g1, g2, g3, h1, h2⟩
  · refine ⟨fun sys s G hG Srel C hC A B hprov ↦ ?_,
      fun G hG Srel C hC A B hprov ↦ exAD_prodArg_isAuto G hG Srel C hC A B hprov,
      fun G A B hprov ↦ ⟨fun sys s hG a ha ↦ exAD_subst_gen sys s G hG A B hprov a ha,
        fun hG ↦ exAD_subst_isAuto G hG A B hprov⟩⟩
    obtain ⟨h1, h2⟩ := exAD_prodArgSys_isAuto sys s G hG Srel C hC A B hprov
    refine ⟨fun a ha ↦ ?_, exAD_prodArgSys_card Srel A B, h1, h2⟩
    obtain ⟨g1, g2, g3⟩ := exAD_prodArgSys_reach sys s G hG Srel C hC A B hprov a ha
    exact ⟨exAD_prodArgSys_gen sys s G hG Srel C hC A B hprov a ha, g1, g2, g3⟩

/-- Inventory J132, generic lemma (tex 4128): "a synchronized binary recognizable relation in
two nonnegative indices with finite fibers over the first index must have a bound
`n ≤ C (m + 1)`" (pumping). Index `0` is the first index `m`, index `1` the second index `n`;
a relation is `{z | f z ∈ A}` for an array `f : ℕ^2 → R` and a set `A` of accepted outputs.
(1) If `f` has a finite binary kernel with `N` elements and every fibre `{n : f(m, n) ∈ A}` is
finite, then `f(m, n) ∈ A` implies `n < 2^N (m + 1)`; in particular `n ≤ C (m + 1)` for some
`C`.
(2) Relations as sets: a set `T ⊆ ℕ^2` whose membership array has a finite binary kernel and
whose fibres over the first index are finite satisfies `n ≤ C (m + 1)` on `T`.
(3) Automata reading least significant digits first: with a finite system of `|S|` states
producing `f`, the bound is `n < 2^{|S|} (m + 1)`.
(4) Automata reading the padded binary words most significant digit first (the automaton of the
paper's proof): `f` has a finite binary kernel, and `n ≤ C (m + 1)` for some `C`.
(5) Support form and its contrapositive: if the support of `f` has finite fibres over the first
index, a finite kernel gives `n ≤ C (m + 1)` on the support; an unbounded ratio `n / (m + 1)`
on the support of `φ ∘ f`, for any map `φ` of the outputs with finite fibres of that support
(in particular `φ = id`, or a reduction of the outputs), excludes a finite binary kernel of
`f`. -/
theorem exAD_main_J132 :
    (∀ {R : Type v} (f : (Fin 2 → ℕ) → R), cubAL_IsAuto f → ∀ A : Set R,
      (∀ m : ℕ, {n : ℕ | f ![m, n] ∈ A}.Finite) →
        (∀ m n : ℕ, f ![m, n] ∈ A → n < 2 ^ (cubAL_kernel f).ncard * (m + 1)) ∧
        ∃ C : ℕ, ∀ m n : ℕ, f ![m, n] ∈ A → n ≤ C * (m + 1)) ∧
    (∀ T : Set (Fin 2 → ℕ), cubAL_IsAuto (fun z ↦ z ∈ T) →
      (∀ m : ℕ, {n : ℕ | ![m, n] ∈ T}.Finite) →
        ∃ C : ℕ, ∀ m n : ℕ, ![m, n] ∈ T → n ≤ C * (m + 1)) ∧
    (∀ {R : Type v} {S : Type u} [Finite S] (sys : cubAL_StateSys 2 S R) (s₀ : S)
      (f : (Fin 2 → ℕ) → R), cubAL_Gen sys s₀ f → ∀ A : Set R,
      (∀ m : ℕ, {n : ℕ | f ![m, n] ∈ A}.Finite) →
        ∀ m n : ℕ, f ![m, n] ∈ A → n < 2 ^ Nat.card S * (m + 1)) ∧
    (∀ {R : Type v} {S : Type u} [Finite S] (sys : cubAL_StateSys 2 S R) (s₀ : S)
      (f : (Fin 2 → ℕ) → R), exAD_GenMsd sys s₀ f →
        cubAL_IsAuto f ∧
        ∀ A : Set R, (∀ m : ℕ, {n : ℕ | f ![m, n] ∈ A}.Finite) →
          ∃ C : ℕ, ∀ m n : ℕ, f ![m, n] ∈ A → n ≤ C * (m + 1)) ∧
    (∀ {R : Type v} {T : Type u} [Zero R] [Zero T] (f : (Fin 2 → ℕ) → R),
      ((∀ m : ℕ, {n : ℕ | f ![m, n] ≠ 0}.Finite) → cubAL_IsAuto f →
        ∃ C : ℕ, ∀ m n : ℕ, f ![m, n] ≠ 0 → n ≤ C * (m + 1)) ∧
      (∀ φ : R → T, (∀ m : ℕ, {n : ℕ | φ (f ![m, n]) ≠ 0}.Finite) →
        (∀ C : ℕ, ∃ m n : ℕ, φ (f ![m, n]) ≠ 0 ∧ C * (m + 1) < n) → ¬ cubAL_IsAuto f)) := by
  have key : ∀ {R : Type v} (f : (Fin 2 → ℕ) → R), cubAL_IsAuto f → ∀ A : Set R,
      (∀ m : ℕ, {n : ℕ | f ![m, n] ∈ A}.Finite) →
        ∀ m n : ℕ, f ![m, n] ∈ A → n < 2 ^ (cubAL_kernel f).ncard * (m + 1) :=
    fun f hf A hfib m n h ↦ exAD_fibre_lt f hf A hfib ![m, n] h
  refine ⟨fun f hf A hfib ↦ ⟨key f hf A hfib, _, fun m n h ↦ (key f hf A hfib m n h).le⟩,
    fun T hT hfib ↦ ⟨_, fun m n h ↦ (exAD_fibre_lt _ hT {p | p} hfib ![m, n] h).le⟩,
    fun sys s₀ f hgen A hfib m n h ↦ exAD_fibre_sys_lt sys s₀ hgen A hfib ![m, n] h,
    fun sys s₀ f hgen ↦ ⟨exAD_isAuto_of_genMsd sys s₀ hgen, fun A hfib ↦ ?_⟩,
    fun f ↦ ⟨fun hfib hf ↦ ?_, fun φ hfib hunb ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := exAD_fibre_msd sys s₀ hgen A hfib
    exact ⟨C, fun m n h ↦ hC ![m, n] h⟩
  · obtain ⟨C, hC⟩ := exAD_finite_fibre f hf hfib
    exact ⟨C, fun m n h ↦ hC ![m, n] h⟩
  · refine exAD_not_isAuto_of_map φ f hfib fun C ↦ ?_
    obtain ⟨m, n, h1, h2⟩ := hunb C
    exact ⟨![m, n], h1, h2⟩

end Ising3D
