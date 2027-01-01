import Ising.PaperII.Automata.Carries.Args

/-!
# Stage AM: affine relations, finite carry recognition and bounded affine summation

Entry points for `manuscript/cubic_ising_ams.tex`, Section `mod:sec-affine` (tex 2588-2772),
one per inventory entry:

* `cubAM_main_I71`: Definition `mod:def-affine-relation` (affine integer forms, affine
  relations as finite Boolean combinations of `= 0`, `≥ 0`, `≡ 0 (mod m)`), tex 2591-2603;
* `cubAM_main_I72`: Lemma `mod:lem-affine-automata` (finite carry recognition), tex 2605-2674;
* `cubAM_main_I73`: Theorem `mod:thm-affine-sums` (bounded affine summation, matrix-word
  formula), tex 2676-2754;
* `cubAM_main_I74`: Corollary `mod:cor-affine-arguments` (products of automatic arrays at affine
  arguments), tex 2756-2772.

All statements are generic (no Ising content) and fully proved. Arrays and kernels are those of
stage AL (`cubAL_kernel`, `cubAL_IsAuto`, `cubAL_StateSys`, `cubAL_Gen`, `cubAL_PadInv`,
`cubAL_ofSeq`); index tuples of `ℕ^{1+d}` are written `Fin.cons n x`.
-/

set_option autoImplicit false

namespace Ising3D

open Matrix

universe u v

/-- Inventory I71, Definition `mod:def-affine-relation` (tex 2591-2603). An affine integer form in
`x ∈ ℕ^d` is `c + ∑_i a_i x_i` with fixed integer coefficients (`cubAM_AffForm`,
`cubAM_formEval`); an affine relation (`cubAM_AffRel`) is a finite Boolean combination of the
conditions `c + ∑ a_i x_i = 0`, `c + ∑ a_i x_i ≥ 0` and `c + ∑ a_i x_i ≡ 0 (mod m)` with a fixed
positive integer `m`, and complements, intersections and unions are the Boolean operations on
truth values (`cubAM_Holds`, decidable by the instance `cubAM_decHolds`). -/
theorem cubAM_main_I71 {d : ℕ} :
    (∀ (L : cubAM_AffForm d) (x : Fin d → ℕ),
        cubAM_formEval L x = L.const + ∑ i, L.coef i * (x i : ℤ)) ∧
    (∀ (L : cubAM_AffForm d) (x : Fin d → ℕ),
        cubAM_Holds (.eqZero L) x ↔ cubAM_formEval L x = 0) ∧
    (∀ (L : cubAM_AffForm d) (x : Fin d → ℕ),
        cubAM_Holds (.nonneg L) x ↔ 0 ≤ cubAM_formEval L x) ∧
    (∀ (L : cubAM_AffForm d) (m : ℕ) (hm : 0 < m) (x : Fin d → ℕ),
        cubAM_Holds (.modZero L m hm) x ↔ (m : ℤ) ∣ cubAM_formEval L x) ∧
    (∀ (φ : cubAM_AffRel d) (x : Fin d → ℕ), cubAM_Holds (.compl φ) x ↔ ¬ cubAM_Holds φ x) ∧
    (∀ (φ ψ : cubAM_AffRel d) (x : Fin d → ℕ),
        cubAM_Holds (.inter φ ψ) x ↔ cubAM_Holds φ x ∧ cubAM_Holds ψ x) ∧
    (∀ (φ ψ : cubAM_AffRel d) (x : Fin d → ℕ),
        cubAM_Holds (.union φ ψ) x ↔ cubAM_Holds φ x ∨ cubAM_Holds ψ x) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ Iff.rfl,
    fun _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl⟩

/-- Inventory I72, Lemma `mod:lem-affine-automata` (finite carry recognition, tex 2605-2674).
(1) Every affine relation `φ` on `ℕ^d` has a deterministic finite-state recognition rule on
simultaneous binary digits read from least to most significant: the system `cubAM_relSys φ`
(a transition function on the state set `cubAM_RelState φ`, which has exactly
`cubAM_relCard φ` elements) started at `cubAM_relInit φ` outputs the truth value of `φ` at `x`
after reading the `ℓ` digit vectors of `x`, for EVERY word length `ℓ` with all `x_i < 2^ℓ`
(independence of the number of appended zero digits), and appending a zero digit vector never
changes an output. Each tuple is recognized once: at the word length `ℓ`, the tuples of
`{0, …, 2^ℓ - 1}^d` correspond bijectively to the words of `ℓ` digit vectors, and the state reached
is the run on that word.
(2) The atomic recognizers, with `S = ∑|a_i|`, `C = max(|c|, S + 1)` and carries in `[-C, C]`
(`2C + 1` values): along a nonrejecting path of the equality recognizer
`2^t q_t = q_0 + ∑ a_i (x_i mod 2^t)`, with rejection exactly when `2^t` does not divide the
right-hand side; the inequality recognizer has `q_t = ⌊(q_0 + ∑ a_i (x_i mod 2^t))/2^t⌋`; the
congruence recognizer has `(u_t, r_t) = (u_0 2^t, r_0 + u_0 ∑ a_i (x_i mod 2^t))` modulo `m`. -/
theorem cubAM_main_I72 {d : ℕ} :
    (∀ φ : cubAM_AffRel d,
      Fintype.card (cubAM_RelState φ) = cubAM_relCard φ ∧
      cubAL_Gen (cubAM_relSys φ) (cubAM_relInit φ) (fun x ↦ decide (cubAM_Holds φ x)) ∧
      cubAL_PadInv (cubAM_relSys φ) ∧
      (∀ ℓ : ℕ, Set.BijOn (cubAM_word (d := d) ℓ) {x | ∀ i, x i < 2 ^ ℓ} Set.univ) ∧
      (∀ (ℓ : ℕ) (x : Fin d → ℕ) (s : cubAM_RelState φ),
        cubAL_run (cubAM_relSys φ).trans ℓ x s =
          cubAM_runWord (cubAM_relSys φ).trans (cubAM_word ℓ x) s)) ∧
    (∀ L : cubAM_AffForm d,
      cubAM_carryBound L = max L.const.natAbs (∑ i, (L.coef i).natAbs + 1) ∧
      Fintype.card (cubAM_Carry (cubAM_carryBound L)) = 2 * cubAM_carryBound L + 1 ∧
      (∀ (t : ℕ) (x : Fin d → ℕ) (q : cubAM_Carry (cubAM_carryBound L)),
        (cubAL_run (cubAM_eqSys L).trans t x (some q)).map Subtype.val =
          if (2 : ℤ) ^ t ∣ q.1 + cubAM_partial L t x then
            some ((q.1 + cubAM_partial L t x) / 2 ^ t) else none) ∧
      (∀ (t : ℕ) (x : Fin d → ℕ) (q : cubAM_Carry (cubAM_carryBound L)),
        (cubAL_run (cubAM_geSys L).trans t x q).1 = (q.1 + cubAM_partial L t x) / 2 ^ t) ∧
      (∀ (m t : ℕ) (x : Fin d → ℕ) (s : ZMod m × ZMod m),
        cubAL_run (cubAM_modSys L m).trans t x s =
          (s.1 * 2 ^ t, s.2 + s.1 * (cubAM_partial L t x : ZMod m)))) :=
  ⟨fun φ ↦ ⟨cubAM_card_relState φ, cubAM_relSys_gen φ, cubAM_relSys_padInv φ,
      fun ℓ ↦ cubAM_word_bijOn ℓ, fun ℓ x s ↦ cubAM_run_eq_runWord _ ℓ x s⟩,
    fun L ↦ ⟨rfl, cubAM_card_carry _, cubAM_eqSys_run_some L, cubAM_geSys_run L,
      fun m ↦ cubAM_modSys_run L m⟩⟩

/-- Inventory I73, Theorem `mod:thm-affine-sums` (bounded affine summation, tex 2676-2754).
Let `R` be a finite commutative ring, `w : ℕ^{1+d} → R` and `S` an affine relation on `ℕ^{1+d}`
with `(n, x) ∈ S ⇒ x_i ≤ C (n + 1)`, and `f(n) = ∑_{x : (n, x) ∈ S} w(n, x)` (`cubAM_affSum`).
(1) If `w` has a constructible finite binary kernel, i.e. a finite system `sysw` produces `w`,
then for every `a` with `2^a > C`: the matrix-word formula
`f(n) = u T_{b_0} ⋯ T_{b_{ℓ(n)-1}} T_0^a v` holds (`ℓ(n)` the binary length, `ℓ(0) = 0`; `T_b`
the transfer matrices `cubAM_affT`, `u` the initial row vector, `v = cubAM_affV`); the explicit
finite system `cubAM_affSumSys` (row vectors, `u ↦ u T_b`, output `u T_0^a v`) produces `f` for
every word length containing the binary expansion of `n` (zero-extension invariance); the
sections `n ↦ f(2^e n + r)` come from the row vectors `u_r = u T_{r_0} ⋯ T_{r_{e-1}}`; the
system has `|R|^{|Sw| · cubAM_relCard S}` states; and `f` has a finite binary kernel with at most
that many elements.
(2) If `w` merely has a finite binary kernel, `f` has a finite binary kernel with at most
`|R|^{|K₂(w)| · cubAM_relCard S}` elements. -/
theorem cubAM_main_I73 :
    (∀ {d : ℕ} {R : Type v} [CommRing R] [Fintype R] {Sw : Type u} [Fintype Sw]
      [DecidableEq Sw] (sysw : cubAL_StateSys (d + 1) Sw R) (sw : Sw)
      (w : (Fin (d + 1) → ℕ) → R), cubAL_Gen sysw sw w →
      ∀ (S : cubAM_AffRel (d + 1)) (C : ℕ),
      (∀ n x, cubAM_Holds S (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) →
      ∀ a : ℕ, C < 2 ^ a →
        (∀ n, cubAM_affSum S w n =
          ∑ᶠ x ∈ {x : Fin d → ℕ | cubAM_Holds S (Fin.cons n x)}, w (Fin.cons n x)) ∧
        (∀ n, cubAM_affSum S w n =
          cubAM_affSumInit sw S ⬝ᵥ
            (((List.ofFn fun i : Fin (Nat.size n) ↦ cubAM_affT sysw S (cubAM_bit n i)).prod *
              cubAM_affT sysw S 0 ^ a) *ᵥ cubAM_affV sysw S)) ∧
        cubAL_Gen (cubAM_affSumSys sysw S a) (cubAM_affSumInit sw S)
          (cubAL_ofSeq (cubAM_affSum S w)) ∧
        (∀ e r : ℕ, r < 2 ^ e → ∀ ℓ n : ℕ, n < 2 ^ ℓ →
          cubAM_affSum S w (2 ^ e * n + r) =
            (cubAM_affSumSys sysw S a).out
              (cubAL_run (cubAM_affSumSys sysw S a).trans ℓ (fun _ ↦ n)
                (cubAM_affSumInit sw S ᵥ*
                  (List.ofFn fun i : Fin e ↦ cubAM_affT sysw S (cubAM_bit r i)).prod))) ∧
        Fintype.card (Sw × cubAM_RelState S → R) =
          Fintype.card R ^ (Fintype.card Sw * cubAM_relCard S) ∧
        cubAL_IsAuto (cubAL_ofSeq (cubAM_affSum S w)) ∧
        (cubAL_kernel (cubAL_ofSeq (cubAM_affSum S w))).ncard ≤
          Fintype.card R ^ (Fintype.card Sw * cubAM_relCard S)) ∧
    (∀ {d : ℕ} {R : Type v} [CommRing R] [Fintype R] (w : (Fin (d + 1) → ℕ) → R),
      cubAL_IsAuto w → ∀ (S : cubAM_AffRel (d + 1)) (C : ℕ),
      (∀ n x, cubAM_Holds S (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) →
        cubAL_IsAuto (cubAL_ofSeq (cubAM_affSum S w)) ∧
        (cubAL_kernel (cubAL_ofSeq (cubAM_affSum S w))).ncard ≤
          Fintype.card R ^ ((cubAL_kernel w).ncard * cubAM_relCard S)) := by
  refine ⟨fun sysw sw w hw S C hC a ha ↦ ?_, fun w hw S C hC ↦ cubAM_affSum_isAuto hw S C hC⟩
  obtain ⟨h1, h2⟩ := cubAM_affSum_isAuto_of_gen sysw sw hw S C hC
  exact ⟨cubAM_affSum_def S w, cubAM_affSum_eq_word sysw sw hw S C hC a ha,
    cubAM_affSum_gen sysw sw hw S C hC a ha,
    fun e r hr ℓ n hn ↦ cubAM_affSum_section sysw sw hw S C hC a ha e r hr ℓ n hn,
    cubAM_affSumSys_card S, h1, h2⟩

/-- Inventory I74, Corollary `mod:cor-affine-arguments` (tex 2756-2772). The conclusion of
Theorem `mod:thm-affine-sums` holds for products of automatic coefficient arrays evaluated at
affine integer arguments, provided that every nonzero term has nonnegative arguments bounded by
a fixed multiple of `n + 1`: let `R` be a finite commutative ring, `G_j : ℤ^{k_j} → R` (`j < r`)
arrays whose restrictions to `ℕ^{k_j}` are automatic, `A_{j,t}` affine forms on `ℕ^{1+d}`, `S` an
affine relation with `(n, x) ∈ S ⇒ x_i ≤ C (n + 1)`, and assume that every term with
`(n, x) ∈ S` and `∏_j G_j(A_j(n, x)) ≠ 0` has `0 ≤ A_{j,t}(n, x) ≤ B (n + 1)`. Then
`n ↦ ∑_{x : (n, x) ∈ S} ∏_j G_j(A_j(n, x))`:
(1) for explicit finite systems producing the `G_j`, is produced by the explicit finite system
`cubAM_prodArgSys` (for every `a` with `max(C, B) < 2^a`), which has
`|R|^{(∏_j |S_j|) · cubAM_relCard (cubAM_argRel S (cubAM_prodForms A) B)}` states, and has a
finite binary kernel with at most that many elements;
(2) has a finite binary kernel whenever the restrictions of the `G_j` have finite binary kernels.
The values of `G_j` at negative arguments are arbitrary (they only occur in zero terms). -/
theorem cubAM_main_I74 :
    (∀ {d r : ℕ} {k : Fin r → ℕ} {R : Type v} [CommRing R] [Fintype R] {S : Fin r → Type u}
      [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] (sys : ∀ j, cubAL_StateSys (k j) (S j) R)
      (s : ∀ j, S j) (G : ∀ j, (Fin (k j) → ℤ) → R),
      (∀ j, cubAL_Gen (sys j) (s j) fun y ↦ G j fun t ↦ (y t : ℤ)) →
      ∀ (Srel : cubAM_AffRel (d + 1)) (C : ℕ),
      (∀ n x, cubAM_Holds Srel (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) →
      ∀ (A : ∀ j, Fin (k j) → cubAM_AffForm (d + 1)) (B : ℕ),
      (∀ n x, cubAM_Holds Srel (Fin.cons n x) →
        ∏ j, G j (fun t ↦ cubAM_formEval (A j t) (Fin.cons n x)) ≠ 0 →
          ∀ j t, 0 ≤ cubAM_formEval (A j t) (Fin.cons n x) ∧
            cubAM_formEval (A j t) (Fin.cons n x) ≤ B * (n + 1)) →
        (∀ a : ℕ, max C B < 2 ^ a →
          cubAL_Gen (cubAM_prodArgSys sys Srel A B a) (cubAM_prodArgInit s Srel A B)
            (cubAL_ofSeq
              (cubAM_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m))) ∧
        Fintype.card
            ((Unit × ∀ j, S j) × cubAM_RelState (cubAM_argRel Srel (cubAM_prodForms A) B) →
              R) =
          Fintype.card R ^ ((∏ j, Fintype.card (S j)) *
            cubAM_relCard (cubAM_argRel Srel (cubAM_prodForms A) B)) ∧
        cubAL_IsAuto
          (cubAL_ofSeq (cubAM_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m)) ∧
        (cubAL_kernel (cubAL_ofSeq
            (cubAM_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m))).ncard ≤
          Fintype.card R ^ ((∏ j, Fintype.card (S j)) *
            cubAM_relCard (cubAM_argRel Srel (cubAM_prodForms A) B))) ∧
    (∀ {d r : ℕ} {k : Fin r → ℕ} {R : Type v} [CommRing R] [Fintype R]
      (G : ∀ j, (Fin (k j) → ℤ) → R),
      (∀ j, cubAL_IsAuto fun y ↦ G j fun t ↦ (y t : ℤ)) →
      ∀ (Srel : cubAM_AffRel (d + 1)) (C : ℕ),
      (∀ n x, cubAM_Holds Srel (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) →
      ∀ (A : ∀ j, Fin (k j) → cubAM_AffForm (d + 1)) (B : ℕ),
      (∀ n x, cubAM_Holds Srel (Fin.cons n x) →
        ∏ j, G j (fun t ↦ cubAM_formEval (A j t) (Fin.cons n x)) ≠ 0 →
          ∀ j t, 0 ≤ cubAM_formEval (A j t) (Fin.cons n x) ∧
            cubAM_formEval (A j t) (Fin.cons n x) ≤ B * (n + 1)) →
        cubAL_IsAuto
          (cubAL_ofSeq (cubAM_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m))) := by
  refine ⟨fun sys s G hG Srel C hC A B hprov ↦ ?_,
    fun G hG Srel C hC A B hprov ↦ cubAM_prodArg_isAuto G hG Srel C hC A B hprov⟩
  obtain ⟨h1, h2⟩ := cubAM_prodArgSys_isAuto sys s G hG Srel C hC A B hprov
  exact ⟨fun a ha ↦ cubAM_prodArgSys_gen sys s G hG Srel C hC A B hprov a ha,
    cubAM_prodArgSys_card Srel A B, h1, h2⟩

end Ising3D
