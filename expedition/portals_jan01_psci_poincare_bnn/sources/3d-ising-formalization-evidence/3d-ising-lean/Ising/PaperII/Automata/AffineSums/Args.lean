import Ising.PaperII.Automata.AffineSums.AffSum

/-!
# Bounded affine substitutions with several retained indices

Stage ExAD, part 3: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`,
tex 4085, last sentence: the multi-index bounded affine summation "also proves closure under
bounded affine substitutions of the indices as in corollary `mod:cor-affine-arguments`". This is
the version with several retained indices of `CubAMArgs.lean`: products of automatic arrays
evaluated at affine integer arguments, provided that every nonzero term has nonnegative
arguments bounded by a fixed multiple of `1 + ∑_j n_j`.

Proof as for one retained index: each argument `A_t(n, x)` (`t < K`) becomes a new summed
variable `y_t` with the affine equality `y_t = A_t(n, x)` and the affine inequality
`y_t ≤ B (1 + ∑_j n_j)` (the corrected form: the inequality restates the assumed bound, keeps
the fibre bound, and only removes terms that vanish by the hypothesis). The extended tuples are
`(n, x, y) ∈ ℕ^{b + (d + K)}`, written `Fin.append n z` with `z = Fin.append x y`.

* `exAD_argRel S A B` is the extended affine relation (`exAD_holds_argRel`), with the fibre
  bound `max C B` (`exAD_argRel_bound`);
* `exAD_affSum_argRel`: the extended sum of `w(n, x) W(y)` is the sum of `w(n, x) W̃(A(n, x))`
  over `(n, x) ∈ S`, where `W̃` is any extension of `W` to integer arguments;
* `exAD_argSys_gen`: explicit finite system for the latter sum (`exAD_argSys_card`), and
  `exAD_argSys_reach`: its padding-invariant subsystem of reachable states;
* products: `exAD_prodArgSys_gen` (explicit system, with `exAD_prodArgSys_card`),
  `exAD_prodArgSys_reach` (padding-invariant subsystem), `exAD_prodArgSys_isAuto` and
  `exAD_prodArg_isAuto` (finite joint binary kernel);
* no summed index (`d = 0`): `exAD_subst_gen`, `exAD_subst_isAuto`, the closure of automatic
  arrays under bounded affine substitutions `n ↦ ∏_j G_j(A_j(n))` of the indices.

As in `CubAMArgs.lean` the arrays `G_j` are given on integer arguments, `G_j : ℤ^{k_j} → R`, and
"automatic" refers to their restriction to `ℕ^{k_j}`; their values at negative arguments are
arbitrary, since by the hypothesis such arguments only occur in zero terms.
-/

set_option autoImplicit false

namespace Ising3D

open Matrix

universe u v w

/-! ### Extended tuples `(n, x, y)` -/

/-- The positions of `(n, x)` in the extended tuple `(n, x, y) ∈ ℕ^{b + (d + K)}`. -/
def exAD_nxIdx (b d K : ℕ) : Fin (b + d) → Fin (b + (d + K)) :=
  Fin.addCases (fun j ↦ Fin.castAdd (d + K) j) fun i ↦ Fin.natAdd b (Fin.castAdd K i)

/-- The positions of `y` in the extended tuple `(n, x, y) ∈ ℕ^{b + (d + K)}`. -/
def exAD_yIdx (b d K : ℕ) : Fin K → Fin (b + (d + K)) :=
  fun t ↦ Fin.natAdd b (Fin.natAdd d t)

/-- Reading the `(n, x)` part of `(n, z)`, `z = (x, y)`. -/
theorem exAD_append_nxIdx {b d K : ℕ} (n : Fin b → ℕ) (z : Fin (d + K) → ℕ) :
    (fun k ↦ (Fin.append n z : Fin (b + (d + K)) → ℕ) (exAD_nxIdx b d K k)) =
      Fin.append n fun i ↦ z (Fin.castAdd K i) := by
  funext k
  induction k using Fin.addCases with
  | left j => simp [exAD_nxIdx]
  | right i => simp [exAD_nxIdx]

/-- Reading the `y` part of `(n, z)`, `z = (x, y)`. -/
theorem exAD_append_yIdx {b d K : ℕ} (n : Fin b → ℕ) (z : Fin (d + K) → ℕ) (t : Fin K) :
    (Fin.append n z : Fin (b + (d + K)) → ℕ) (exAD_yIdx b d K t) = z (Fin.natAdd d t) := by
  simp [exAD_yIdx]

/-- The affine form `B (1 + ∑_j n_j)` in the retained indices of `(n, z) ∈ ℕ^{b + m}`. -/
def exAD_formTotal (b m : ℕ) (B : ℤ) : cubAM_AffForm (b + m) :=
  ⟨B, Fin.append (fun _ ↦ B) fun _ ↦ 0⟩

/-- The value of the total form: `B (1 + ∑_j n_j)`. -/
@[simp] theorem exAD_formEval_total {b m : ℕ} (B : ℤ) (n : Fin b → ℕ) (z : Fin m → ℕ) :
    cubAM_formEval (exAD_formTotal b m B) (Fin.append n z) = B * (1 + ∑ j, (n j : ℤ)) := by
  simp only [cubAM_formEval, exAD_formTotal, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  ring

/-- The extended affine relation on `(n, x, y)`: `(n, x) ∈ S` and, for every argument slot `t`,
`y_t - A_t(n, x) = 0` and `B + B ∑_j n_j - y_t ≥ 0`. -/
def exAD_argRel {b d K : ℕ} (S : cubAM_AffRel (b + d)) (A : Fin K → cubAM_AffForm (b + d))
    (B : ℕ) : cubAM_AffRel (b + (d + K)) :=
  .inter (cubAM_relComap (exAD_nxIdx b d K) S)
    (cubAM_relAll fun t ↦ .inter
      (.eqZero (cubAM_formAdd (cubAM_formCoord (exAD_yIdx b d K t))
        (cubAM_formSmul (-1) (cubAM_formComap (exAD_nxIdx b d K) (A t)))))
      (.nonneg (cubAM_formAdd (exAD_formTotal b (d + K) (B : ℤ))
        (cubAM_formSmul (-1) (cubAM_formCoord (exAD_yIdx b d K t))))))

/-- The extended relation holds at `(n, x, y)` if and only if `(n, x) ∈ S` and
`y_t = A_t(n, x) ≤ B (1 + ∑_j n_j)` for every slot `t`. -/
theorem exAD_holds_argRel {b d K : ℕ} (S : cubAM_AffRel (b + d))
    (A : Fin K → cubAM_AffForm (b + d)) (B : ℕ) (n : Fin b → ℕ) (z : Fin (d + K) → ℕ) :
    cubAM_Holds (exAD_argRel S A B) (Fin.append n z) ↔
      cubAM_Holds S (Fin.append n fun i ↦ z (Fin.castAdd K i)) ∧
        ∀ t, (z (Fin.natAdd d t) : ℤ) =
            cubAM_formEval (A t) (Fin.append n fun i ↦ z (Fin.castAdd K i)) ∧
          (z (Fin.natAdd d t) : ℤ) ≤ B * (1 + ∑ j, (n j : ℤ)) := by
  simp only [exAD_argRel, cubAM_Holds, cubAM_holds_relComap, cubAM_holds_relAll,
    cubAM_formEval_add, cubAM_formEval_smul, cubAM_formEval_comap, cubAM_formEval_coord,
    exAD_formEval_total, exAD_append_nxIdx, exAD_append_yIdx]
  refine and_congr Iff.rfl (forall_congr' fun t ↦ ?_)
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The fibre bound of the extended relation: if the fibres of `S` satisfy
`x_i ≤ C (1 + ∑_j n_j)`, the fibres of the extended relation satisfy
`z_i ≤ max(C, B) (1 + ∑_j n_j)`. -/
theorem exAD_argRel_bound {b d K : ℕ} (S : cubAM_AffRel (b + d))
    (A : Fin K → cubAM_AffForm (b + d)) (C B : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (n : Fin b → ℕ) (z : Fin (d + K) → ℕ)
    (h : cubAM_Holds (exAD_argRel S A B) (Fin.append n z)) (i : Fin (d + K)) :
    z i ≤ max C B * (1 + ∑ j, n j) := by
  rw [exAD_holds_argRel] at h
  induction i using Fin.addCases with
  | left j =>
    have h1 := hC n _ h.1 j
    exact h1.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  | right t =>
    have h3 : z (Fin.natAdd d t) ≤ B * (1 + ∑ j, n j) := by exact_mod_cast (h.2 t).2
    exact h3.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

/-! ### The extended weight -/

/-- The extended weight `(n, x, y) ↦ w(n, x) W(y)`. -/
def exAD_argWeight {b d K : ℕ} {R : Type v} [Mul R] (w : (Fin (b + d) → ℕ) → R)
    (W : (Fin K → ℕ) → R) : (Fin (b + (d + K)) → ℕ) → R :=
  fun m ↦ w (fun k ↦ m (exAD_nxIdx b d K k)) * W (fun t ↦ m (exAD_yIdx b d K t))

/-- The weight system of the extended weight: the product of the two systems read through the
coordinate projections (Lemma `mod:lem-kernel-operations`). -/
def exAD_argWeightSys {b d K : ℕ} {Sw : Type u} {Sv : Type w} {R : Type v} [Mul R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sysW : cubAL_StateSys K Sv R) :
    cubAL_StateSys (b + (d + K)) (Sw × Sv) R :=
  cubAL_pairSys (cubAL_projSys (exAD_nxIdx b d K) sysw) (cubAL_projSys (exAD_yIdx b d K) sysW)
    fun y y₁ ↦ y * y₁

/-- The weight system of the extended weight produces `(n, x, y) ↦ w(n, x) W(y)`. -/
theorem exAD_argWeightSys_gen {b d K : ℕ} {Sw : Type u} {Sv : Type w} {R : Type v} [Mul R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) {w : (Fin (b + d) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysW : cubAL_StateSys K Sv R) (sW : Sv)
    {W : (Fin K → ℕ) → R} (hW : cubAL_Gen sysW sW W) :
    cubAL_Gen (exAD_argWeightSys sysw sysW) (sw, sW) (exAD_argWeight w W) :=
  cubAL_pairSys_gen _ _ _ sw sW (cubAL_projSys_gen _ _ sw hw) (cubAL_projSys_gen _ _ sW hW)

/-- Introducing the arguments as summed variables does not change the sum: if every nonzero term
`w(n, x) W̃(A(n, x))` with `(n, x) ∈ S` has arguments `0 ≤ A_t(n, x) ≤ B (1 + ∑_j n_j)`, then
the sum of `w(n, x) W(y)` over the extended relation equals the sum of `w(n, x) W̃(A(n, x))`
over `S`, where `W(y) = W̃(y)` on `ℕ^K`. -/
theorem exAD_affSum_argRel {b d K : ℕ} {R : Type v} [CommSemiring R] (S : cubAM_AffRel (b + d))
    (A : Fin K → cubAM_AffForm (b + d)) (B : ℕ) (w : (Fin (b + d) → ℕ) → R)
    (Wt : (Fin K → ℤ) → R)
    (hprov : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      w (Fin.append n x) * Wt (fun t ↦ cubAM_formEval (A t) (Fin.append n x)) ≠ 0 →
        ∀ t, 0 ≤ cubAM_formEval (A t) (Fin.append n x) ∧
          cubAM_formEval (A t) (Fin.append n x) ≤ B * (1 + ∑ j, (n j : ℤ)))
    (n : Fin b → ℕ) :
    exAD_affSum (exAD_argRel S A B) (exAD_argWeight w fun y ↦ Wt fun t ↦ (y t : ℤ)) n =
      exAD_affSum S (fun m ↦ w m * Wt fun t ↦ cubAM_formEval (A t) m) n := by
  unfold exAD_affSum exAD_fibreSum
  set F : (Fin d → ℕ) → R :=
    fun x ↦ w (Fin.append n x) * Wt fun t ↦ cubAM_formEval (A t) (Fin.append n x) with hF
  set T : Set (Fin d → ℕ) := {x | cubAM_Holds S (Fin.append n x) ∧
    ∀ t, 0 ≤ cubAM_formEval (A t) (Fin.append n x) ∧
      cubAM_formEval (A t) (Fin.append n x) ≤ B * (1 + ∑ j, (n j : ℤ))} with hT
  have h1 : ∑ᶠ x ∈ {x : Fin d → ℕ | cubAM_Holds S (Fin.append n x)}, F x = ∑ᶠ x ∈ T, F x := by
    apply finsum_mem_inter_support_eq
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, hT]
    constructor
    · rintro ⟨hS, hF0⟩
      exact ⟨⟨hS, hprov n x hS hF0⟩, hF0⟩
    · rintro ⟨⟨hS, -⟩, hF0⟩
      exact ⟨hS, hF0⟩
  change _ = ∑ᶠ x ∈ {x : Fin d → ℕ | cubAM_Holds S (Fin.append n x)}, F x
  rw [h1]
  symm
  refine finsum_mem_eq_of_bijOn
    (fun x ↦ Fin.append x fun t ↦ (cubAM_formEval (A t) (Fin.append n x)).toNat) ⟨?_, ?_, ?_⟩ ?_
  · rintro x ⟨hS, hA⟩
    change cubAM_Holds (exAD_argRel S A B) (Fin.append n _)
    rw [exAD_holds_argRel]
    simp only [Fin.append_left, Fin.append_right]
    refine ⟨hS, fun t ↦ ?_⟩
    rw [Int.toNat_of_nonneg (hA t).1]
    exact ⟨rfl, (hA t).2⟩
  · intro x _ x₁ _ h
    funext i
    have := congrFun h (Fin.castAdd K i)
    simpa [Fin.append_left] using this
  · intro z hz
    change cubAM_Holds (exAD_argRel S A B) (Fin.append n z) at hz
    rw [exAD_holds_argRel] at hz
    refine ⟨fun i ↦ z (Fin.castAdd K i), ⟨hz.1, fun t ↦ ?_⟩, ?_⟩
    · rw [← (hz.2 t).1]
      exact ⟨by positivity, (hz.2 t).2⟩
    · have hy : (fun t ↦ (cubAM_formEval (A t)
          (Fin.append n fun i ↦ z (Fin.castAdd K i))).toNat) = fun t ↦ z (Fin.natAdd d t) :=
        funext fun t ↦ by rw [← (hz.2 t).1, Int.toNat_natCast]
      change Fin.append (fun i ↦ z (Fin.castAdd K i)) _ = z
      rw [hy]
      exact Fin.append_castAdd_natAdd
  · rintro x ⟨-, hA⟩
    simp only [exAD_argWeight, exAD_append_nxIdx, exAD_append_yIdx, Fin.append_left,
      Fin.append_right, hF]
    congr 2
    funext t
    rw [Int.toNat_of_nonneg (hA t).1]

/-- The explicit system for a bounded affine sum of `w(n, x) W̃(A(n, x))` with several retained
indices: the bounded affine summation system of the extended weight and the extended
relation. -/
def exAD_argSys {b d K : ℕ} {Sw : Type u} {Sv : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sv] [DecidableEq Sv] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sysW : cubAL_StateSys K Sv R)
    (S : cubAM_AffRel (b + d)) (A : Fin K → cubAM_AffForm (b + d)) (B a : ℕ) :
    cubAL_StateSys b ((Sw × Sv) × cubAM_RelState (exAD_argRel S A B) → R) R :=
  exAD_affSumSys (exAD_argWeightSys sysw sysW) (exAD_argRel S A B) a

/-- The initial row vector of `exAD_argSys`. -/
def exAD_argInit {b d K : ℕ} {Sw : Type u} {Sv : Type w} [DecidableEq Sw] [DecidableEq Sv]
    {R : Type v} [CommSemiring R] (sw : Sw) (sW : Sv) (S : cubAM_AffRel (b + d))
    (A : Fin K → cubAM_AffForm (b + d)) (B : ℕ) :
    (Sw × Sv) × cubAM_RelState (exAD_argRel S A B) → R :=
  exAD_affSumInit (sw, sW) (exAD_argRel S A B)

/-- Affine arguments with several retained indices, explicit system: let `sysw` produce `w` on
`ℕ^{b+d}`, and `sysW` produce the restriction to `ℕ^K` of `W̃ : ℤ^K → R`. Let the fibres of the
affine relation `S` satisfy `x_i ≤ C (1 + ∑_j n_j)`, let every nonzero term
`w(n, x) W̃(A(n, x))` with `(n, x) ∈ S` have arguments `0 ≤ A_t(n, x) ≤ B (1 + ∑_j n_j)`, and
let `max(C, B) (b + 1) < 2^a`. Then `exAD_argSys` produces
`n ↦ ∑_{x : (n, x) ∈ S} w(n, x) W̃(A(n, x))`. -/
theorem exAD_argSys_gen {b d K : ℕ} {Sw : Type u} {Sv : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sv] [DecidableEq Sv] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) {w : (Fin (b + d) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysW : cubAL_StateSys K Sv R) (sW : Sv) {Wt : (Fin K → ℤ) → R}
    (hW : cubAL_Gen sysW sW fun y ↦ Wt fun t ↦ (y t : ℤ)) (S : cubAM_AffRel (b + d)) (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (A : Fin K → cubAM_AffForm (b + d)) (B : ℕ)
    (hprov : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      w (Fin.append n x) * Wt (fun t ↦ cubAM_formEval (A t) (Fin.append n x)) ≠ 0 →
        ∀ t, 0 ≤ cubAM_formEval (A t) (Fin.append n x) ∧
          cubAM_formEval (A t) (Fin.append n x) ≤ B * (1 + ∑ j, (n j : ℤ)))
    (a : ℕ) (ha : max C B * (b + 1) < 2 ^ a) :
    cubAL_Gen (exAD_argSys sysw sysW S A B a) (exAD_argInit sw sW S A B)
      (exAD_affSum S fun m ↦ w m * Wt fun t ↦ cubAM_formEval (A t) m) := by
  have h := exAD_affSum_gen (exAD_argWeightSys sysw sysW) (sw, sW)
    (exAD_argWeightSys_gen sysw sw hw sysW sW hW) (exAD_argRel S A B) (max C B)
    (exAD_argRel_bound S A C B hC) a ha
  have e : exAD_affSum (exAD_argRel S A B) (exAD_argWeight w fun y ↦ Wt fun t ↦ (y t : ℤ)) =
      exAD_affSum S (fun m ↦ w m * Wt fun t ↦ cubAM_formEval (A t) m) :=
    funext (exAD_affSum_argRel S A B w Wt hprov)
  rw [e] at h
  exact h

/-- The system `exAD_argSys` has `|R|^{|Sw| |Sv| · cubAM_relCard (exAD_argRel S A B)}` states. -/
theorem exAD_argSys_card {b d K : ℕ} {Sw : Type u} {Sv : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sv] [DecidableEq Sv] {R : Type v} [Fintype R] (S : cubAM_AffRel (b + d))
    (A : Fin K → cubAM_AffForm (b + d)) (B : ℕ) :
    Fintype.card ((Sw × Sv) × cubAM_RelState (exAD_argRel S A B) → R) =
      Fintype.card R ^
        (Fintype.card Sw * Fintype.card Sv * cubAM_relCard (exAD_argRel S A B)) := by
  rw [exAD_affSumSys_card, Fintype.card_prod]

/-- Affine arguments with several retained indices, padding-invariant explicit system: under the
hypotheses of `exAD_argSys_gen` with a finite output ring, the subsystem of the reachable states
of `exAD_argSys` produces `n ↦ ∑_{x : (n, x) ∈ S} w(n, x) W̃(A(n, x))`, satisfies
`out (trans 0 s) = out s` for every state, and has at most
`|R|^{|Sw| |Sv| · cubAM_relCard (exAD_argRel S A B)}` states. -/
theorem exAD_argSys_reach {b d K : ℕ} {Sw : Type u} {Sv : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sv] [DecidableEq Sv] {R : Type v} [CommSemiring R] [Fintype R]
    (sysw : cubAL_StateSys (b + d) Sw R) (sw : Sw) {w : (Fin (b + d) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysW : cubAL_StateSys K Sv R) (sW : Sv) {Wt : (Fin K → ℤ) → R}
    (hW : cubAL_Gen sysW sW fun y ↦ Wt fun t ↦ (y t : ℤ)) (S : cubAM_AffRel (b + d)) (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (A : Fin K → cubAM_AffForm (b + d)) (B : ℕ)
    (hprov : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds S (Fin.append n x) →
      w (Fin.append n x) * Wt (fun t ↦ cubAM_formEval (A t) (Fin.append n x)) ≠ 0 →
        ∀ t, 0 ≤ cubAM_formEval (A t) (Fin.append n x) ∧
          cubAM_formEval (A t) (Fin.append n x) ≤ B * (1 + ∑ j, (n j : ℤ)))
    (a : ℕ) (ha : max C B * (b + 1) < 2 ^ a) :
    cubAL_Gen (cubAO_reachSys (exAD_argSys sysw sysW S A B a) (exAD_argInit sw sW S A B))
        (cubAO_reachInit (exAD_argSys sysw sysW S A B a) (exAD_argInit sw sW S A B))
        (exAD_affSum S fun m ↦ w m * Wt fun t ↦ cubAM_formEval (A t) m) ∧
      cubAL_PadInv
        (cubAO_reachSys (exAD_argSys sysw sysW S A B a) (exAD_argInit sw sW S A B)) ∧
      Nat.card (cubAO_Reach (exAD_argSys sysw sysW S A B a) (exAD_argInit sw sW S A B)) ≤
        Fintype.card R ^
          (Fintype.card Sw * Fintype.card Sv * cubAM_relCard (exAD_argRel S A B)) := by
  obtain ⟨h1, h2, h3⟩ := exAD_reachSys_spec _ _
    (exAD_argSys_gen sysw sw hw sysW sW hW S C hC A B hprov a ha)
  refine ⟨h1, h2, h3.trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card, exAD_argSys_card]

/-! ### Products of arrays at affine arguments -/

/-- The affine arguments `A_{j,t}` on the packed slots `Fin (∑_j k_j) ≃ Σ_j Fin k_j`
(`finSigmaFinEquiv`), for forms in any number of variables. -/
def exAD_prodForms {r : ℕ} {k : Fin r → ℕ} {D : ℕ} (A : ∀ j, Fin (k j) → cubAM_AffForm D) :
    Fin (∑ j, k j) → cubAM_AffForm D :=
  fun s ↦ A (finSigmaFinEquiv.symm s).1 (finSigmaFinEquiv.symm s).2

/-- The packed product at the packed arguments is `∏_j G_j(A_j(m))`. -/
theorem exAD_prodArg_forms {r : ℕ} {k : Fin r → ℕ} {D : ℕ} {R : Type v} [CommMonoid R]
    (G : ∀ j, (Fin (k j) → ℤ) → R) (A : ∀ j, Fin (k j) → cubAM_AffForm D) (m : Fin D → ℕ) :
    cubAM_prodArg G (fun s ↦ cubAM_formEval (exAD_prodForms A s) m) =
      ∏ j, G j fun t ↦ cubAM_formEval (A j t) m := by
  have key : ∀ p : (Σ j, Fin (k j)),
      cubAM_formEval (A (finSigmaFinEquiv.symm (finSigmaFinEquiv p)).1
        (finSigmaFinEquiv.symm (finSigmaFinEquiv p)).2) m = cubAM_formEval (A p.1 p.2) m :=
    fun p ↦ congrArg (fun q : (Σ j, Fin (k j)) ↦ cubAM_formEval (A q.1 q.2) m)
      (Equiv.symm_apply_apply _ p)
  simp only [cubAM_prodArg, exAD_prodForms, key]

/-- The explicit system for `n ↦ ∑_{x : (n, x) ∈ S} ∏_j G_j(A_j(n, x))` with several retained
indices `n ∈ ℕ^b`. -/
def exAD_prodArgSys {b d r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u} [∀ j, Fintype (S j)]
    [∀ j, DecidableEq (S j)] {R : Type v} [CommSemiring R]
    (sys : ∀ j, cubAL_StateSys (k j) (S j) R) (Srel : cubAM_AffRel (b + d))
    (A : ∀ j, Fin (k j) → cubAM_AffForm (b + d)) (B a : ℕ) :
    cubAL_StateSys b
      ((Unit × ∀ j, S j) × cubAM_RelState (exAD_argRel Srel (exAD_prodForms A) B) → R) R :=
  exAD_argSys (cubAM_oneSys (b + d) R) (cubAM_prodSys sys) Srel (exAD_prodForms A) B a

/-- The initial row vector of `exAD_prodArgSys`. -/
def exAD_prodArgInit {b d r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u} [∀ j, DecidableEq (S j)]
    {R : Type v} [CommSemiring R] (s : ∀ j, S j) (Srel : cubAM_AffRel (b + d))
    (A : ∀ j, Fin (k j) → cubAM_AffForm (b + d)) (B : ℕ) :
    (Unit × ∀ j, S j) × cubAM_RelState (exAD_argRel Srel (exAD_prodForms A) B) → R :=
  exAD_argInit () s Srel (exAD_prodForms A) B

/-- Products of automatic arrays at affine arguments with several retained indices, explicit
system (paper, tex 4085, last sentence): let `sys j` produce (the restriction to `ℕ^{k_j}` of)
`G_j : ℤ^{k_j} → R`, let the fibres of the affine relation `S` satisfy
`x_i ≤ C (1 + ∑_j n_j)`, let every nonzero term `∏_j G_j(A_j(n, x))` with `(n, x) ∈ S` have
arguments `0 ≤ A_{j,t}(n, x) ≤ B (1 + ∑_j n_j)`, and let `max(C, B) (b + 1) < 2^a`. Then
`exAD_prodArgSys` produces `n ↦ ∑_{x : (n, x) ∈ S} ∏_j G_j(A_j(n, x))`. -/
theorem exAD_prodArgSys_gen {b d r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u}
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] {R : Type v} [CommSemiring R]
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
    cubAL_Gen (exAD_prodArgSys sys Srel A B a) (exAD_prodArgInit s Srel A B)
      (exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m) := by
  have hprov1 : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds Srel (Fin.append n x) →
      (1 : R) * cubAM_prodArg G (fun t ↦ cubAM_formEval (exAD_prodForms A t) (Fin.append n x))
          ≠ 0 →
        ∀ t, 0 ≤ cubAM_formEval (exAD_prodForms A t) (Fin.append n x) ∧
          cubAM_formEval (exAD_prodForms A t) (Fin.append n x) ≤
            B * (1 + ∑ i, (n i : ℤ)) := by
    intro n x hS hne t
    rw [one_mul, exAD_prodArg_forms] at hne
    exact hprov n x hS hne _ _
  have h := exAD_argSys_gen (cubAM_oneSys (b + d) R) () (cubAM_oneSys_gen (b + d) R)
    (cubAM_prodSys sys) s (cubAM_prodSys_gen sys s G hG) Srel C hC (exAD_prodForms A) B
    hprov1 a ha
  have e : (exAD_affSum Srel fun m ↦ (1 : R) *
        cubAM_prodArg G fun t ↦ cubAM_formEval (exAD_prodForms A t) m) =
      exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m := by
    congr 1
    funext m
    rw [one_mul, exAD_prodArg_forms]
  rw [← e]
  exact h

/-- The system `exAD_prodArgSys` has
`|R|^{(∏_j |S_j|) · cubAM_relCard (exAD_argRel S (exAD_prodForms A) B)}` states. -/
theorem exAD_prodArgSys_card {b d r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u}
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] {R : Type v} [Fintype R]
    (Srel : cubAM_AffRel (b + d)) (A : ∀ j, Fin (k j) → cubAM_AffForm (b + d)) (B : ℕ) :
    Fintype.card ((Unit × ∀ j, S j) × cubAM_RelState (exAD_argRel Srel (exAD_prodForms A) B) →
        R) =
      Fintype.card R ^
        ((∏ j, Fintype.card (S j)) * cubAM_relCard (exAD_argRel Srel (exAD_prodForms A) B)) := by
  rw [exAD_affSumSys_card, Fintype.card_prod, Fintype.card_unit, one_mul, Fintype.card_pi]

/-- Products of automatic arrays at affine arguments with several retained indices, explicit
system, kernel level: under the hypotheses of `exAD_prodArgSys_gen` with a finite output ring,
the sum has a finite joint binary kernel with at most
`|R|^{(∏_j |S_j|) · cubAM_relCard (exAD_argRel S (exAD_prodForms A) B)}` elements. -/
theorem exAD_prodArgSys_isAuto {b d r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u}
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
          cubAM_formEval (A j t) (Fin.append n x) ≤ B * (1 + ∑ i, (n i : ℤ))) :
    cubAL_IsAuto (exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m) ∧
      (cubAL_kernel
          (exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m)).ncard ≤
        Fintype.card R ^ ((∏ j, Fintype.card (S j)) *
          cubAM_relCard (exAD_argRel Srel (exAD_prodForms A) B)) := by
  obtain ⟨a, ha⟩ : ∃ a, max C B * (b + 1) < 2 ^ a := ⟨_, Nat.lt_two_pow_self⟩
  have h := exAD_prodArgSys_gen sys s G hG Srel C hC A B hprov a ha
  refine ⟨cubAL_isAuto_of_gen _ _ h, ?_⟩
  have h2 := cubAL_kernel_ncard_le _ _ h
  rwa [Nat.card_eq_fintype_card, exAD_prodArgSys_card] at h2

/-- Products of automatic arrays at affine arguments with several retained indices,
padding-invariant explicit system: under the hypotheses of `exAD_prodArgSys_gen` with a finite
output ring, the subsystem of the reachable states of `exAD_prodArgSys` produces
`n ↦ ∑_{x : (n, x) ∈ S} ∏_j G_j(A_j(n, x))`, satisfies `out (trans 0 s) = out s` for every
state, and has at most
`|R|^{(∏_j |S_j|) · cubAM_relCard (exAD_argRel S (exAD_prodForms A) B)}` states. -/
theorem exAD_prodArgSys_reach {b d r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u}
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
          cubAM_relCard (exAD_argRel Srel (exAD_prodForms A) B)) := by
  obtain ⟨h1, h2, h3⟩ := exAD_reachSys_spec _ _
    (exAD_prodArgSys_gen sys s G hG Srel C hC A B hprov a ha)
  refine ⟨h1, h2, h3.trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card, exAD_prodArgSys_card]

/-- Products of automatic arrays at affine arguments with several retained indices, kernel level
(paper, tex 4085, last sentence): if the restrictions to `ℕ^{k_j}` of `G_j : ℤ^{k_j} → R` have
finite binary kernels, the fibres of `S` satisfy `x_i ≤ C (1 + ∑_j n_j)` and every nonzero term
has arguments `0 ≤ A_{j,t}(n, x) ≤ B (1 + ∑_j n_j)`, then
`n ↦ ∑_{x : (n, x) ∈ S} ∏_j G_j(A_j(n, x))` has a finite joint binary kernel. -/
theorem exAD_prodArg_isAuto {b d r : ℕ} {k : Fin r → ℕ} {R : Type v} [CommSemiring R]
    [Fintype R] (G : ∀ j, (Fin (k j) → ℤ) → R)
    (hG : ∀ j, cubAL_IsAuto fun y ↦ G j fun t ↦ (y t : ℤ))
    (Srel : cubAM_AffRel (b + d)) (C : ℕ)
    (hC : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds Srel (Fin.append n x) →
      ∀ i, x i ≤ C * (1 + ∑ j, n j))
    (A : ∀ j, Fin (k j) → cubAM_AffForm (b + d)) (B : ℕ)
    (hprov : ∀ (n : Fin b → ℕ) (x : Fin d → ℕ), cubAM_Holds Srel (Fin.append n x) →
      ∏ j, G j (fun t ↦ cubAM_formEval (A j t) (Fin.append n x)) ≠ 0 →
        ∀ j t, 0 ≤ cubAM_formEval (A j t) (Fin.append n x) ∧
          cubAM_formEval (A j t) (Fin.append n x) ≤ B * (1 + ∑ i, (n i : ℤ))) :
    cubAL_IsAuto (exAD_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m) := by
  classical
  have : ∀ j, Fintype (cubAL_kernel fun y ↦ G j fun t ↦ (y t : ℤ)) := fun j ↦ (hG j).fintype
  obtain ⟨a, ha⟩ : ∃ a, max C B * (b + 1) < 2 ^ a := ⟨_, Nat.lt_two_pow_self⟩
  exact cubAL_isAuto_of_gen _ _
    (exAD_prodArgSys_gen (fun j ↦ cubAL_kernelSys fun y ↦ G j fun t ↦ (y t : ℤ))
      (fun j ↦ ⟨_, cubAL_self_mem_kernel _⟩) G (fun j ↦ cubAL_kernelSys_gen _ _) Srel C hC A B
      hprov a ha)

/-! ### No summed index: bounded affine substitutions of the indices -/

/-- With no summed index the tuple `(n, x)` is `n`. -/
theorem exAD_append_empty {b : ℕ} (n : Fin b → ℕ) (x : Fin 0 → ℕ) :
    (Fin.append n x : Fin (b + 0) → ℕ) = n := by
  funext i
  induction i using Fin.addCases with
  | left j => rw [Fin.append_left]; rfl
  | right j => exact j.elim0

/-- With no summed index and the true relation, the bounded affine sum is the weight itself. -/
theorem exAD_affSum_empty {b : ℕ} {R : Type v} [AddCommMonoid R] (F : (Fin b → ℕ) → R)
    (n : Fin b → ℕ) : exAD_affSum (b := b) (d := 0) (cubAM_relTrue b) F n = F n := by
  have hset : {x : Fin 0 → ℕ | cubAM_Holds (cubAM_relTrue b) (Fin.append n x)} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ cubAM_holds_relTrue _
  rw [exAD_affSum_def, hset, finsum_mem_univ, finsum_unique, exAD_append_empty]

/-- Bounded affine substitutions of the indices, explicit system (paper, tex 4085, last
sentence): let `sys j` produce the restriction to `ℕ^{k_j}` of `G_j : ℤ^{k_j} → R`, let
`A_{j,t}` be affine forms in `n ∈ ℕ^b` such that every nonzero product `∏_j G_j(A_j(n))` has
arguments `0 ≤ A_{j,t}(n) ≤ B (1 + ∑_i n_i)`, and let `B (b + 1) < 2^a`. Then the explicit
system `exAD_prodArgSys` (no summed index, true relation) produces `n ↦ ∏_j G_j(A_j(n))`. -/
theorem exAD_subst_gen {b r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u} [∀ j, Fintype (S j)]
    [∀ j, DecidableEq (S j)] {R : Type v} [CommSemiring R]
    (sys : ∀ j, cubAL_StateSys (k j) (S j) R) (s : ∀ j, S j) (G : ∀ j, (Fin (k j) → ℤ) → R)
    (hG : ∀ j, cubAL_Gen (sys j) (s j) fun y ↦ G j fun t ↦ (y t : ℤ))
    (A : ∀ j, Fin (k j) → cubAM_AffForm b) (B : ℕ)
    (hprov : ∀ n : Fin b → ℕ, ∏ j, G j (fun t ↦ cubAM_formEval (A j t) n) ≠ 0 →
      ∀ j t, 0 ≤ cubAM_formEval (A j t) n ∧
        cubAM_formEval (A j t) n ≤ B * (1 + ∑ i, (n i : ℤ)))
    (a : ℕ) (ha : B * (b + 1) < 2 ^ a) :
    cubAL_Gen (exAD_prodArgSys (b := b) (d := 0) sys (cubAM_relTrue b) A B a)
      (exAD_prodArgInit (b := b) (d := 0) s (cubAM_relTrue b) A B)
      (fun n ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) n) := by
  have h := exAD_prodArgSys_gen (b := b) (d := 0) sys s G hG (cubAM_relTrue b) 0
    (fun _ x _ i ↦ i.elim0) A B
    (fun n x _ hne ↦ by
      rw [exAD_append_empty] at hne ⊢
      exact hprov n hne)
    a (by simpa using ha)
  have e : (exAD_affSum (b := b) (d := 0) (cubAM_relTrue b)
      fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m) =
      fun n ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) n :=
    funext fun n ↦ exAD_affSum_empty _ n
  rw [e] at h
  exact h

/-- Closure of automatic arrays under bounded affine substitutions of the indices (paper,
tex 4085, last sentence): if the restrictions to `ℕ^{k_j}` of `G_j : ℤ^{k_j} → R` have finite
binary kernels and every nonzero product `∏_j G_j(A_j(n))` has arguments
`0 ≤ A_{j,t}(n) ≤ B (1 + ∑_i n_i)`, then `n ↦ ∏_j G_j(A_j(n))` on `ℕ^b` has a finite joint
binary kernel. -/
theorem exAD_subst_isAuto {b r : ℕ} {k : Fin r → ℕ} {R : Type v} [CommSemiring R] [Fintype R]
    (G : ∀ j, (Fin (k j) → ℤ) → R) (hG : ∀ j, cubAL_IsAuto fun y ↦ G j fun t ↦ (y t : ℤ))
    (A : ∀ j, Fin (k j) → cubAM_AffForm b) (B : ℕ)
    (hprov : ∀ n : Fin b → ℕ, ∏ j, G j (fun t ↦ cubAM_formEval (A j t) n) ≠ 0 →
      ∀ j t, 0 ≤ cubAM_formEval (A j t) n ∧
        cubAM_formEval (A j t) n ≤ B * (1 + ∑ i, (n i : ℤ))) :
    cubAL_IsAuto (fun n : Fin b → ℕ ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) n) := by
  classical
  have : ∀ j, Fintype (cubAL_kernel fun y ↦ G j fun t ↦ (y t : ℤ)) := fun j ↦ (hG j).fintype
  obtain ⟨a, ha⟩ : ∃ a, B * (b + 1) < 2 ^ a := ⟨_, Nat.lt_two_pow_self⟩
  exact cubAL_isAuto_of_gen _ _
    (exAD_subst_gen (fun j ↦ cubAL_kernelSys fun y ↦ G j fun t ↦ (y t : ℤ))
      (fun j ↦ ⟨_, cubAL_self_mem_kernel _⟩) G (fun j ↦ cubAL_kernelSys_gen _ _) A B hprov a ha)

end Ising3D
