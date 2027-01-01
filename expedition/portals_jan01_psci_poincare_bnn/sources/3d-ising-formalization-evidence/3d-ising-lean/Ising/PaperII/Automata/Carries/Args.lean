import Ising.PaperII.Automata.Carries.AffSum

/-!
# Products of automatic arrays at affine arguments

Stage AM, part 5: `manuscript/cubic_ising_ams.tex`, Corollary `mod:cor-affine-arguments`
(tex 2756-2772). The conclusion of Theorem `mod:thm-affine-sums` also holds for products of
automatic coefficient arrays evaluated at affine integer arguments, provided that every nonzero
term has nonnegative arguments bounded by a fixed multiple of `n + 1`.

Proof as in the paper: each argument `A_t(n, x)` (`t < K`) becomes a new variable `y_t` with the
affine equality `y_t = A_t(n, x)`. Besides, the affine inequality `y_t ≤ B (n + 1)` is imposed:
it restates the assumed bound, keeps the fibre bound of the theorem, and only removes terms that
vanish by the hypothesis. The extended tuples are `(n, x, y) ∈ ℕ^{1 + d + K}`, written
`Fin.cons n z` with `z = Fin.append x y`.

* `cubAM_argRel S A B` is the extended affine relation (`cubAM_holds_argRel`), with the fibre
  bound `max C B` (`cubAM_argRel_bound`);
* `cubAM_affSum_argRel`: the extended sum of `w(n, x) W(y)` is the sum of
  `w(n, x) W̃(A(n, x))` over `(n, x) ∈ S`, where `W̃` is any extension of `W` to integer
  arguments;
* `cubAM_argSys_gen`: explicit finite system for the latter sum;
* products: arrays `G_j` (`j < r`) of arities `k_j` at affine arguments `A_{j,t}` are packed into
  `K = ∑ k_j` slots via `finSigmaFinEquiv` (`cubAM_prodArg`, `cubAM_prodForms`, `cubAM_prodSys`);
  `cubAM_prodArgSys_gen` (explicit system, with `cubAM_prodArgSys_card`) and
  `cubAM_prodArg_isAuto` (finite binary kernel).

The arrays `G_j` are given on integer arguments, `G_j : ℤ^{k_j} → R`, and "automatic" refers to
their restriction to `ℕ^{k_j}`. Their values at negative arguments are arbitrary (for coefficient
arrays one usually extends by zero): by the hypothesis such arguments only occur in zero terms.
-/

set_option autoImplicit false

namespace Ising3D

open Matrix

universe u v w

/-! ### Extended tuples `(n, x, y)` -/

/-- The positions of `(n, x)` in the extended tuple `(n, x, y) ∈ ℕ^{1 + d + K}`. -/
def cubAM_nxIdx (d K : ℕ) : Fin (d + 1) → Fin (d + K + 1) :=
  Fin.cons 0 fun i ↦ (Fin.castAdd K i).succ

/-- The positions of `y` in the extended tuple `(n, x, y) ∈ ℕ^{1 + d + K}`. -/
def cubAM_yIdx (d K : ℕ) : Fin K → Fin (d + K + 1) :=
  fun t ↦ (Fin.natAdd d t).succ

/-- Reading the `(n, x)` part of `(n, z)`, `z = (x, y)`. -/
theorem cubAM_cons_nxIdx {d K : ℕ} (n : ℕ) (z : Fin (d + K) → ℕ) :
    (fun j ↦ (Fin.cons n z : Fin (d + K + 1) → ℕ) (cubAM_nxIdx d K j)) =
      Fin.cons n fun i ↦ z (Fin.castAdd K i) := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [cubAM_nxIdx]
  · simp [cubAM_nxIdx]

/-- Reading the `y` part of `(n, z)`, `z = (x, y)`. -/
theorem cubAM_cons_yIdx {d K : ℕ} (n : ℕ) (z : Fin (d + K) → ℕ) (t : Fin K) :
    (Fin.cons n z : Fin (d + K + 1) → ℕ) (cubAM_yIdx d K t) = z (Fin.natAdd d t) := by
  simp [cubAM_yIdx]

/-- The extended affine relation on `(n, x, y)`: `(n, x) ∈ S` and, for every argument slot `t`,
`y_t - A_t(n, x) = 0` and `B + B n - y_t ≥ 0` (paper, proof of Corollary
`mod:cor-affine-arguments`, tex 2765-2771). -/
def cubAM_argRel {d K : ℕ} (S : cubAM_AffRel (d + 1)) (A : Fin K → cubAM_AffForm (d + 1))
    (B : ℕ) : cubAM_AffRel (d + K + 1) :=
  .inter (cubAM_relComap (cubAM_nxIdx d K) S)
    (cubAM_relAll fun t ↦ .inter
      (.eqZero (cubAM_formAdd (cubAM_formCoord (cubAM_yIdx d K t))
        (cubAM_formSmul (-1) (cubAM_formComap (cubAM_nxIdx d K) (A t)))))
      (.nonneg (cubAM_formAdd
        (cubAM_formAdd (cubAM_formConst (B : ℤ)) (cubAM_formSmul (B : ℤ) (cubAM_formCoord 0)))
        (cubAM_formSmul (-1) (cubAM_formCoord (cubAM_yIdx d K t))))))

/-- The extended relation holds at `(n, x, y)` if and only if `(n, x) ∈ S` and
`y_t = A_t(n, x) ≤ B (n + 1)` for every slot `t`. -/
theorem cubAM_holds_argRel {d K : ℕ} (S : cubAM_AffRel (d + 1))
    (A : Fin K → cubAM_AffForm (d + 1)) (B n : ℕ) (z : Fin (d + K) → ℕ) :
    cubAM_Holds (cubAM_argRel S A B) (Fin.cons n z) ↔
      cubAM_Holds S (Fin.cons n fun i ↦ z (Fin.castAdd K i)) ∧
        ∀ t, (z (Fin.natAdd d t) : ℤ) =
            cubAM_formEval (A t) (Fin.cons n fun i ↦ z (Fin.castAdd K i)) ∧
          (z (Fin.natAdd d t) : ℤ) ≤ B * (n + 1) := by
  simp only [cubAM_argRel, cubAM_Holds, cubAM_holds_relComap, cubAM_holds_relAll,
    cubAM_formEval_add, cubAM_formEval_smul, cubAM_formEval_comap, cubAM_formEval_coord,
    cubAM_formEval_const, cubAM_cons_nxIdx]
  refine and_congr Iff.rfl (forall_congr' fun t ↦ ?_)
  simp only [cubAM_yIdx, Fin.cons_succ, Fin.cons_zero]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The fibre bound of the extended relation: if the fibres of `S` satisfy `x_i ≤ C (n + 1)`, the
fibres of the extended relation satisfy `z_i ≤ max(C, B) (n + 1)` (paper, tex 2768-2769). -/
theorem cubAM_argRel_bound {d K : ℕ} (S : cubAM_AffRel (d + 1))
    (A : Fin K → cubAM_AffForm (d + 1)) (C B : ℕ)
    (hC : ∀ n x, cubAM_Holds S (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1)) (n : ℕ)
    (z : Fin (d + K) → ℕ) (h : cubAM_Holds (cubAM_argRel S A B) (Fin.cons n z))
    (i : Fin (d + K)) : z i ≤ max C B * (n + 1) := by
  rw [cubAM_holds_argRel] at h
  induction i using Fin.addCases with
  | left j =>
    have h1 := hC n _ h.1 j
    exact h1.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  | right t =>
    have h3 : z (Fin.natAdd d t) ≤ B * (n + 1) := by exact_mod_cast (h.2 t).2
    exact h3.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

/-! ### The extended weight -/

/-- The extended weight `(n, x, y) ↦ w(n, x) W(y)`. -/
def cubAM_argWeight {d K : ℕ} {R : Type v} [Mul R] (w : (Fin (d + 1) → ℕ) → R)
    (W : (Fin K → ℕ) → R) : (Fin (d + K + 1) → ℕ) → R :=
  fun m ↦ w (fun j ↦ m (cubAM_nxIdx d K j)) * W (fun t ↦ m (cubAM_yIdx d K t))

/-- The weight system of the extended weight: the product of the two systems read through the
coordinate projections (Lemma `mod:lem-kernel-operations`). -/
def cubAM_argWeightSys {d K : ℕ} {Sw : Type u} {Sv : Type w} {R : Type v} [Mul R]
    (sysw : cubAL_StateSys (d + 1) Sw R) (sysW : cubAL_StateSys K Sv R) :
    cubAL_StateSys (d + K + 1) (Sw × Sv) R :=
  cubAL_pairSys (cubAL_projSys (cubAM_nxIdx d K) sysw) (cubAL_projSys (cubAM_yIdx d K) sysW)
    fun y y₁ ↦ y * y₁

/-- The weight system of the extended weight produces `(n, x, y) ↦ w(n, x) W(y)`. -/
theorem cubAM_argWeightSys_gen {d K : ℕ} {Sw : Type u} {Sv : Type w} {R : Type v} [Mul R]
    (sysw : cubAL_StateSys (d + 1) Sw R) (sw : Sw) {w : (Fin (d + 1) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysW : cubAL_StateSys K Sv R) (sW : Sv)
    {W : (Fin K → ℕ) → R} (hW : cubAL_Gen sysW sW W) :
    cubAL_Gen (cubAM_argWeightSys sysw sysW) (sw, sW) (cubAM_argWeight w W) :=
  cubAL_pairSys_gen _ _ _ sw sW (cubAL_projSys_gen _ _ sw hw) (cubAL_projSys_gen _ _ sW hW)

/-- Introducing the arguments as variables does not change the sum (paper, tex 2765-2767): if
every nonzero term `w(n, x) W̃(A(n, x))` with `(n, x) ∈ S` has arguments
`0 ≤ A_t(n, x) ≤ B (n + 1)`, then the sum of `w(n, x) W(y)` over the extended relation equals the
sum of `w(n, x) W̃(A(n, x))` over `S`, where `W(y) = W̃(y)` on `ℕ^K`. -/
theorem cubAM_affSum_argRel {d K : ℕ} {R : Type v} [CommSemiring R] (S : cubAM_AffRel (d + 1))
    (A : Fin K → cubAM_AffForm (d + 1)) (B : ℕ) (w : (Fin (d + 1) → ℕ) → R)
    (Wt : (Fin K → ℤ) → R)
    (hprov : ∀ n x, cubAM_Holds S (Fin.cons n x) →
      w (Fin.cons n x) * Wt (fun t ↦ cubAM_formEval (A t) (Fin.cons n x)) ≠ 0 →
        ∀ t, 0 ≤ cubAM_formEval (A t) (Fin.cons n x) ∧
          cubAM_formEval (A t) (Fin.cons n x) ≤ B * (n + 1)) (n : ℕ) :
    cubAM_affSum (cubAM_argRel S A B) (cubAM_argWeight w fun y ↦ Wt fun t ↦ (y t : ℤ)) n =
      cubAM_affSum S (fun m ↦ w m * Wt fun t ↦ cubAM_formEval (A t) m) n := by
  unfold cubAM_affSum cubAM_fibreSum
  set F : (Fin d → ℕ) → R :=
    fun x ↦ w (Fin.cons n x) * Wt fun t ↦ cubAM_formEval (A t) (Fin.cons n x) with hF
  set T : Set (Fin d → ℕ) := {x | cubAM_Holds S (Fin.cons n x) ∧
    ∀ t, 0 ≤ cubAM_formEval (A t) (Fin.cons n x) ∧
      cubAM_formEval (A t) (Fin.cons n x) ≤ B * (n + 1)} with hT
  have h1 : ∑ᶠ x ∈ {x : Fin d → ℕ | cubAM_Holds S (Fin.cons n x)}, F x = ∑ᶠ x ∈ T, F x := by
    apply finsum_mem_inter_support_eq
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, hT]
    constructor
    · rintro ⟨hS, hF0⟩
      exact ⟨⟨hS, hprov n x hS hF0⟩, hF0⟩
    · rintro ⟨⟨hS, -⟩, hF0⟩
      exact ⟨hS, hF0⟩
  change _ = ∑ᶠ x ∈ {x : Fin d → ℕ | cubAM_Holds S (Fin.cons n x)}, F x
  rw [h1]
  symm
  refine finsum_mem_eq_of_bijOn
    (fun x ↦ Fin.append x fun t ↦ (cubAM_formEval (A t) (Fin.cons n x)).toNat) ⟨?_, ?_, ?_⟩ ?_
  · rintro x ⟨hS, hA⟩
    change cubAM_Holds (cubAM_argRel S A B) (Fin.cons n _)
    rw [cubAM_holds_argRel]
    simp only [Fin.append_left, Fin.append_right]
    refine ⟨hS, fun t ↦ ?_⟩
    rw [Int.toNat_of_nonneg (hA t).1]
    exact ⟨rfl, (hA t).2⟩
  · intro x _ x₁ _ h
    funext i
    have := congrFun h (Fin.castAdd K i)
    simpa [Fin.append_left] using this
  · intro z hz
    change cubAM_Holds (cubAM_argRel S A B) (Fin.cons n z) at hz
    rw [cubAM_holds_argRel] at hz
    refine ⟨fun i ↦ z (Fin.castAdd K i), ⟨hz.1, fun t ↦ ?_⟩, ?_⟩
    · rw [← (hz.2 t).1]
      exact ⟨by positivity, (hz.2 t).2⟩
    · have hy : (fun t ↦ (cubAM_formEval (A t)
          (Fin.cons n fun i ↦ z (Fin.castAdd K i))).toNat) = fun t ↦ z (Fin.natAdd d t) :=
        funext fun t ↦ by rw [← (hz.2 t).1, Int.toNat_natCast]
      change Fin.append (fun i ↦ z (Fin.castAdd K i)) _ = z
      rw [hy]
      exact Fin.append_castAdd_natAdd
  · rintro x ⟨-, hA⟩
    simp only [cubAM_argWeight, cubAM_cons_nxIdx, cubAM_cons_yIdx, Fin.append_left,
      Fin.append_right, hF]
    congr 2
    funext t
    rw [Int.toNat_of_nonneg (hA t).1]

/-- The explicit system for a bounded affine sum of `w(n, x) W̃(A(n, x))`: the bounded affine
summation system of the extended weight and the extended relation. -/
def cubAM_argSys {d K : ℕ} {Sw : Type u} {Sv : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sv] [DecidableEq Sv] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (d + 1) Sw R) (sysW : cubAL_StateSys K Sv R)
    (S : cubAM_AffRel (d + 1)) (A : Fin K → cubAM_AffForm (d + 1)) (B a : ℕ) :
    cubAL_StateSys 1 ((Sw × Sv) × cubAM_RelState (cubAM_argRel S A B) → R) R :=
  cubAM_affSumSys (cubAM_argWeightSys sysw sysW) (cubAM_argRel S A B) a

/-- The initial row vector of `cubAM_argSys`. -/
def cubAM_argInit {d K : ℕ} {Sw : Type u} {Sv : Type w} [DecidableEq Sw] [DecidableEq Sv]
    {R : Type v} [CommSemiring R] (sw : Sw) (sW : Sv) (S : cubAM_AffRel (d + 1))
    (A : Fin K → cubAM_AffForm (d + 1)) (B : ℕ) :
    (Sw × Sv) × cubAM_RelState (cubAM_argRel S A B) → R :=
  cubAM_affSumInit (sw, sW) (cubAM_argRel S A B)

/-- Affine arguments, explicit system: let `sysw` produce `w` on `ℕ^{1+d}`, and `sysW` produce the
restriction to `ℕ^K` of `W̃ : ℤ^K → R`. Let the fibres of the affine relation `S` satisfy
`x_i ≤ C (n + 1)`, let every nonzero term `w(n, x) W̃(A(n, x))` with `(n, x) ∈ S` have arguments
`0 ≤ A_t(n, x) ≤ B (n + 1)`, and let `max(C, B) < 2^a`. Then `cubAM_argSys` produces
`n ↦ ∑_{x : (n, x) ∈ S} w(n, x) W̃(A(n, x))`. -/
theorem cubAM_argSys_gen {d K : ℕ} {Sw : Type u} {Sv : Type w} [Fintype Sw] [DecidableEq Sw]
    [Fintype Sv] [DecidableEq Sv] {R : Type v} [CommSemiring R]
    (sysw : cubAL_StateSys (d + 1) Sw R) (sw : Sw) {w : (Fin (d + 1) → ℕ) → R}
    (hw : cubAL_Gen sysw sw w) (sysW : cubAL_StateSys K Sv R) (sW : Sv) {Wt : (Fin K → ℤ) → R}
    (hW : cubAL_Gen sysW sW fun y ↦ Wt fun t ↦ (y t : ℤ)) (S : cubAM_AffRel (d + 1)) (C : ℕ)
    (hC : ∀ n x, cubAM_Holds S (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1))
    (A : Fin K → cubAM_AffForm (d + 1)) (B : ℕ)
    (hprov : ∀ n x, cubAM_Holds S (Fin.cons n x) →
      w (Fin.cons n x) * Wt (fun t ↦ cubAM_formEval (A t) (Fin.cons n x)) ≠ 0 →
        ∀ t, 0 ≤ cubAM_formEval (A t) (Fin.cons n x) ∧
          cubAM_formEval (A t) (Fin.cons n x) ≤ B * (n + 1))
    (a : ℕ) (ha : max C B < 2 ^ a) :
    cubAL_Gen (cubAM_argSys sysw sysW S A B a) (cubAM_argInit sw sW S A B)
      (cubAL_ofSeq (cubAM_affSum S fun m ↦ w m * Wt fun t ↦ cubAM_formEval (A t) m)) := by
  have h := cubAM_affSum_gen (cubAM_argWeightSys sysw sysW) (sw, sW)
    (cubAM_argWeightSys_gen sysw sw hw sysW sW hW) (cubAM_argRel S A B) (max C B)
    (cubAM_argRel_bound S A C B hC) a ha
  have e : cubAM_affSum (cubAM_argRel S A B) (cubAM_argWeight w fun y ↦ Wt fun t ↦ (y t : ℤ)) =
      cubAM_affSum S (fun m ↦ w m * Wt fun t ↦ cubAM_formEval (A t) m) :=
    funext (cubAM_affSum_argRel S A B w Wt hprov)
  rw [e] at h
  exact h

/-! ### Products of arrays at affine arguments -/

/-- The product `z ↦ ∏_j G_j(z_{j,·})` of arrays `G_j : ℤ^{k_j} → R`, `j < r`, on the packed
argument slots `Fin (∑_j k_j) ≃ Σ_j Fin k_j` (`finSigmaFinEquiv`). -/
def cubAM_prodArg {r : ℕ} {k : Fin r → ℕ} {R : Type v} [CommMonoid R]
    (G : ∀ j, (Fin (k j) → ℤ) → R) : (Fin (∑ j, k j) → ℤ) → R :=
  fun z ↦ ∏ j, G j fun t ↦ z (finSigmaFinEquiv ⟨j, t⟩)

/-- The affine arguments `A_{j,t}` on the packed slots. -/
def cubAM_prodForms {r : ℕ} {k : Fin r → ℕ} {d : ℕ} (A : ∀ j, Fin (k j) → cubAM_AffForm (d + 1)) :
    Fin (∑ j, k j) → cubAM_AffForm (d + 1) :=
  fun s ↦ A (finSigmaFinEquiv.symm s).1 (finSigmaFinEquiv.symm s).2

/-- The packed product at the packed arguments is `∏_j G_j(A_j(m))`. -/
theorem cubAM_prodArg_forms {r : ℕ} {k : Fin r → ℕ} {d : ℕ} {R : Type v} [CommMonoid R]
    (G : ∀ j, (Fin (k j) → ℤ) → R) (A : ∀ j, Fin (k j) → cubAM_AffForm (d + 1))
    (m : Fin (d + 1) → ℕ) :
    cubAM_prodArg G (fun s ↦ cubAM_formEval (cubAM_prodForms A s) m) =
      ∏ j, G j fun t ↦ cubAM_formEval (A j t) m := by
  have key : ∀ p : (Σ j, Fin (k j)),
      cubAM_formEval (A (finSigmaFinEquiv.symm (finSigmaFinEquiv p)).1
        (finSigmaFinEquiv.symm (finSigmaFinEquiv p)).2) m = cubAM_formEval (A p.1 p.2) m :=
    fun p ↦ congrArg (fun q : (Σ j, Fin (k j)) ↦ cubAM_formEval (A q.1 q.2) m)
      (Equiv.symm_apply_apply _ p)
  simp only [cubAM_prodArg, cubAM_prodForms, key]

/-- The product system of systems for the arrays `G_j` on the packed slots: every factor reads
its own coordinates, and the outputs are multiplied (Lemma `mod:lem-kernel-operations`). -/
def cubAM_prodSys {r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u} {R : Type v} [CommMonoid R]
    (sys : ∀ j, cubAL_StateSys (k j) (S j) R) : cubAL_StateSys (∑ j, k j) (∀ j, S j) R :=
  cubAL_combSys (fun j ↦ cubAL_projSys (fun t ↦ finSigmaFinEquiv ⟨j, t⟩) (sys j))
    fun o ↦ ∏ j, o j

/-- The product system produces the restriction to `ℕ^K` of the packed product. -/
theorem cubAM_prodSys_gen {r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u} {R : Type v}
    [CommMonoid R] (sys : ∀ j, cubAL_StateSys (k j) (S j) R) (s : ∀ j, S j)
    (G : ∀ j, (Fin (k j) → ℤ) → R)
    (hG : ∀ j, cubAL_Gen (sys j) (s j) fun y ↦ G j fun t ↦ (y t : ℤ)) :
    cubAL_Gen (cubAM_prodSys sys) s fun y ↦ cubAM_prodArg G fun t ↦ (y t : ℤ) :=
  cubAL_combSys_gen _ _ s _ fun j ↦ cubAL_projSys_gen _ _ (s j) (hG j)

/-- The constant weight `1` on `ℕ^d`, as a one-state system. -/
def cubAM_oneSys (d : ℕ) (R : Type v) [One R] : cubAL_StateSys d Unit R :=
  ⟨fun _ _ ↦ (), fun _ ↦ 1⟩

/-- The one-state system produces the constant weight `1`. -/
theorem cubAM_oneSys_gen (d : ℕ) (R : Type v) [One R] :
    cubAL_Gen (cubAM_oneSys d R) () fun _ ↦ 1 :=
  fun _ _ _ ↦ rfl

/-- The explicit system for `n ↦ ∑_{x : (n, x) ∈ S} ∏_j G_j(A_j(n, x))` (Corollary
`mod:cor-affine-arguments`). -/
def cubAM_prodArgSys {d r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u} [∀ j, Fintype (S j)]
    [∀ j, DecidableEq (S j)] {R : Type v} [CommSemiring R]
    (sys : ∀ j, cubAL_StateSys (k j) (S j) R) (Srel : cubAM_AffRel (d + 1))
    (A : ∀ j, Fin (k j) → cubAM_AffForm (d + 1)) (B a : ℕ) :
    cubAL_StateSys 1
      ((Unit × ∀ j, S j) × cubAM_RelState (cubAM_argRel Srel (cubAM_prodForms A) B) → R) R :=
  cubAM_argSys (cubAM_oneSys (d + 1) R) (cubAM_prodSys sys) Srel (cubAM_prodForms A) B a

/-- The initial row vector of `cubAM_prodArgSys`. -/
def cubAM_prodArgInit {d r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u} [∀ j, DecidableEq (S j)]
    {R : Type v} [CommSemiring R] (s : ∀ j, S j) (Srel : cubAM_AffRel (d + 1))
    (A : ∀ j, Fin (k j) → cubAM_AffForm (d + 1)) (B : ℕ) :
    (Unit × ∀ j, S j) × cubAM_RelState (cubAM_argRel Srel (cubAM_prodForms A) B) → R :=
  cubAM_argInit () s Srel (cubAM_prodForms A) B

/-- Products of automatic arrays at affine arguments, explicit system (paper, Corollary
`mod:cor-affine-arguments`, tex 2756-2772): let `sys j` produce (the restriction to `ℕ^{k_j}` of)
`G_j : ℤ^{k_j} → R`, let the fibres of the affine relation `S` satisfy `x_i ≤ C (n + 1)`, let
every nonzero term `∏_j G_j(A_j(n, x))` with `(n, x) ∈ S` have arguments
`0 ≤ A_{j,t}(n, x) ≤ B (n + 1)`, and let `max(C, B) < 2^a`. Then `cubAM_prodArgSys` produces
`n ↦ ∑_{x : (n, x) ∈ S} ∏_j G_j(A_j(n, x))`. -/
theorem cubAM_prodArgSys_gen {d r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u}
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] {R : Type v} [CommSemiring R]
    (sys : ∀ j, cubAL_StateSys (k j) (S j) R) (s : ∀ j, S j) (G : ∀ j, (Fin (k j) → ℤ) → R)
    (hG : ∀ j, cubAL_Gen (sys j) (s j) fun y ↦ G j fun t ↦ (y t : ℤ))
    (Srel : cubAM_AffRel (d + 1)) (C : ℕ)
    (hC : ∀ n x, cubAM_Holds Srel (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1))
    (A : ∀ j, Fin (k j) → cubAM_AffForm (d + 1)) (B : ℕ)
    (hprov : ∀ n x, cubAM_Holds Srel (Fin.cons n x) →
      ∏ j, G j (fun t ↦ cubAM_formEval (A j t) (Fin.cons n x)) ≠ 0 →
        ∀ j t, 0 ≤ cubAM_formEval (A j t) (Fin.cons n x) ∧
          cubAM_formEval (A j t) (Fin.cons n x) ≤ B * (n + 1))
    (a : ℕ) (ha : max C B < 2 ^ a) :
    cubAL_Gen (cubAM_prodArgSys sys Srel A B a) (cubAM_prodArgInit s Srel A B)
      (cubAL_ofSeq (cubAM_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m)) := by
  have hprov1 : ∀ n x, cubAM_Holds Srel (Fin.cons n x) →
      (1 : R) * cubAM_prodArg G (fun t ↦ cubAM_formEval (cubAM_prodForms A t) (Fin.cons n x))
          ≠ 0 →
        ∀ t, 0 ≤ cubAM_formEval (cubAM_prodForms A t) (Fin.cons n x) ∧
          cubAM_formEval (cubAM_prodForms A t) (Fin.cons n x) ≤ B * (n + 1) := by
    intro n x hS hne t
    rw [one_mul, cubAM_prodArg_forms] at hne
    exact hprov n x hS hne _ _
  have h := cubAM_argSys_gen (cubAM_oneSys (d + 1) R) () (cubAM_oneSys_gen (d + 1) R)
    (cubAM_prodSys sys) s (cubAM_prodSys_gen sys s G hG) Srel C hC (cubAM_prodForms A) B
    hprov1 a ha
  have e : (cubAM_affSum Srel fun m ↦ (1 : R) *
        cubAM_prodArg G fun t ↦ cubAM_formEval (cubAM_prodForms A t) m) =
      cubAM_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m := by
    congr 1
    funext m
    rw [one_mul, cubAM_prodArg_forms]
  rw [← e]
  exact h

/-- The system `cubAM_prodArgSys` has
`|R|^{(∏_j |S_j|) · cubAM_relCard (cubAM_argRel S (cubAM_prodForms A) B)}` states. -/
theorem cubAM_prodArgSys_card {d r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u}
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] {R : Type v} [Fintype R]
    (Srel : cubAM_AffRel (d + 1)) (A : ∀ j, Fin (k j) → cubAM_AffForm (d + 1)) (B : ℕ) :
    Fintype.card ((Unit × ∀ j, S j) × cubAM_RelState (cubAM_argRel Srel (cubAM_prodForms A) B) →
        R) =
      Fintype.card R ^
        ((∏ j, Fintype.card (S j)) * cubAM_relCard (cubAM_argRel Srel (cubAM_prodForms A) B)) := by
  rw [cubAM_affSumSys_card, Fintype.card_prod, Fintype.card_unit, one_mul, Fintype.card_pi]

/-- Products of automatic arrays at affine arguments, explicit system, kernel level: under the
hypotheses of `cubAM_prodArgSys_gen` with a finite output ring, the sum has a finite binary kernel
with at most `|R|^{(∏_j |S_j|) · cubAM_relCard (cubAM_argRel S (cubAM_prodForms A) B)}`
elements. -/
theorem cubAM_prodArgSys_isAuto {d r : ℕ} {k : Fin r → ℕ} {S : Fin r → Type u}
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)] {R : Type v} [CommSemiring R] [Fintype R]
    (sys : ∀ j, cubAL_StateSys (k j) (S j) R) (s : ∀ j, S j) (G : ∀ j, (Fin (k j) → ℤ) → R)
    (hG : ∀ j, cubAL_Gen (sys j) (s j) fun y ↦ G j fun t ↦ (y t : ℤ))
    (Srel : cubAM_AffRel (d + 1)) (C : ℕ)
    (hC : ∀ n x, cubAM_Holds Srel (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1))
    (A : ∀ j, Fin (k j) → cubAM_AffForm (d + 1)) (B : ℕ)
    (hprov : ∀ n x, cubAM_Holds Srel (Fin.cons n x) →
      ∏ j, G j (fun t ↦ cubAM_formEval (A j t) (Fin.cons n x)) ≠ 0 →
        ∀ j t, 0 ≤ cubAM_formEval (A j t) (Fin.cons n x) ∧
          cubAM_formEval (A j t) (Fin.cons n x) ≤ B * (n + 1)) :
    cubAL_IsAuto
        (cubAL_ofSeq (cubAM_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m)) ∧
      (cubAL_kernel (cubAL_ofSeq
          (cubAM_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m))).ncard ≤
        Fintype.card R ^ ((∏ j, Fintype.card (S j)) *
          cubAM_relCard (cubAM_argRel Srel (cubAM_prodForms A) B)) := by
  obtain ⟨a, ha⟩ : ∃ a, max C B < 2 ^ a := ⟨max C B, Nat.lt_two_pow_self⟩
  have h := cubAM_prodArgSys_gen sys s G hG Srel C hC A B hprov a ha
  refine ⟨cubAL_isAuto_of_gen _ _ h, ?_⟩
  have h2 := cubAL_kernel_ncard_le _ _ h
  rwa [Nat.card_eq_fintype_card, cubAM_prodArgSys_card] at h2

/-- Products of automatic arrays at affine arguments, kernel level (paper, Corollary
`mod:cor-affine-arguments`): if the restrictions to `ℕ^{k_j}` of `G_j : ℤ^{k_j} → R` have finite
binary kernels, the fibres of `S` satisfy `x_i ≤ C (n + 1)` and every nonzero term has arguments
`0 ≤ A_{j,t}(n, x) ≤ B (n + 1)`, then `n ↦ ∑_{x : (n, x) ∈ S} ∏_j G_j(A_j(n, x))` has a finite
binary kernel. -/
theorem cubAM_prodArg_isAuto {d r : ℕ} {k : Fin r → ℕ} {R : Type v} [CommSemiring R] [Fintype R]
    (G : ∀ j, (Fin (k j) → ℤ) → R) (hG : ∀ j, cubAL_IsAuto fun y ↦ G j fun t ↦ (y t : ℤ))
    (Srel : cubAM_AffRel (d + 1)) (C : ℕ)
    (hC : ∀ n x, cubAM_Holds Srel (Fin.cons n x) → ∀ i, x i ≤ C * (n + 1))
    (A : ∀ j, Fin (k j) → cubAM_AffForm (d + 1)) (B : ℕ)
    (hprov : ∀ n x, cubAM_Holds Srel (Fin.cons n x) →
      ∏ j, G j (fun t ↦ cubAM_formEval (A j t) (Fin.cons n x)) ≠ 0 →
        ∀ j t, 0 ≤ cubAM_formEval (A j t) (Fin.cons n x) ∧
          cubAM_formEval (A j t) (Fin.cons n x) ≤ B * (n + 1)) :
    cubAL_IsAuto
      (cubAL_ofSeq (cubAM_affSum Srel fun m ↦ ∏ j, G j fun t ↦ cubAM_formEval (A j t) m)) := by
  classical
  have : ∀ j, Fintype (cubAL_kernel fun y ↦ G j fun t ↦ (y t : ℤ)) := fun j ↦ (hG j).fintype
  obtain ⟨a, ha⟩ : ∃ a, max C B < 2 ^ a := ⟨max C B, Nat.lt_two_pow_self⟩
  exact cubAL_isAuto_of_gen _ _
    (cubAM_prodArgSys_gen (fun j ↦ cubAL_kernelSys fun y ↦ G j fun t ↦ (y t : ℤ))
      (fun j ↦ ⟨_, cubAL_self_mem_kernel _⟩) G (fun j ↦ cubAL_kernelSys_gen _ _) Srel C hC A B
      hprov a ha)

end Ising3D
