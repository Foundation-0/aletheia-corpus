import Ising.PaperII.Automata.MarkedSupports.Main
import Ising.PaperII.Automata.GreenFunctions.Main
import Ising.PaperII.Automata.Carries.Main
import Ising.PaperII.Automata.TransitionSystems.Main
import Ising.PaperII.Cubic.Correlations.Main

/-!
# Stage AN: definitions of the normal form of `z P_{T_L}'/P_{T_L}` modulo `2^p`

The proof of Theorem `mod:automaticity` of `manuscript/cubic_ising_ams.tex` (tex l.2785-2973)
rewrites `[zⁿ] z P_{T_L}'/P_{T_L}`, `L = L_n = 2n + 3`, modulo `2^p` as a finite sum of
affine-constrained sums of products of Green coefficients. This file fixes the explicit data of
that normal form. Everything is a definition; the identities are proved in the other `CubAN`
files.

**Variables.** An affine form on `ℕ^{1+s}` (stage AM, `cubAM_AffForm (s + 1)`) is read with the
variable `0` equal to the index `n` and the variables `1, …, s` equal to the auxiliary
nonnegative integers `x`; `cubAN_ev f n x` is its value. Relations are the affine relations
`cubAM_AffRel (s + 1)` of stage AM, built here with the helpers `cubAN_relLt`, `cubAN_relEq`,
the lexicographic comparison `cubAN_relVLt` of two decorated vertices, and finite conjunctions
`cubAN_relAnd`, `cubAN_relFin`.

**Slots.** An edge of the decorated graph `𝒟_L` (stage AK) is a *slot*: a slot type
`cubAN_ST` (a local edge `{α < β}` of the gadget, or a physical edge of direction `j` with a
wrap bit) at a cell `c ∈ {0, …, L-1}³`. The two endpoints of a slot, in increasing vertex
order, have the labels `cubAN_endLab τ b` and the cells `c + δ`, with the shift
`cubAN_endShift τ b` (`δ = e_j` at the upper endpoint of a non-wrapping physical edge,
`δ = (1 - L) e_j` at the lower endpoint of a wrapping one, and `δ = 0` otherwise).

**Green slot sums** (`cubAN_SS`): `s` cell variables, a relation, an integer coefficient, a power
`z^e` and `g` Green entries `G_L((src, α), (dst, β))` whose endpoint cells are affine forms. The
value `cubAN_ssVal T n ∈ ℤ⟦z⟧` is the sum over the fibre of `n`, at `L = 2n + 3`. Products
(`cubAN_ssMul`), lists of such sums (`cubAN_famVal`), and the explicit families
`cubAN_Yfam k` (the marked series `Ỹ_k = ∑_{|D| = k} (-2)^k J_A(D)`) and `cubAN_firstFam` (the
first term of eq. `mod:eq-euler`) are defined here.

**Normal-form terms** (`cubAN_Term`): `d` auxiliary variables, a relation, an integer sign
coefficient, the Euler multiplier (an affine form), and `g` Green arrays `ĝ_{αβ}` (the
coefficient arrays of `Ĝ = cubAK_Ghat`, extended by zero to negative indices, `cubAN_ghat`)
evaluated at affine arguments. `cubAN_eulerTerm T₀ T₁ w` is the term obtained from
`[zⁿ] z (T₀)' T₁` after the choice `w` of windings. `cubAN_terms p` is the full explicit list
and `cubAN_nf p n ∈ ℤ/2^p` the normal form.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- `2n + 3 ≠ 0`. -/
instance cubAN_neZero (n : ℕ) : NeZero (2 * n + 3) := ⟨by omega⟩

/-! ### Affine forms in `(n, x)` -/

/-- The value at `(n, x)` of an affine form on `ℕ^{1+s}` whose variable `0` is `n` and whose
variable `i + 1` is `x i`. -/
def cubAN_ev {s : ℕ} (f : cubAM_AffForm (s + 1)) (n : ℕ) (x : Fin s → ℕ) : ℤ :=
  cubAM_formEval f (Fin.cons n x)

/-- The affine form `c + c_n n + ∑_i c_i x_i` on `ℕ^{1+s}`. -/
def cubAN_form {s : ℕ} (c cn : ℤ) (cx : Fin s → ℤ) : cubAM_AffForm (s + 1) :=
  ⟨c, Fin.cons cn cx⟩

/-- The value of `cubAN_form c cn cx` at a point `m` of `ℕ^{1+s}`. -/
theorem cubAN_formEval_form {s : ℕ} (c cn : ℤ) (cx : Fin s → ℤ) (m : Fin (s + 1) → ℕ) :
    cubAM_formEval (cubAN_form c cn cx) m = c + cn * m 0 + ∑ i, cx i * m i.succ := by
  simp only [cubAM_formEval, cubAN_form, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The value of `cubAN_form c cn cx` at `(n, x)` is `c + c_n n + ∑_i c_i x_i`. -/
theorem cubAN_ev_form {s : ℕ} (c cn : ℤ) (cx : Fin s → ℤ) (n : ℕ) (x : Fin s → ℕ) :
    cubAN_ev (cubAN_form c cn cx) n x = c + cn * n + ∑ i, cx i * x i := by
  rw [cubAN_ev, cubAN_formEval_form]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- The difference `f - g` of two affine forms. -/
def cubAN_fsub {d : ℕ} (f g : cubAM_AffForm d) : cubAM_AffForm d :=
  cubAM_formAdd f (cubAM_formSmul (-1) g)

/-- The value of a difference of forms. -/
@[simp] theorem cubAN_formEval_fsub {d : ℕ} (f g : cubAM_AffForm d) (m : Fin d → ℕ) :
    cubAM_formEval (cubAN_fsub f g) m = cubAM_formEval f m - cubAM_formEval g m := by
  simp only [cubAN_fsub, cubAM_formEval_add, cubAM_formEval_smul]
  ring

/-! ### Relation builders -/

/-- The relation that never holds. -/
def cubAN_relFalse (d : ℕ) : cubAM_AffRel d :=
  .compl (cubAM_relTrue d)

/-- The relation `f < g`, i.e. `g - f - 1 ≥ 0`. -/
def cubAN_relLt {d : ℕ} (f g : cubAM_AffForm d) : cubAM_AffRel d :=
  .nonneg (cubAN_fsub (cubAN_fsub g f) (cubAM_formConst 1))

/-- The relation `f ≤ g`, i.e. `g - f ≥ 0`. -/
def cubAN_relLe {d : ℕ} (f g : cubAM_AffForm d) : cubAM_AffRel d :=
  .nonneg (cubAN_fsub g f)

/-- The relation `f = g`, i.e. `f - g = 0`. -/
def cubAN_relEq {d : ℕ} (f g : cubAM_AffForm d) : cubAM_AffRel d :=
  .eqZero (cubAN_fsub f g)

/-- The conjunction of a list of relations (the true relation for the empty list). -/
def cubAN_relAnd {d : ℕ} : List (cubAM_AffRel d) → cubAM_AffRel d
  | [] => cubAM_relTrue d
  | φ :: l => .inter φ (cubAN_relAnd l)

/-- The conjunction `φ 0 ∧ ⋯ ∧ φ (m-1)` of a finite family of relations. -/
def cubAN_relFin {d m : ℕ} (φ : Fin m → cubAM_AffRel d) : cubAM_AffRel d :=
  cubAN_relAnd ((List.finRange m).map φ)

/-- The strict lexicographic order of the decorated vertices `(c, α)` and `(c', α')` given by
integer cells `c, c'` and labels: `(c₀, c₁, c₂, α) < (c'₀, c'₁, c'₂, α')`. -/
def cubAN_lexLt (c : Fin 3 → ℤ) (α : Fin 18) (c' : Fin 3 → ℤ) (α' : Fin 18) : Prop :=
  c 0 < c' 0 ∨ (c 0 = c' 0 ∧ c 1 < c' 1) ∨ (c 0 = c' 0 ∧ c 1 = c' 1 ∧ c 2 < c' 2) ∨
    (c 0 = c' 0 ∧ c 1 = c' 1 ∧ c 2 = c' 2 ∧ α < α')

/-- The affine relation expressing `cubAN_lexLt` for cells given by affine forms. -/
def cubAN_relVLt {d : ℕ} (c : Fin 3 → cubAM_AffForm d) (α : Fin 18)
    (c' : Fin 3 → cubAM_AffForm d) (α' : Fin 18) : cubAM_AffRel d :=
  .union (cubAN_relLt (c 0) (c' 0))
    (.union (.inter (cubAN_relEq (c 0) (c' 0)) (cubAN_relLt (c 1) (c' 1)))
      (.union (.inter (cubAN_relEq (c 0) (c' 0))
          (.inter (cubAN_relEq (c 1) (c' 1)) (cubAN_relLt (c 2) (c' 2))))
        (if α < α' then
          .inter (cubAN_relEq (c 0) (c' 0))
            (.inter (cubAN_relEq (c 1) (c' 1)) (cubAN_relEq (c 2) (c' 2)))
        else cubAN_relFalse d)))

/-- The affine relation expressing the equality of the decorated vertices `(c, α)` and
`(c', α')` given by affine cell forms and labels. -/
def cubAN_relVEq {d : ℕ} (c : Fin 3 → cubAM_AffForm d) (α : Fin 18)
    (c' : Fin 3 → cubAM_AffForm d) (α' : Fin 18) : cubAM_AffRel d :=
  if α = α' then
    .inter (cubAN_relEq (c 0) (c' 0))
      (.inter (cubAN_relEq (c 1) (c' 1)) (cubAN_relEq (c 2) (c' 2)))
  else cubAN_relFalse d

/-- `cubAN_relFalse` never holds. -/
@[simp] theorem cubAN_holds_relFalse {d : ℕ} (x : Fin d → ℕ) :
    ¬ cubAM_Holds (cubAN_relFalse d) x := by
  simp [cubAN_relFalse, cubAM_Holds]

/-- `cubAN_relLt f g` holds iff `f < g`. -/
@[simp] theorem cubAN_holds_relLt {d : ℕ} (f g : cubAM_AffForm d) (x : Fin d → ℕ) :
    cubAM_Holds (cubAN_relLt f g) x ↔ cubAM_formEval f x < cubAM_formEval g x := by
  simp only [cubAN_relLt, cubAM_Holds, cubAN_formEval_fsub, cubAM_formEval_const]
  omega

/-- `cubAN_relLe f g` holds iff `f ≤ g`. -/
@[simp] theorem cubAN_holds_relLe {d : ℕ} (f g : cubAM_AffForm d) (x : Fin d → ℕ) :
    cubAM_Holds (cubAN_relLe f g) x ↔ cubAM_formEval f x ≤ cubAM_formEval g x := by
  simp only [cubAN_relLe, cubAM_Holds, cubAN_formEval_fsub]
  omega

/-- `cubAN_relEq f g` holds iff `f = g`. -/
@[simp] theorem cubAN_holds_relEq {d : ℕ} (f g : cubAM_AffForm d) (x : Fin d → ℕ) :
    cubAM_Holds (cubAN_relEq f g) x ↔ cubAM_formEval f x = cubAM_formEval g x := by
  simp only [cubAN_relEq, cubAM_Holds, cubAN_formEval_fsub]
  omega

/-- A conjunction of a list holds iff every member holds. -/
@[simp] theorem cubAN_holds_relAnd {d : ℕ} (l : List (cubAM_AffRel d)) (x : Fin d → ℕ) :
    cubAM_Holds (cubAN_relAnd l) x ↔ ∀ φ ∈ l, cubAM_Holds φ x := by
  induction l with
  | nil => simp [cubAN_relAnd]
  | cons φ l ih => simp [cubAN_relAnd, cubAM_Holds, ih]

/-- A finite conjunction holds iff every conjunct holds. -/
@[simp] theorem cubAN_holds_relFin {d m : ℕ} (φ : Fin m → cubAM_AffRel d) (x : Fin d → ℕ) :
    cubAM_Holds (cubAN_relFin φ) x ↔ ∀ a, cubAM_Holds (φ a) x := by
  simp [cubAN_relFin]

/-- `cubAN_relVLt` expresses the lexicographic order of the vertices. -/
theorem cubAN_holds_relVLt {d : ℕ} (c : Fin 3 → cubAM_AffForm d) (α : Fin 18)
    (c' : Fin 3 → cubAM_AffForm d) (α' : Fin 18) (x : Fin d → ℕ) :
    cubAM_Holds (cubAN_relVLt c α c' α') x ↔
      cubAN_lexLt (fun i ↦ cubAM_formEval (c i) x) α (fun i ↦ cubAM_formEval (c' i) x) α' := by
  unfold cubAN_relVLt cubAN_lexLt
  by_cases h : α < α'
  · simp only [h, ↓reduceIte, cubAM_Holds, cubAN_holds_relLt, cubAN_holds_relEq, and_true]
  · simp only [h, ↓reduceIte, cubAM_Holds, cubAN_holds_relLt, cubAN_holds_relEq,
      cubAN_holds_relFalse, and_false, or_false]

/-- `cubAN_relVEq` expresses the equality of the vertices. -/
theorem cubAN_holds_relVEq {d : ℕ} (c : Fin 3 → cubAM_AffForm d) (α : Fin 18)
    (c' : Fin 3 → cubAM_AffForm d) (α' : Fin 18) (x : Fin d → ℕ) :
    cubAM_Holds (cubAN_relVEq c α c' α') x ↔
      (∀ i, cubAM_formEval (c i) x = cubAM_formEval (c' i) x) ∧ α = α' := by
  unfold cubAN_relVEq
  by_cases h : α = α'
  · simp only [h, ↓reduceIte, cubAM_Holds, cubAN_holds_relEq, and_true]
    constructor
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · intro hi
      exact ⟨hi 0, hi 1, hi 2⟩
  · simp only [h, ↓reduceIte, cubAN_holds_relFalse, and_false]

/-! ### Slots of the decorated torus -/

/-- Slot types: a local edge `(α, β)` of the gadget (valid when `α < β` and `{α, β}` is one of
the twenty-one local edges), or a physical edge `(j, w)` of direction `e_{j+1}` with wrap bit
`w` (`w = true` iff the edge leaves the cell `L - 1` in direction `j`). -/
abbrev cubAN_ST : Type := (Fin 18 × Fin 18) ⊕ (Fin 3 × Bool)

/-- Validity of a slot type: a local type must be an increasing local edge of the gadget. -/
def cubAN_stOK : cubAN_ST → Prop
  | .inl q => q.1 < q.2 ∧ s(q.1, q.2) ∈ cubAK_localEdges
  | .inr _ => True

/-- Validity of slot types is decidable. -/
instance cubAN_decStOK : DecidablePred cubAN_stOK := fun τ ↦ by
  cases τ with
  | inl q => exact inferInstanceAs (Decidable (q.1 < q.2 ∧ s(q.1, q.2) ∈ cubAK_localEdges))
  | inr q => exact inferInstanceAs (Decidable True)

/-- Whether a slot type is physical (an intercell edge of weight `z`). -/
def cubAN_isPhys : cubAN_ST → Bool
  | .inl _ => false
  | .inr _ => true

/-- Whether a slot type is a wrapping physical edge (its upper-triangular sign is `-1`). -/
def cubAN_isWrap : cubAN_ST → Bool
  | .inl _ => false
  | .inr q => q.2

/-- The label of endpoint `b` (`0` = the smaller, `1` = the larger endpoint in the vertex order)
of a slot: `α, β` for a local edge `{α < β}`; `a_j, b_j` for a non-wrapping physical edge;
`b_j, a_j` for a wrapping one. -/
def cubAN_endLab : cubAN_ST → Fin 2 → Fin 18
  | .inl q, b => if b = 0 then q.1 else q.2
  | .inr (j, false), b => if b = 0 then cubAK_out j else cubAK_in j
  | .inr (j, true), b => if b = 0 then cubAK_in j else cubAK_out j

/-- The shift `δ_i = c + c_n n` of coordinate `i` of the cell of endpoint `b` of a slot relative
to the slot cell: `e_j` at the larger endpoint of a non-wrapping physical edge, `(1 - L) e_j =
(-2 - 2n) e_j` at the smaller endpoint of a wrapping one, `0` otherwise. Returned as the pair
`(c, c_n)`. -/
def cubAN_endShift : cubAN_ST → Fin 2 → Fin 3 → ℤ × ℤ
  | .inl _, _, _ => (0, 0)
  | .inr (j, false), b, i => if b = 1 ∧ i = j then (1, 0) else (0, 0)
  | .inr (j, true), b, i => if b = 0 ∧ i = j then (-2, -2) else (0, 0)

/-- The coordinate form `x_{(a, i)}` of a configuration of `m` slots: coordinate `i` of the cell
of slot `a` is the variable `finProdFinEquiv (a, i)` of `ℕ^{m·3}`. -/
def cubAN_cX (m : ℕ) (a : Fin m) (i : Fin 3) : cubAM_AffForm (m * 3 + 1) :=
  cubAN_form 0 0 (Pi.single (finProdFinEquiv (a, i)) 1)

/-- The affine form `2n + c`. -/
def cubAN_fN2 {s : ℕ} (c : ℤ) : cubAM_AffForm (s + 1) :=
  cubAN_form c 2 0

/-- Coordinate `i` of the cell of endpoint `b` of slot `a` (of type `τ`) among `m` slots: the
affine form `x_{(a,i)} + δ_i`. -/
def cubAN_cellForm (m : ℕ) (τ : cubAN_ST) (a : Fin m) (b : Fin 2) (i : Fin 3) :
    cubAM_AffForm (m * 3 + 1) :=
  cubAN_form (cubAN_endShift τ b i).1 (cubAN_endShift τ b i).2
    (Pi.single (finProdFinEquiv (a, i)) 1)

/-- The wrap condition of slot `a`: for a physical slot of direction `j`, `x_{(a,j)} = 2n + 2`
(wrapping) or `x_{(a,j)} ≤ 2n + 1` (not wrapping); no condition for a local slot. -/
def cubAN_wrapRel (m : ℕ) : cubAN_ST → Fin m → cubAM_AffRel (m * 3 + 1)
  | .inl _, _ => cubAM_relTrue _
  | .inr (j, false), a => cubAN_relLe (cubAN_cX m a j) (cubAN_fN2 1)
  | .inr (j, true), a => cubAN_relEq (cubAN_cX m a j) (cubAN_fN2 2)

/-- `endpoint (a, b) < endpoint (a', b')` in the vertex order of `𝒟_L`. -/
def cubAN_endLt (m : ℕ) (τ : Fin m → cubAN_ST) (a : Fin m) (b : Fin 2) (a' : Fin m)
    (b' : Fin 2) : cubAM_AffRel (m * 3 + 1) :=
  cubAN_relVLt (cubAN_cellForm m (τ a) a b) (cubAN_endLab (τ a) b)
    (cubAN_cellForm m (τ a') a' b') (cubAN_endLab (τ a') b')

/-- `endpoint (a, b) = endpoint (a', b')`. -/
def cubAN_endEq (m : ℕ) (τ : Fin m → cubAN_ST) (a : Fin m) (b : Fin 2) (a' : Fin m)
    (b' : Fin 2) : cubAM_AffRel (m * 3 + 1) :=
  cubAN_relVEq (cubAN_cellForm m (τ a) a b) (cubAN_endLab (τ a) b)
    (cubAN_cellForm m (τ a') a' b') (cubAN_endLab (τ a') b')

/-- The lexicographic key `(inf, sup)` of slot `a` is smaller than that of slot `a'`. -/
def cubAN_keyLt (m : ℕ) (τ : Fin m → cubAN_ST) (a a' : Fin m) : cubAM_AffRel (m * 3 + 1) :=
  .union (cubAN_endLt m τ a 0 a' 0) (.inter (cubAN_endEq m τ a 0 a' 0) (cubAN_endLt m τ a 1 a' 1))

/-- Slots `a` and `a'` have no common endpoint. -/
def cubAN_disjRel (m : ℕ) (τ : Fin m → cubAN_ST) (a a' : Fin m) : cubAM_AffRel (m * 3 + 1) :=
  cubAN_relFin fun b ↦ cubAN_relFin fun b' ↦ .compl (cubAN_endEq m τ a b a' b')

/-- Slots `a` and `a'` cross: `u < s < v < t` or `s < u < t < v` for `{u < v}`, `{s < t}`. -/
def cubAN_crossRel (m : ℕ) (τ : Fin m → cubAN_ST) (a a' : Fin m) : cubAM_AffRel (m * 3 + 1) :=
  .union
    (.inter (cubAN_endLt m τ a 0 a' 0)
      (.inter (cubAN_endLt m τ a' 0 a 1) (cubAN_endLt m τ a 1 a' 1)))
    (.inter (cubAN_endLt m τ a' 0 a 0)
      (.inter (cubAN_endLt m τ a 0 a' 1) (cubAN_endLt m τ a' 1 a 1)))

/-- The affine validity relation of `m` slots of types `τ` with crossing set `T`: every cell
coordinate is at most `2n + 2 = L - 1`, every physical slot satisfies its wrap condition, and for
`a < a'` the keys increase strictly, the slots are disjoint, and they cross if `{a, a'} ∈ T`. -/
def cubAN_slotRel (m : ℕ) (τ : Fin m → cubAN_ST) (T : Finset (Finset (Fin m))) :
    cubAM_AffRel (m * 3 + 1) :=
  .inter (cubAN_relFin fun a ↦ cubAN_relFin fun i ↦ cubAN_relLe (cubAN_cX m a i) (cubAN_fN2 2))
    (.inter (cubAN_relFin fun a ↦ cubAN_wrapRel m (τ a) a)
      (cubAN_relFin fun a ↦ cubAN_relFin fun a' ↦
        if a < a' then
          .inter (cubAN_keyLt m τ a a')
            (.inter (cubAN_disjRel m τ a a')
              (if ({a, a'} : Finset (Fin m)) ∈ T then cubAN_crossRel m τ a a'
                else cubAM_relTrue _))
        else cubAM_relTrue _))

/-- The static part of the canonical data of Lemma `mod:lem-canonical` with `m` slots: slot
types, the singleton-mark index set `S` and the pair-mark index set `T`. -/
abbrev cubAN_Skel (m : ℕ) : Type := (Fin m → cubAN_ST) × Finset (Fin m) × Finset (Finset (Fin m))

/-- Static validity of a skeleton for mark sets of cardinality `k`: valid slot types,
`T` consists of two-element sets, `|S| + |T| = k`, `S ∪ ⋃ T` covers all slots, and the slots
indexed by `S` are wrapping physical edges (negative upper-triangular sign). -/
def cubAN_skelOK (k m : ℕ) (σ : cubAN_Skel m) : Prop :=
  (∀ a, cubAN_stOK (σ.1 a)) ∧ σ.2.2 ⊆ univ.powersetCard 2 ∧ σ.2.1.card + σ.2.2.card = k ∧
    σ.2.1 ∪ σ.2.2.biUnion id = univ ∧ ∀ a ∈ σ.2.1, cubAN_isWrap (σ.1 a) = true

/-- Static validity of skeletons is decidable. -/
instance cubAN_decSkelOK (k m : ℕ) : DecidablePred (cubAN_skelOK k m) := fun σ ↦ by
  unfold cubAN_skelOK
  infer_instance

/-- The skeletons for mark sets of cardinality `k`: `1 ≤ m ≤ 2k` slots and valid static data. -/
def cubAN_skels (k : ℕ) : Finset (Σ m : ℕ, cubAN_Skel m) :=
  (Icc 1 (2 * k)).sigma fun m ↦ univ.filter (cubAN_skelOK k m)

/-- The slot of position `q` of the paired endpoint list `(inf₀, sup₀, inf₁, sup₁, …)`. -/
def cubAN_posSlot {m : ℕ} (q : Fin (2 * m)) : Fin m :=
  ⟨q / 2, by omega⟩

/-- The end (`0` = inf, `1` = sup) of position `q` of the paired endpoint list. -/
def cubAN_posEnd {m : ℕ} (q : Fin (2 * m)) : Fin 2 :=
  ⟨q % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The label of the endpoint at position `q`. -/
def cubAN_posLab {m : ℕ} (τ : Fin m → cubAN_ST) (q : Fin (2 * m)) : Fin 18 :=
  cubAN_endLab (τ (cubAN_posSlot q)) (cubAN_posEnd q)

/-- The cell forms of the endpoint at position `q`. -/
def cubAN_posCell (m : ℕ) (τ : Fin m → cubAN_ST) (q : Fin (2 * m)) :
    Fin 3 → cubAM_AffForm (m * 3 + 1) :=
  cubAN_cellForm m (τ (cubAN_posSlot q)) (cubAN_posSlot q) (cubAN_posEnd q)

/-! ### Semantics of slots -/

/-- The cell `(x_{(a,0)}, x_{(a,1)}, x_{(a,2)})` of slot `a` in a configuration `x ∈ ℕ^{m·3}`. -/
def cubAN_cells (m : ℕ) (x : Fin (m * 3) → ℕ) (a : Fin m) : Fin 3 → ℕ :=
  fun i ↦ x (finProdFinEquiv (a, i))

/-- Integer coordinate `i` of the cell of endpoint `b` of a slot of type `τ` at the cell `c`:
`c_i + δ_i` (`cubAN_endShift`), with `L = 2n + 3`. -/
def cubAN_endCellZ (n : ℕ) (τ : cubAN_ST) (c : Fin 3 → ℕ) (b : Fin 2) (i : Fin 3) : ℤ :=
  (c i : ℤ) + (cubAN_endShift τ b i).1 + (cubAN_endShift τ b i).2 * n

/-- Endpoint `b` of a slot of type `τ` at the cell `c`, a vertex of `𝒟_L`, `L = 2n + 3`. -/
def cubAN_endVtx (n : ℕ) (τ : cubAN_ST) (c : Fin 3 → ℕ) (b : Fin 2) : cubAK_Vtx (2 * n + 3) :=
  cubAK_cell (2 * n + 3) (fun i ↦ ((cubAN_endCellZ n τ c b i : ℤ) : ZMod (2 * n + 3)))
    (cubAN_endLab τ b)

/-- The edge of `𝒟_L` of a slot of type `τ` at the cell `c`. -/
def cubAN_slotEdge (n : ℕ) (τ : cubAN_ST) (c : Fin 3 → ℕ) : Sym2 (cubAK_Vtx (2 * n + 3)) :=
  s(cubAN_endVtx n τ c 0, cubAN_endVtx n τ c 1)

/-- The wrap condition of a slot at the cell `c`: `c_j = 2n + 2 = L - 1` for a wrapping physical
edge of direction `j`, `c_j ≤ 2n + 1` for a non-wrapping one. -/
def cubAN_wrapOK (n : ℕ) : cubAN_ST → (Fin 3 → ℕ) → Prop
  | .inl _, _ => True
  | .inr (j, false), c => c j ≤ 2 * n + 1
  | .inr (j, true), c => c j = 2 * n + 2

/-- The wrap condition is decidable. -/
instance cubAN_decWrapOK (n : ℕ) (τ : cubAN_ST) : DecidablePred (cubAN_wrapOK n τ) := fun c ↦ by
  rcases τ with q | ⟨j, w⟩
  · exact inferInstanceAs (Decidable True)
  · cases w
    · exact inferInstanceAs (Decidable (c j ≤ 2 * n + 1))
    · exact inferInstanceAs (Decidable (c j = 2 * n + 2))

/-- A valid slot: a valid type, a cell in `{0, …, 2n + 2}³` and the wrap condition. -/
def cubAN_slotOK (n : ℕ) (τ : cubAN_ST) (c : Fin 3 → ℕ) : Prop :=
  cubAN_stOK τ ∧ (∀ i, c i ≤ 2 * n + 2) ∧ cubAN_wrapOK n τ c

/-- Validity of slots is decidable. -/
instance cubAN_decSlotOK (n : ℕ) (τ : cubAN_ST) : DecidablePred (cubAN_slotOK n τ) := fun c ↦ by
  unfold cubAN_slotOK
  infer_instance

/-! ### Green slot sums -/

/-- A Green slot sum: `s` auxiliary variables, a relation in `(n, x)`, an integer coefficient, a
power `z^e`, and `g` Green entries `G_L((src a, lab a).1, (dst a, lab a).2)` whose endpoint
cells are affine forms. -/
structure cubAN_SS where
  /-- The number of auxiliary variables. -/
  s : ℕ
  /-- The validity relation in `(n, x)`. -/
  rel : cubAM_AffRel (s + 1)
  /-- The integer coefficient. -/
  coef : ℤ
  /-- The power of `z`. -/
  e : ℕ
  /-- The number of Green entries. -/
  g : ℕ
  /-- The labels `(α, β)` of the two endpoints of each Green entry. -/
  lab : Fin g → Fin 18 × Fin 18
  /-- The cell of the first endpoint of each Green entry. -/
  src : Fin g → Fin 3 → cubAM_AffForm (s + 1)
  /-- The cell of the second endpoint of each Green entry. -/
  dst : Fin g → Fin 3 → cubAM_AffForm (s + 1)

/-- The torus cell `(f₀, f₁, f₂) mod L`, `L = 2n + 3`, of affine cell forms at `(n, x)`. -/
def cubAN_site (n : ℕ) {s : ℕ} (f : Fin 3 → cubAM_AffForm (s + 1)) (x : Fin s → ℕ) :
    InfraSite (2 * n + 3) :=
  fun i ↦ ((cubAN_ev (f i) n x : ℤ) : ZMod (2 * n + 3))

/-- The summand of a Green slot sum at `(n, x)`:
`coef · z^e · ∏_a G_L((src_a, α_a), (dst_a, β_a))`, `L = 2n + 3`. -/
noncomputable def cubAN_ssTerm (T : cubAN_SS) (n : ℕ) (x : Fin T.s → ℕ) : PowerSeries ℤ :=
  (T.coef : PowerSeries ℤ) * PowerSeries.X ^ T.e *
    ∏ a, cubAK_GL (2 * n + 3) (cubAK_cell _ (cubAN_site n (T.src a) x) (T.lab a).1)
      (cubAK_cell _ (cubAN_site n (T.dst a) x) (T.lab a).2)

/-- The value of a Green slot sum at `n`: the sum of the summands over the fibre
`{x : (n, x) ∈ rel}`. -/
noncomputable def cubAN_ssVal (T : cubAN_SS) (n : ℕ) : PowerSeries ℤ :=
  ∑ᶠ x ∈ {x : Fin T.s → ℕ | cubAM_Holds T.rel (Fin.cons n x)}, cubAN_ssTerm T n x

/-- Well-formedness of a Green slot sum: on the fibre of `n`, every variable is at most
`2n + 2` and every endpoint cell coordinate lies in `{0, …, 2n + 2}` (cell representatives of
the torus of size `L = 2n + 3`). -/
def cubAN_ssWF (T : cubAN_SS) : Prop :=
  ∀ (n : ℕ) (x : Fin T.s → ℕ), cubAM_Holds T.rel (Fin.cons n x) →
    (∀ i, x i ≤ 2 * n + 2) ∧
      ∀ a i, (0 ≤ cubAN_ev (T.src a i) n x ∧ cubAN_ev (T.src a i) n x ≤ 2 * n + 2) ∧
        (0 ≤ cubAN_ev (T.dst a i) n x ∧ cubAN_ev (T.dst a i) n x ≤ 2 * n + 2)

/-- The unit Green slot sum (value `1`). -/
def cubAN_ssOne : cubAN_SS :=
  ⟨0, cubAM_relTrue 1, 1, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩

/-- The Green slot sum with value `z`. -/
def cubAN_ssX : cubAN_SS :=
  ⟨0, cubAM_relTrue 1, 1, 1, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩

/-- An integer multiple of a Green slot sum. -/
def cubAN_ssScale (c : ℤ) (T : cubAN_SS) : cubAN_SS :=
  ⟨T.s, T.rel, c * T.coef, T.e, T.g, T.lab, T.src, T.dst⟩

/-- The embedding of the variables `(n, x₁)` into `(n, x₁, x₂)`. -/
def cubAN_embL (s₁ s₂ : ℕ) : Fin (s₁ + 1) → Fin (s₁ + s₂ + 1) :=
  Fin.cons 0 fun i ↦ (Fin.castAdd s₂ i).succ

/-- The embedding of the variables `(n, x₂)` into `(n, x₁, x₂)`. -/
def cubAN_embR (s₁ s₂ : ℕ) : Fin (s₂ + 1) → Fin (s₁ + s₂ + 1) :=
  Fin.cons 0 fun i ↦ (Fin.natAdd s₁ i).succ

/-- The product of two Green slot sums: the variables are concatenated (`x = Fin.append x₁ x₂`),
the relations are conjoined, the coefficients and powers of `z` multiply, and the Green entries
are concatenated. -/
def cubAN_ssMul (T₁ T₂ : cubAN_SS) : cubAN_SS where
  s := T₁.s + T₂.s
  rel := .inter (cubAM_relComap (cubAN_embL T₁.s T₂.s) T₁.rel)
    (cubAM_relComap (cubAN_embR T₁.s T₂.s) T₂.rel)
  coef := T₁.coef * T₂.coef
  e := T₁.e + T₂.e
  g := T₁.g + T₂.g
  lab := Fin.append T₁.lab T₂.lab
  src := Fin.append (fun a i ↦ cubAM_formComap (cubAN_embL T₁.s T₂.s) (T₁.src a i))
    (fun a i ↦ cubAM_formComap (cubAN_embR T₁.s T₂.s) (T₂.src a i))
  dst := Fin.append (fun a i ↦ cubAM_formComap (cubAN_embL T₁.s T₂.s) (T₁.dst a i))
    (fun a i ↦ cubAM_formComap (cubAN_embR T₁.s T₂.s) (T₂.dst a i))

/-- The value of a list of Green slot sums: the sum of the values. -/
noncomputable def cubAN_famVal (F : List cubAN_SS) (n : ℕ) : PowerSeries ℤ :=
  (F.map fun T ↦ cubAN_ssVal T n).sum

/-- The product of two lists of Green slot sums (all pairwise products). -/
def cubAN_famMul (F₁ F₂ : List cubAN_SS) : List cubAN_SS :=
  F₁.flatMap fun T₁ ↦ F₂.map (cubAN_ssMul T₁)

/-- The product of finitely many lists of Green slot sums. -/
def cubAN_famProd : (ℓ : ℕ) → (Fin ℓ → List cubAN_SS) → List cubAN_SS
  | 0, _ => [cubAN_ssOne]
  | ℓ + 1, F => cubAN_famMul (F 0) (cubAN_famProd ℓ (Fin.tail F))

/-- An integer multiple of a list of Green slot sums. -/
def cubAN_famScale (c : ℤ) (F : List cubAN_SS) : List cubAN_SS :=
  F.map (cubAN_ssScale c)

/-! ### Normal-form terms -/

/-- A normal-form term: `d` auxiliary variables, an affine relation `S(n, x)`, an integer
coefficient, the Euler multiplier (an affine form), and `g` Green arrays with labels `(α, β)`
evaluated at the affine arguments `arg a : Fin 4 → form` (degree in `z`, then the three shifted
spatial indices). -/
structure cubAN_Term where
  /-- The number of auxiliary variables. -/
  d : ℕ
  /-- The affine relation `S(n, x)`. -/
  rel : cubAM_AffRel (d + 1)
  /-- The integer coefficient (a sign times `(-2)^K`). -/
  coef : ℤ
  /-- The Euler multiplier, an affine form. -/
  mult : cubAM_AffForm (d + 1)
  /-- The number of Green factors. -/
  g : ℕ
  /-- The labels `(α, β)` of the Green factors. -/
  lab : Fin g → Fin 18 × Fin 18
  /-- The affine arguments of the Green factors. -/
  arg : Fin g → Fin 4 → cubAM_AffForm (d + 1)

/-- The coefficient array of the ordinary Green matrix `Ĝ_{αβ}` (`cubAK_Ghat`, variables
`(z, X₁, X₂, X₃)`) extended by zero to `ℤ⁴`: `ĝ_{αβ}(y) = [z^{y₀} X^{(y₁,y₂,y₃)}] Ĝ_{αβ}` if all
`y_j ≥ 0`, and `0` otherwise. -/
noncomputable def cubAN_ghat (lab : Fin 18 × Fin 18) (y : Fin 4 → ℤ) : ℤ :=
  if ∀ j, 0 ≤ y j then
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun j ↦ (y j).toNat)
      (cubAK_Ghat lab.1 lab.2)
  else 0

/-- The weight of a normal-form term at `m = (n, x)`:
`coef · mult(m) · ∏_a ĝ_{lab a}(arg_a(m))`. -/
noncomputable def cubAN_termWeight (T : cubAN_Term) (m : Fin (T.d + 1) → ℕ) : ℤ :=
  T.coef * cubAM_formEval T.mult m *
    ∏ a, cubAN_ghat (T.lab a) fun j ↦ cubAM_formEval (T.arg a j) m

/-- The integer value of a normal-form term at `n`: the bounded affine sum
`∑_{x : (n, x) ∈ S} weight(n, x)` (stage AM's `cubAM_affSum`). -/
noncomputable def cubAN_termVal (T : cubAN_Term) (n : ℕ) : ℤ :=
  cubAM_affSum T.rel (cubAN_termWeight T) n

/-- The value of a normal-form term in `ℤ/2^p`: the bounded affine sum of the reduced weights. -/
noncomputable def cubAN_termValMod (p : ℕ) (T : cubAN_Term) (n : ℕ) : ZMod (2 ^ p) :=
  cubAM_affSum T.rel (fun m ↦ ((cubAN_termWeight T m : ℤ) : ZMod (2 ^ p))) n

/-- Bounds of a normal-form term (the hypotheses of the bounded affine summation theorem): on
the fibre of `n` every variable is at most `2(n + 1)`, the Euler multiplier lies in `[0, n]`, and
every Green argument is at most `5(n + 1)`. -/
def cubAN_termWF (T : cubAN_Term) : Prop :=
  ∀ (n : ℕ) (x : Fin T.d → ℕ), cubAM_Holds T.rel (Fin.cons n x) →
    (∀ i, x i ≤ 2 * (n + 1)) ∧
      (0 ≤ cubAM_formEval T.mult (Fin.cons n x) ∧ cubAM_formEval T.mult (Fin.cons n x) ≤ n) ∧
      ∀ a j, cubAM_formEval (T.arg a j) (Fin.cons n x) ≤ 5 * (n + 1)

/-- The value `(t : ℤ) - 1 ∈ {-1, 0, 1}` of a winding digit `t : Fin 3`. -/
def cubAN_wv (t : Fin 3) : ℤ :=
  (t : ℤ) - 1

/-- The degree variable `ν_a` among the variables `(x, ν)` of an Euler term. -/
def cubAN_nuForm (s g : ℕ) (a : Fin g) : cubAM_AffForm (s + g + 1) :=
  cubAN_form 0 0 (Fin.append 0 (Pi.single a 1))

/-- The Euler term of `[zⁿ] z T₀' T₁` for the winding choice `w`. Its variables are the cells
`x` of `T₀ · T₁` followed by one degree `ν_a` per Green entry; its relation is the relation of
`T₀ · T₁` together with `∑_a ν_a + e₀ + e₁ = n`; its multiplier is `e₀ + ∑_{a ∈ T₀} ν_a` (the
Euler derivative of the first factor); the argument of Green entry `a` is
`(ν_a, dst_a - src_a + L (w_a - 1) + ν_a)`, `L = 2n + 3` (periodization and index shift). -/
def cubAN_eulerTerm (T₀ T₁ : cubAN_SS) (w : Fin (T₀.g + T₁.g) → Fin 3 → Fin 3) : cubAN_Term where
  d := (T₀.s + T₁.s) + (T₀.g + T₁.g)
  rel := .inter (cubAM_relComap (cubAN_embL (T₀.s + T₁.s) (T₀.g + T₁.g)) (cubAN_ssMul T₀ T₁).rel)
    (.eqZero (cubAN_form ((T₀.e + T₁.e : ℕ) : ℤ) (-1) (Fin.append 0 1)))
  coef := T₀.coef * T₁.coef
  mult := cubAN_form (T₀.e : ℤ) 0 (Fin.append 0 (Fin.append 1 0))
  g := T₀.g + T₁.g
  lab := (cubAN_ssMul T₀ T₁).lab
  arg := fun a ↦ Fin.cons (cubAN_nuForm (T₀.s + T₁.s) (T₀.g + T₁.g) a) fun i ↦
    cubAM_formAdd
      (cubAM_formAdd
        (cubAN_fsub
          (cubAM_formComap (cubAN_embL (T₀.s + T₁.s) (T₀.g + T₁.g)) ((cubAN_ssMul T₀ T₁).dst a i))
          (cubAM_formComap (cubAN_embL (T₀.s + T₁.s) (T₀.g + T₁.g)) ((cubAN_ssMul T₀ T₁).src a i)))
        (cubAN_form (3 * cubAN_wv (w a i)) (2 * cubAN_wv (w a i)) 0))
      (cubAN_nuForm (T₀.s + T₁.s) (T₀.g + T₁.g) a)

/-- The Euler terms of `[zⁿ] z T₀' T₁`, one per winding choice `w ∈ ({-1,0,1}³)^g`. -/
noncomputable def cubAN_eulerFam (T₀ T₁ : cubAN_SS) : List cubAN_Term :=
  (univ : Finset (Fin (T₀.g + T₁.g) → Fin 3 → Fin 3)).toList.map (cubAN_eulerTerm T₀ T₁)

/-- The Euler terms of `[zⁿ] z F₀' F₁` for two lists of Green slot sums. -/
noncomputable def cubAN_famEuler (F₀ F₁ : List cubAN_SS) : List cubAN_Term :=
  F₀.flatMap fun T₀ ↦ F₁.flatMap fun T₁ ↦ cubAN_eulerFam T₀ T₁

/-! ### The decorated torus `𝒟_L`, `L = 2n + 3` -/

/-- The unsigned matrix `W_L(z)` over `ℤ⟦z⟧`, `L = 2n + 3`. -/
noncomputable def cubAN_W (n : ℕ) :
    Matrix (cubAK_Vtx (2 * n + 3)) (cubAK_Vtx (2 * n + 3)) (PowerSeries ℤ) :=
  cubAK_WL (PowerSeries ℤ) (2 * n + 3) PowerSeries.X

/-- The skew matrix `A_L(z)` over `ℤ⟦z⟧`, `L = 2n + 3` (its inverse is `cubAK_GL (2n + 3)`). -/
noncomputable def cubAN_A (n : ℕ) :
    Matrix (cubAK_Vtx (2 * n + 3)) (cubAK_Vtx (2 * n + 3)) (PowerSeries ℤ) :=
  cubAK_AL (PowerSeries ℤ) (2 * n + 3) PowerSeries.X

/-- The integer matrix `A₁` of `A_L(z) = A₀ + z A₁` (the periodized intercell part). -/
noncomputable def cubAN_A1 (n : ℕ) : Matrix (cubAK_Vtx (2 * n + 3)) (cubAK_Vtx (2 * n + 3)) ℤ :=
  cubAK_pd_per (2 * n + 3) cubAK_A1

/-- The marked series of cardinality `k`: `Ỹ_k = ∑_{D ⊆ 𝓜, |D| = k} (-2)^{|D|} J_A(D)` for the
decorated torus of size `L = 2n + 3` (so `B_p = ∑_{1 ≤ k < p} Ỹ_k`). -/
noncomputable def cubAN_Ytil (n k : ℕ) : PowerSeries ℤ :=
  ∑ D ∈ (cubAJ_markSet (cubAN_W n) (cubAK_eps (2 * n + 3))).powerset.filter
      (fun D ↦ D.card = k),
    (-2) ^ D.card * cubAJ_J (cubAN_A n) D

/-- The first term of eq. `mod:eq-euler` divided by `z`:
`-∑_{{u,v} ∈ 𝓔, u < v} (A₁)_{uv} G_{uv}`. -/
noncomputable def cubAN_first (n : ℕ) : PowerSeries ℤ :=
  -∑ e ∈ cubAI_graph (cubAN_W n),
    PowerSeries.C (cubAN_A1 n e.inf e.sup) * cubAK_GL (2 * n + 3) e.inf e.sup

/-- The Green slot sum of a skeleton `σ = (m, τ, S, T)` (for mark sets of cardinality `k`) and a
perfect matching `π` of the `2m` endpoint positions (a term of the Pfaffian expansion of
`Pf(G_I)`): coefficient `(-2)^k (-1)^m (-1)^{#wraps} (-1)^{cr π}`, power `z^{#physical}`, one
Green entry per pair `{q < q'}` of `π`, between the endpoints at positions `q` and `q'`. -/
noncomputable def cubAN_Yterm (k : ℕ) (σ : Σ m : ℕ, cubAN_Skel m)
    (π : Finset (Sym2 (Fin (2 * σ.1)))) : cubAN_SS where
  s := σ.1 * 3
  rel := cubAN_slotRel σ.1 σ.2.1 σ.2.2.2
  coef := (-2) ^ k * (-1) ^ σ.1 *
    (-1) ^ (univ.filter fun a ↦ cubAN_isWrap (σ.2.1 a) = true).card * (-1) ^ cubAI_cr π
  e := (univ.filter fun a ↦ cubAN_isPhys (σ.2.1 a) = true).card
  g := π.card
  lab := fun q ↦ (cubAN_posLab σ.2.1 (π.equivFin.symm q).1.inf,
    cubAN_posLab σ.2.1 (π.equivFin.symm q).1.sup)
  src := fun q ↦ cubAN_posCell σ.1 σ.2.1 (π.equivFin.symm q).1.inf
  dst := fun q ↦ cubAN_posCell σ.1 σ.2.1 (π.equivFin.symm q).1.sup

/-- The family of Green slot sums of `Ỹ_k`: one per skeleton and perfect matching of the endpoint
positions. -/
noncomputable def cubAN_Yfam (k : ℕ) : List cubAN_SS :=
  (cubAN_skels k).toList.flatMap fun σ ↦
    (evenDetMatchings (Fin (2 * σ.1))).toList.map (cubAN_Yterm k σ)

/-- The Green slot sum of the first term for physical edges of direction `j` and wrap bit `w`:
the single Green entry `G(inf, sup)` with coefficient `-(A₁)_{inf, sup} = -1` (no wrap) or `+1`
(wrap). -/
def cubAN_firstTerm (j : Fin 3) (w : Bool) : cubAN_SS where
  s := 1 * 3
  rel := cubAN_slotRel 1 (fun _ ↦ .inr (j, w)) ∅
  coef := if w then 1 else -1
  e := 0
  g := 1
  lab := fun _ ↦ (cubAN_endLab (.inr (j, w)) 0, cubAN_endLab (.inr (j, w)) 1)
  src := fun _ ↦ cubAN_cellForm 1 (.inr (j, w)) 0 0
  dst := fun _ ↦ cubAN_cellForm 1 (.inr (j, w)) 0 1

/-- The family of Green slot sums of the first term (three directions, two wrap bits). -/
def cubAN_firstFam : List cubAN_SS :=
  (List.finRange 3).flatMap fun j ↦ [cubAN_firstTerm j false, cubAN_firstTerm j true]

/-! ### The normal form -/

/-- The ordered cardinality lists `(k₀, …, k_ℓ)` with `k_i ≥ 1` and `∑ k_i < p`. -/
def cubAN_kset (p ℓ : ℕ) : Finset (Fin (ℓ + 1) → ℕ) :=
  (Fintype.piFinset fun _ ↦ Icc 1 p).filter fun k ↦ ∑ i, k i < p

/-- The normal-form terms of the marked part: for every `ℓ < p` and cardinality list `k`, the
Euler terms of `[zⁿ] z Ỹ_{k₀}' · (-1)^ℓ ∏_{i ≥ 1} Ỹ_{k_i}`. -/
noncomputable def cubAN_markedTerms (p : ℕ) : List cubAN_Term :=
  ((range p).sigma (cubAN_kset p)).toList.flatMap fun c ↦
    cubAN_famEuler (cubAN_Yfam (c.2 0))
      (cubAN_famScale ((-1) ^ c.1) (cubAN_famProd c.1 fun i ↦ cubAN_Yfam (c.2 i.succ)))

/-- All normal-form terms at precision `p`: the first term (`[zⁿ] z · z' · first`) and the
marked part. -/
noncomputable def cubAN_terms (p : ℕ) : List cubAN_Term :=
  cubAN_famEuler [cubAN_ssX] cubAN_firstFam ++ cubAN_markedTerms p

/-- The normal form `∑_{T} ∑_{x : (n, x) ∈ S_T} coef_T · mult_T(n, x) · ∏_a ĝ(arg_a(n, x))` in
`ℤ/2^p`. -/
noncomputable def cubAN_nf (p n : ℕ) : ZMod (2 ^ p) :=
  ((cubAN_terms p).map fun T ↦ cubAN_termValMod p T n).sum

end Ising3D
