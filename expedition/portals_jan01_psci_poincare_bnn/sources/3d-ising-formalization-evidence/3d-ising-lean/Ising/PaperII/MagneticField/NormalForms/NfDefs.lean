import Ising.PaperII.MagneticField.NormalForms.Definitions
import Ising.PaperII.Automata.AffineSums.Main
import Ising.PaperII.Automata.NormalForms.Main

/-!
# Stage ExAM: definitions of the joint normal form of the field logarithmic derivatives

The proof of Theorem `field:local-auto` (b) in
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex l.4087-4089)
rewrites `[v^m q^k] 𝒟P_L/P_L`, `𝒟 ∈ {v∂_v, q∂_q}`, `L = 2m + 5`, modulo `2^p` as a finite sum
of affine-constrained sums of products of rational Green coefficients. This file fixes the
explicit data of that normal form. Everything is a definition.

**Variables.** In the slot layer an affine form on `ℕ^{1+s}` (`cubAM_AffForm (s + 1)`) is read
with the variable `0` equal to the thermal index `n` (the torus has size `L = 2n + 5`) and the
variables `1, …, s` equal to auxiliary nonnegative integers (`cubAN_ev`, as in stage AN). In a
normal-form term (`exAM_Term`) the forms live on `ℕ^{2+d}`: variables `0, 1` are the retained
indices `(m, k)` (thermal and field degree) and the remaining `d` are summed (`exAD_affSum`).

**Slots.** A required edge of the decorated torus is a slot: a slot type `exAM_ST` (a local edge
`{α < β}` of the gadget, a physical edge of direction `j` with a wrap bit, or a field edge) with
six coordinates: a first cell `c` and a second cell `c'`. For a field slot the edge joins the
field stubs of `c <_lex c'`; for the other types `c' = 0` and the edge sits at `c`.

**Master lists.** A factor of the corrected sum requires the edges `F₀ ∪ U ∪ E(D)`; the
skeleton `exAM_Skel m` records, for the `m` distinct required edges in increasing order, which
one is the distinguished edge, which ones are selected by `U`, by a singleton mark, or by a
crossing pair mark (`exAM_mdata` is the same data for an abstract ordered graph).

**Slot sums** (`exAM_SS`): cell variables, a relation, a coefficient in `ℤ/2^p`, powers of `v`
and `q`, and a list of factors (`exAM_Fac`): entries of `A_L⁻¹` (`full`), entries of `B_L⁻¹`
(`loc`) or onsite entries `a_{αβ}(v)` (`site`). `exAM_ssStep` expands the first factor by
equations `field:dense-inverse` and `field:rank-one`; `exAM_ssExpand` expands all factors.

**Terms** (`exAM_Term`): `exAM_exTerm T w` is the term of `[v^m q^k]` of an expanded slot sum
for the winding choice `w`; `exAM_terms p i` is the explicit list of all terms of
`𝒟 = x_i ∂_{x_i}` and `exAM_nf p i` the normal form.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Relation builders for the decorated vertices `(c, α)`, `α : Fin 22` -/

/-- The strict lexicographic order of the decorated vertices `(c, α)` and `(c', α')` given by
integer cells and labels. -/
def exAM_lexLt (c : Fin 3 → ℤ) (α : Fin 22) (c' : Fin 3 → ℤ) (α' : Fin 22) : Prop :=
  c 0 < c' 0 ∨ (c 0 = c' 0 ∧ c 1 < c' 1) ∨ (c 0 = c' 0 ∧ c 1 = c' 1 ∧ c 2 < c' 2) ∨
    (c 0 = c' 0 ∧ c 1 = c' 1 ∧ c 2 = c' 2 ∧ α < α')

/-- The strict lexicographic order of two integer cells. -/
def exAM_cellLt (c c' : Fin 3 → ℤ) : Prop :=
  c 0 < c' 0 ∨ (c 0 = c' 0 ∧ c 1 < c' 1) ∨ (c 0 = c' 0 ∧ c 1 = c' 1 ∧ c 2 < c' 2)

/-- The affine relation expressing `exAM_lexLt` for cells given by affine forms. -/
def exAM_relVLt {d : ℕ} (c : Fin 3 → cubAM_AffForm d) (α : Fin 22)
    (c' : Fin 3 → cubAM_AffForm d) (α' : Fin 22) : cubAM_AffRel d :=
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
def exAM_relVEq {d : ℕ} (c : Fin 3 → cubAM_AffForm d) (α : Fin 22)
    (c' : Fin 3 → cubAM_AffForm d) (α' : Fin 22) : cubAM_AffRel d :=
  if α = α' then
    .inter (cubAN_relEq (c 0) (c' 0))
      (.inter (cubAN_relEq (c 1) (c' 1)) (cubAN_relEq (c 2) (c' 2)))
  else cubAN_relFalse d

/-- The affine relation expressing `exAM_cellLt` for cells given by affine forms. -/
def exAM_relCLt {d : ℕ} (c c' : Fin 3 → cubAM_AffForm d) : cubAM_AffRel d :=
  .union (cubAN_relLt (c 0) (c' 0))
    (.union (.inter (cubAN_relEq (c 0) (c' 0)) (cubAN_relLt (c 1) (c' 1)))
      (.inter (cubAN_relEq (c 0) (c' 0))
        (.inter (cubAN_relEq (c 1) (c' 1)) (cubAN_relLt (c 2) (c' 2)))))

/-! ### Slots of the decorated torus -/

/-- Slot types: a local edge `(α, β)` of the gadget (valid when `α < β` and `{α, β}` is one of
the twenty-six local edges), a physical edge `(j, w)` of direction `e_{j+1}` with wrap bit `w`
(`w = true` iff the edge leaves the cell `L - 1` in direction `j`), or a field edge. -/
abbrev exAM_ST : Type := (Fin 22 × Fin 22) ⊕ ((Fin 3 × Bool) ⊕ Unit)

/-- Validity of a slot type: a local type must be an increasing local edge of the gadget. -/
def exAM_stOK : exAM_ST → Prop
  | .inl q => q.1 < q.2 ∧ s(q.1, q.2) ∈ exAL_localEdges
  | .inr _ => True

/-- Validity of slot types is decidable. -/
instance exAM_decStOK : DecidablePred exAM_stOK := fun τ ↦ by
  cases τ with
  | inl q => exact inferInstanceAs (Decidable (q.1 < q.2 ∧ s(q.1, q.2) ∈ exAL_localEdges))
  | inr q => exact inferInstanceAs (Decidable True)

/-- Whether a slot type is physical (an intercell edge of weight `v`). -/
def exAM_isPhys : exAM_ST → Bool
  | .inr (.inl _) => true
  | _ => false

/-- Whether a slot type is a wrapping physical edge (its upper-triangular sign is `-1`). -/
def exAM_isWrap : exAM_ST → Bool
  | .inr (.inl q) => q.2
  | _ => false

/-- Whether a slot type is a field edge (weight `q`). -/
def exAM_isField : exAM_ST → Bool
  | .inr (.inr _) => true
  | _ => false

/-- The label of endpoint `b` (`0` = the smaller, `1` = the larger endpoint in the vertex order)
of a slot: `α, β` for a local edge `{α < β}`; `a_j, b_j` for a non-wrapping physical edge;
`b_j, a_j` for a wrapping one; the field stub `13` for a field edge. -/
def exAM_endLab : exAM_ST → Fin 2 → Fin 22
  | .inl q, b => if b = 0 then q.1 else q.2
  | .inr (.inl (j, false)), b => if b = 0 then exAL_out j else exAL_in j
  | .inr (.inl (j, true)), b => if b = 0 then exAL_in j else exAL_out j
  | .inr (.inr _), _ => 13

/-- The shift `δ_i = c + c_n n` of coordinate `i` of the cell of endpoint `b` of a non-field
slot relative to the first cell: `e_j` at the larger endpoint of a non-wrapping physical edge,
`(1 - L) e_j = (-4 - 2n) e_j` at the smaller endpoint of a wrapping one, `0` otherwise. Returned
as the pair `(c, c_n)`. -/
def exAM_endShift : exAM_ST → Fin 2 → Fin 3 → ℤ × ℤ
  | .inr (.inl (j, false)), b, i => if b = 1 ∧ i = j then (1, 0) else (0, 0)
  | .inr (.inl (j, true)), b, i => if b = 0 ∧ i = j then (-4, -2) else (0, 0)
  | _, _, _ => (0, 0)

/-- The index of coordinate `i` of the first cell among the six coordinates of a slot. -/
def exAM_c1 (i : Fin 3) : Fin 6 := ⟨i, by omega⟩

/-- The index of coordinate `i` of the second cell among the six coordinates of a slot. -/
def exAM_c2 (i : Fin 3) : Fin 6 := ⟨i + 3, by omega⟩

/-- The coordinate form `x_{(a, c)}` of a configuration of `m` slots: coordinate `c` of slot
`a` is the variable `finProdFinEquiv (a, c)` of `ℕ^{m·6}`. -/
def exAM_cX (m : ℕ) (a : Fin m) (c : Fin 6) : cubAM_AffForm (m * 6 + 1) :=
  cubAN_form 0 0 (Pi.single (finProdFinEquiv (a, c)) 1)

/-- Coordinate `i` of the cell of endpoint `b` of slot `a` (of type `τ`) among `m` slots: the
second cell for the larger endpoint of a field slot, and `x_{(a, i)} + δ_i` otherwise. -/
def exAM_cellForm (m : ℕ) (τ : exAM_ST) (a : Fin m) (b : Fin 2) (i : Fin 3) :
    cubAM_AffForm (m * 6 + 1) :=
  if exAM_isField τ = true ∧ b = 1 then exAM_cX m a (exAM_c2 i)
  else cubAN_form (exAM_endShift τ b i).1 (exAM_endShift τ b i).2
    (Pi.single (finProdFinEquiv (a, exAM_c1 i)) 1)

/-- The second cell of slot `a` is zero (padding of the non-field slots). -/
def exAM_padRel (m : ℕ) (a : Fin m) : cubAM_AffRel (m * 6 + 1) :=
  cubAN_relFin fun i : Fin 3 ↦ cubAN_relEq (exAM_cX m a (exAM_c2 i)) (cubAM_formConst 0)

/-- The type condition of slot `a`: for a physical slot of direction `j`, `x_{(a,j)} = 2n + 4`
(wrapping) or `x_{(a,j)} ≤ 2n + 3` (not wrapping), and zero second cell; zero second cell for a
local slot; for a field slot the first cell precedes the second cell lexicographically. -/
def exAM_typeRel (m : ℕ) : exAM_ST → Fin m → cubAM_AffRel (m * 6 + 1)
  | .inl _, a => exAM_padRel m a
  | .inr (.inl (j, false)), a =>
    .inter (cubAN_relLe (exAM_cX m a (exAM_c1 j)) (cubAN_fN2 3)) (exAM_padRel m a)
  | .inr (.inl (j, true)), a =>
    .inter (cubAN_relEq (exAM_cX m a (exAM_c1 j)) (cubAN_fN2 4)) (exAM_padRel m a)
  | .inr (.inr _), a =>
    exAM_relCLt (fun i ↦ exAM_cX m a (exAM_c1 i)) (fun i ↦ exAM_cX m a (exAM_c2 i))

/-- `endpoint (a, b) < endpoint (a', b')` in the vertex order of the decorated torus. -/
def exAM_endLt (m : ℕ) (τ : Fin m → exAM_ST) (a : Fin m) (b : Fin 2) (a' : Fin m)
    (b' : Fin 2) : cubAM_AffRel (m * 6 + 1) :=
  exAM_relVLt (exAM_cellForm m (τ a) a b) (exAM_endLab (τ a) b)
    (exAM_cellForm m (τ a') a' b') (exAM_endLab (τ a') b')

/-- `endpoint (a, b) = endpoint (a', b')`. -/
def exAM_endEq (m : ℕ) (τ : Fin m → exAM_ST) (a : Fin m) (b : Fin 2) (a' : Fin m)
    (b' : Fin 2) : cubAM_AffRel (m * 6 + 1) :=
  exAM_relVEq (exAM_cellForm m (τ a) a b) (exAM_endLab (τ a) b)
    (exAM_cellForm m (τ a') a' b') (exAM_endLab (τ a') b')

/-- The lexicographic key `(inf, sup)` of slot `a` is smaller than that of slot `a'`. -/
def exAM_keyLt (m : ℕ) (τ : Fin m → exAM_ST) (a a' : Fin m) : cubAM_AffRel (m * 6 + 1) :=
  .union (exAM_endLt m τ a 0 a' 0) (.inter (exAM_endEq m τ a 0 a' 0) (exAM_endLt m τ a 1 a' 1))

/-- Slots `a` and `a'` have no common endpoint. -/
def exAM_disjRel (m : ℕ) (τ : Fin m → exAM_ST) (a a' : Fin m) : cubAM_AffRel (m * 6 + 1) :=
  cubAN_relFin fun b ↦ cubAN_relFin fun b' ↦ .compl (exAM_endEq m τ a b a' b')

/-- Slots `a` and `a'` cross: `u < s < v < t` or `s < u < t < v` for `{u < v}`, `{s < t}`. -/
def exAM_crossRel (m : ℕ) (τ : Fin m → exAM_ST) (a a' : Fin m) : cubAM_AffRel (m * 6 + 1) :=
  .union
    (.inter (exAM_endLt m τ a 0 a' 0)
      (.inter (exAM_endLt m τ a' 0 a 1) (exAM_endLt m τ a 1 a' 1)))
    (.inter (exAM_endLt m τ a' 0 a 0)
      (.inter (exAM_endLt m τ a 0 a' 1) (exAM_endLt m τ a' 1 a 1)))

/-- The affine validity relation of `m` slots of types `τ` with crossing set `T`: every
coordinate is at most `2n + 4 = L - 1`, every slot satisfies its type condition, and for
`a < a'` the keys increase strictly, the slots are disjoint, and they cross if `{a, a'} ∈ T`. -/
def exAM_slotRel (m : ℕ) (τ : Fin m → exAM_ST) (T : Finset (Finset (Fin m))) :
    cubAM_AffRel (m * 6 + 1) :=
  .inter (cubAN_relFin fun a ↦ cubAN_relFin fun c ↦ cubAN_relLe (exAM_cX m a c) (cubAN_fN2 4))
    (.inter (cubAN_relFin fun a ↦ exAM_typeRel m (τ a) a)
      (cubAN_relFin fun a ↦ cubAN_relFin fun a' ↦
        if a < a' then
          .inter (exAM_keyLt m τ a a')
            (.inter (exAM_disjRel m τ a a')
              (if ({a, a'} : Finset (Fin m)) ∈ T then exAM_crossRel m τ a a'
                else cubAM_relTrue _))
        else cubAM_relTrue _))

/-! ### Semantics of slots -/

/-- The six coordinates of slot `a` in a configuration `x ∈ ℕ^{m·6}`. -/
def exAM_cells (m : ℕ) (x : Fin (m * 6) → ℕ) (a : Fin m) : Fin 6 → ℕ :=
  fun c ↦ x (finProdFinEquiv (a, c))

/-- Integer coordinate `i` of the cell of endpoint `b` of a slot of type `τ` with coordinates
`c`: the second cell for the larger endpoint of a field slot, and `c_i + δ_i`
(`exAM_endShift`, `L = 2n + 5`) otherwise. -/
def exAM_endCellZ (n : ℕ) (τ : exAM_ST) (c : Fin 6 → ℕ) (b : Fin 2) (i : Fin 3) : ℤ :=
  if exAM_isField τ = true ∧ b = 1 then (c (exAM_c2 i) : ℤ)
  else (c (exAM_c1 i) : ℤ) + (exAM_endShift τ b i).1 + (exAM_endShift τ b i).2 * n

/-- Endpoint `b` of a slot of type `τ` with coordinates `c`, a vertex of the decorated torus of
size `L = 2n + 5`. -/
def exAM_endVtx (n : ℕ) (τ : exAM_ST) (c : Fin 6 → ℕ) (b : Fin 2) : exAL_Vtx (2 * n + 5) :=
  exAL_cell (2 * n + 5) (fun i ↦ ((exAM_endCellZ n τ c b i : ℤ) : ZMod (2 * n + 5)))
    (exAM_endLab τ b)

/-- The edge of the decorated torus of a slot of type `τ` with coordinates `c`. -/
def exAM_slotEdge (n : ℕ) (τ : exAM_ST) (c : Fin 6 → ℕ) : Sym2 (exAL_Vtx (2 * n + 5)) :=
  s(exAM_endVtx n τ c 0, exAM_endVtx n τ c 1)

/-- The type condition of a slot with coordinates `c`: zero second cell for a local slot;
`c_j = 2n + 4 = L - 1` (wrapping) or `c_j ≤ 2n + 3` (not wrapping) and zero second cell for a
physical slot of direction `j`; first cell before second cell for a field slot. -/
def exAM_typeOK (n : ℕ) : exAM_ST → (Fin 6 → ℕ) → Prop
  | .inl _, c => ∀ i, c (exAM_c2 i) = 0
  | .inr (.inl (j, false)), c => c (exAM_c1 j) ≤ 2 * n + 3 ∧ ∀ i, c (exAM_c2 i) = 0
  | .inr (.inl (j, true)), c => c (exAM_c1 j) = 2 * n + 4 ∧ ∀ i, c (exAM_c2 i) = 0
  | .inr (.inr _), c =>
    exAM_cellLt (fun i ↦ (c (exAM_c1 i) : ℤ)) (fun i ↦ (c (exAM_c2 i) : ℤ))

/-- A valid slot: a valid type, coordinates in `{0, …, 2n + 4}` and the type condition. -/
def exAM_slotOK (n : ℕ) (τ : exAM_ST) (c : Fin 6 → ℕ) : Prop :=
  exAM_stOK τ ∧ (∀ i, c i ≤ 2 * n + 4) ∧ exAM_typeOK n τ c

/-! ### Master lists -/

/-- The static part of a master list with `m` slots: slot types, the index of the distinguished
edge (if any), the indices `U` of the selected field edges, the singleton-mark index set `S`
and the pair-mark index set `T`. -/
abbrev exAM_Skel (m : ℕ) : Type :=
  (Fin m → exAM_ST) × Option (Fin m) × Finset (Fin m) × Finset (Fin m) × Finset (Finset (Fin m))

/-- The condition on the distinguished index: absent for `o = none`; present, on a physical
slot for `o = some 0` (the derivative `v∂_v`) and on a field slot for `o = some 1` (`q∂_q`). -/
def exAM_distOK (o : Option (Fin 2)) {m : ℕ} (τ : Fin m → exAM_ST) (i₀ : Option (Fin m)) :
    Prop :=
  match o, i₀ with
  | none, none => True
  | some i, some a => if i = 0 then exAM_isPhys (τ a) = true else exAM_isField (τ a) = true
  | _, _ => False

/-- The condition on the distinguished index is decidable. -/
instance exAM_decDistOK (o : Option (Fin 2)) {m : ℕ} (τ : Fin m → exAM_ST)
    (i₀ : Option (Fin m)) : Decidable (exAM_distOK o τ i₀) := by
  unfold exAM_distOK
  cases o <;> cases i₀ <;> infer_instance

/-- Static validity of a skeleton of weight `w`: valid slot types; `T` consists of two-element
sets; `⌈|U|/2⌉ + |S| + |T| = w`; the distinguished index, `U`, `S` and `⋃ T` cover all slots;
the slots indexed by `S` are wrapping physical edges (negative upper-triangular sign); the
slots indexed by `U` are field edges; and the condition on the distinguished index. -/
def exAM_skelOK (o : Option (Fin 2)) (w m : ℕ) (σ : exAM_Skel m) : Prop :=
  (∀ a, exAM_stOK (σ.1 a)) ∧ σ.2.2.2.2 ⊆ univ.powersetCard 2 ∧
    (σ.2.2.1.card + 1) / 2 + σ.2.2.2.1.card + σ.2.2.2.2.card = w ∧
    σ.2.1.toFinset ∪ σ.2.2.1 ∪ σ.2.2.2.1 ∪ σ.2.2.2.2.biUnion id = univ ∧
    (∀ a ∈ σ.2.2.2.1, exAM_isWrap (σ.1 a) = true) ∧
    (∀ a ∈ σ.2.2.1, exAM_isField (σ.1 a) = true) ∧ exAM_distOK o σ.1 σ.2.1

/-- Static validity of skeletons is decidable. -/
instance exAM_decSkelOK (o : Option (Fin 2)) (w m : ℕ) : DecidablePred (exAM_skelOK o w m) :=
  fun σ ↦ by
    unfold exAM_skelOK
    infer_instance

/-- The skeletons of weight `w`: at most `2w + 1` slots and valid static data. -/
def exAM_skels (o : Option (Fin 2)) (w : ℕ) : Finset (Σ m : ℕ, exAM_Skel m) :=
  (range (2 * w + 2)).sigma fun m ↦ univ.filter (exAM_skelOK o w m)

section Master

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The condition on the distinguished edge of a master list of an abstract ordered graph: no
distinguished index when no set is given, and a distinguished index whose edge lies in the
given set otherwise. -/
def exAM_mdistOK (A : Option (Finset (Sym2 V))) {m : ℕ} (e : Fin m → Sym2 V)
    (i₀ : Option (Fin m)) : Prop :=
  match A, i₀ with
  | none, none => True
  | some A', some a => e a ∈ A'
  | _, _ => False

/-- The condition on the distinguished edge is decidable. -/
instance exAM_decMdistOK (A : Option (Finset (Sym2 V))) {m : ℕ} (e : Fin m → Sym2 V)
    (i₀ : Option (Fin m)) : Decidable (exAM_mdistOK A e i₀) := by
  unfold exAM_mdistOK
  cases A <;> cases i₀ <;> infer_instance

open Classical in
/-- The master lists with `m` slots and weight `w` of an abstract graph with edge set `E`, signs
`ε`, optional set `A` of distinguished edges and set `B` of selectable edges: a strictly
increasing (in the lexicographic order of the keys) list `e` of `m` edges of `E` forming a
matching, the index of the distinguished edge, index sets `U`, `S` and a set `T` of two-element
index sets, with `⌈|U|/2⌉ + |S| + |T| = w`, the covering condition, the edges indexed by `U`
in `B`, negative signs on `S` and crossings on `T`. -/
noncomputable def exAM_mdata (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) (A : Option (Finset (Sym2 V)))
    (B : Finset (Sym2 V)) (w m : ℕ) :
    Finset ((Fin m → Sym2 V) × Option (Fin m) × Finset (Fin m) × Finset (Fin m) ×
      Finset (Finset (Fin m))) :=
  univ.filter fun x ↦
    (∀ i j : Fin m, i < j → cubAJ_key (x.1 i) < cubAJ_key (x.1 j)) ∧ (∀ i, x.1 i ∈ E) ∧
    cubAJ_IsMatching (univ.image x.1) ∧ x.2.2.2.2 ⊆ univ.powersetCard 2 ∧
    (x.2.2.1.card + 1) / 2 + x.2.2.2.1.card + x.2.2.2.2.card = w ∧
    x.2.1.toFinset ∪ x.2.2.1 ∪ x.2.2.2.1 ∪ x.2.2.2.2.biUnion id = univ ∧
    (∀ i ∈ x.2.2.2.1, ε (x.1 i).inf (x.1 i).sup = -1) ∧
    (∀ t ∈ x.2.2.2.2, ∀ i ∈ t, ∀ j ∈ t, i < j → cubAI_cross (x.1 i) (x.1 j)) ∧
    (∀ i ∈ x.2.2.1, x.1 i ∈ B) ∧ exAM_mdistOK A x.1 x.2.1

end Master

/-! ### Slot sums -/

/-- The kinds of factors of a slot sum: an entry of `A_L⁻¹` (`full`), an entry of `B_L⁻¹`
(`loc`), or an entry of the onsite matrix `a(v)` (`site`). -/
inductive exAM_FK : Type
  /-- An entry of the dense inverse `A_L⁻¹`. -/
  | full
  /-- An entry of the local inverse `B_L⁻¹`. -/
  | loc
  /-- An entry of the onsite matrix `a(v)`. -/
  | site
  deriving DecidableEq

/-- A factor of a slot sum in `s` auxiliary variables: its kind, the labels `(α, β)` of its two
endpoints and the affine cell forms of the two endpoints (unused for the kind `site`). -/
structure exAM_Fac (s : ℕ) where
  /-- The kind of the factor. -/
  kind : exAM_FK
  /-- The labels `(α, β)` of the two endpoints. -/
  lab : Fin 22 × Fin 22
  /-- The cell of the first endpoint. -/
  src : Fin 3 → cubAM_AffForm (s + 1)
  /-- The cell of the second endpoint. -/
  dst : Fin 3 → cubAM_AffForm (s + 1)

/-- Change of variables of a factor. -/
def exAM_facComap {s s' : ℕ} (π : Fin (s + 1) → Fin (s' + 1)) (φ : exAM_Fac s) :
    exAM_Fac s' :=
  ⟨φ.kind, φ.lab, fun i ↦ cubAM_formComap π (φ.src i), fun i ↦ cubAM_formComap π (φ.dst i)⟩

/-- The torus cell `(f₀, f₁, f₂) mod L`, `L = 2n + 5`, of affine cell forms at `(n, x)`. -/
def exAM_site (n : ℕ) {s : ℕ} (f : Fin 3 → cubAM_AffForm (s + 1)) (x : Fin s → ℕ) :
    InfraSite (2 * n + 5) :=
  fun i ↦ ((cubAN_ev (f i) n x : ℤ) : ZMod (2 * n + 5))

/-- The value of a factor at `(n, x)` in `R_p⟦v, q⟧`, `L = 2n + 5`: the entry of `A_L⁻¹`, of
`B_L⁻¹`, or of `a(v)`. -/
noncomputable def exAM_facVal (p n : ℕ) {s : ℕ} (φ : exAM_Fac s) (x : Fin s → ℕ) : exAM_Sp p :=
  match φ.kind with
  | .full => (exAL_Ap p (2 * n + 5))⁻¹ (exAL_cell _ (exAM_site n φ.src x) φ.lab.1)
      (exAL_cell _ (exAM_site n φ.dst x) φ.lab.2)
  | .loc => (exAM_BLp p (2 * n + 5))⁻¹ (exAL_cell _ (exAM_site n φ.src x) φ.lab.1)
      (exAL_cell _ (exAM_site n φ.dst x) φ.lab.2)
  | .site => exAM_ap p φ.lab.1 φ.lab.2

/-- A slot sum at precision `p`: `s` auxiliary variables, a relation in `(n, x)`, a coefficient
in `ℤ/2^p`, powers `v^{pv} q^{pq}`, and a list of factors. -/
structure exAM_SS (p : ℕ) where
  /-- The number of auxiliary variables. -/
  s : ℕ
  /-- The validity relation in `(n, x)`. -/
  rel : cubAM_AffRel (s + 1)
  /-- The coefficient in `ℤ/2^p`. -/
  coef : ZMod (2 ^ p)
  /-- The power of `v`. -/
  pv : ℕ
  /-- The power of `q`. -/
  pq : ℕ
  /-- The factors. -/
  fac : List (exAM_Fac s)

/-- The summand of a slot sum at `(n, x)`: `coef · v^{pv} q^{pq} · ∏ factors`. -/
noncomputable def exAM_ssTerm {p : ℕ} (T : exAM_SS p) (n : ℕ) (x : Fin T.s → ℕ) : exAM_Sp p :=
  MvPowerSeries.C T.coef * MvPowerSeries.X 0 ^ T.pv * MvPowerSeries.X 1 ^ T.pq *
    (T.fac.map fun φ ↦ exAM_facVal p n φ x).prod

/-- The value of a slot sum at `n`: the sum of the summands over the fibre
`{x : (n, x) ∈ rel}`, on the torus of size `L = 2n + 5`. -/
noncomputable def exAM_ssVal {p : ℕ} (T : exAM_SS p) (n : ℕ) : exAM_Sp p :=
  ∑ᶠ x ∈ {x : Fin T.s → ℕ | cubAM_Holds T.rel (Fin.cons n x)}, exAM_ssTerm T n x

/-- Well-formedness of a slot sum: on the fibre of `n`, every variable is at most `2n + 4` and
every endpoint cell coordinate lies in `{0, …, 2n + 4}` (cell representatives of the torus of
size `L = 2n + 5`). -/
def exAM_ssWF {p : ℕ} (T : exAM_SS p) : Prop :=
  ∀ (n : ℕ) (x : Fin T.s → ℕ), cubAM_Holds T.rel (Fin.cons n x) →
    (∀ i, x i ≤ 2 * n + 4) ∧
      ∀ φ ∈ T.fac, ∀ i, (0 ≤ cubAN_ev (φ.src i) n x ∧ cubAN_ev (φ.src i) n x ≤ 2 * n + 4) ∧
        (0 ≤ cubAN_ev (φ.dst i) n x ∧ cubAN_ev (φ.dst i) n x ≤ 2 * n + 4)

/-- The unit slot sum (value `1`). -/
def exAM_ssOne (p : ℕ) : exAM_SS p :=
  ⟨0, cubAM_relTrue 1, 1, 0, 0, []⟩

/-- A scalar multiple of a slot sum. -/
def exAM_ssScale {p : ℕ} (c : ZMod (2 ^ p)) (T : exAM_SS p) : exAM_SS p :=
  ⟨T.s, T.rel, c * T.coef, T.pv, T.pq, T.fac⟩

/-- The product of two slot sums: the variables are concatenated (`x = Fin.append x₁ x₂`), the
relations are conjoined, the coefficients and powers multiply, and the factors are
concatenated. -/
def exAM_ssMul {p : ℕ} (T₁ T₂ : exAM_SS p) : exAM_SS p where
  s := T₁.s + T₂.s
  rel := .inter (cubAM_relComap (cubAN_embL T₁.s T₂.s) T₁.rel)
    (cubAM_relComap (cubAN_embR T₁.s T₂.s) T₂.rel)
  coef := T₁.coef * T₂.coef
  pv := T₁.pv + T₂.pv
  pq := T₁.pq + T₂.pq
  fac := T₁.fac.map (exAM_facComap (cubAN_embL T₁.s T₂.s)) ++
    T₂.fac.map (exAM_facComap (cubAN_embR T₁.s T₂.s))

/-- The value of a list of slot sums: the sum of the values. -/
noncomputable def exAM_famVal {p : ℕ} (F : List (exAM_SS p)) (n : ℕ) : exAM_Sp p :=
  (F.map fun T ↦ exAM_ssVal T n).sum

/-- The product of two lists of slot sums (all pairwise products). -/
def exAM_famMul {p : ℕ} (F₁ F₂ : List (exAM_SS p)) : List (exAM_SS p) :=
  F₁.flatMap fun T₁ ↦ F₂.map (exAM_ssMul T₁)

/-- The product of finitely many lists of slot sums. -/
def exAM_famProd {p : ℕ} : (ℓ : ℕ) → (Fin ℓ → List (exAM_SS p)) → List (exAM_SS p)
  | 0, _ => [exAM_ssOne p]
  | ℓ + 1, F => exAM_famMul (F 0) (exAM_famProd ℓ (Fin.tail F))

/-- A scalar multiple of a list of slot sums. -/
def exAM_famScale {p : ℕ} (c : ZMod (2 ^ p)) (F : List (exAM_SS p)) : List (exAM_SS p) :=
  F.map (exAM_ssScale c)

/-! ### Expansion of the entries of `A_L⁻¹` -/

/-- The zero cell (three zero forms). -/
def exAM_zeroCell (s : ℕ) : Fin 3 → cubAM_AffForm (s + 1) :=
  fun _ ↦ cubAM_formConst 0

/-- Coordinate `c` of insertion `j` among the variables `(x, z)`, `x ∈ ℕ^s`, `z ∈ ℕ^{a·6}`:
the coordinates `exAM_c1` are the row cell and `exAM_c2` the column cell of the insertion of
`𝖫`. -/
def exAM_insX (s a : ℕ) (j : Fin a) (c : Fin 6) : cubAM_AffForm (s + a * 6 + 1) :=
  cubAN_form 0 0 (Fin.append 0 (Pi.single (finProdFinEquiv (j, c)) 1))

/-- The row endpoint (cell forms and label) of link `j` of the chain replacing the factor `φ`
with `a` insertions: the first endpoint of `φ` for `j = 0`, and the field stub of the column
cell of insertion `j - 1` otherwise. -/
def exAM_linkSrc {s : ℕ} (φ : exAM_Fac s) (a : ℕ) (j : Fin (a + 1)) :
    (Fin 3 → cubAM_AffForm (s + a * 6 + 1)) × Fin 22 :=
  if h : (j : ℕ) = 0 then
    (fun i ↦ cubAM_formComap (cubAN_embL s (a * 6)) (φ.src i), φ.lab.1)
  else (fun i ↦ exAM_insX s a ⟨j - 1, by have := j.2; omega⟩ (exAM_c2 i), 13)

/-- The column endpoint (cell forms and label) of link `j` of the chain replacing the factor
`φ` with `a` insertions: the second endpoint of `φ` for `j = a`, and the field stub of the row
cell of insertion `j` otherwise. -/
def exAM_linkDst {s : ℕ} (φ : exAM_Fac s) (a : ℕ) (j : Fin (a + 1)) :
    (Fin 3 → cubAM_AffForm (s + a * 6 + 1)) × Fin 22 :=
  if h : (j : ℕ) = a then
    (fun i ↦ cubAM_formComap (cubAN_embL s (a * 6)) (φ.dst i), φ.lab.2)
  else (fun i ↦ exAM_insX s a ⟨j, by have := j.2; omega⟩ (exAM_c1 i), 13)

/-- The factors of link `j`: the entry of `B_L⁻¹` between its endpoints, or, for `j ∈ c`, the
two onsite factors `a_{αs}(v)`, `a_{sβ}(v)` of the rank-one term (`s = 13`). -/
def exAM_linkFacs {s : ℕ} (φ : exAM_Fac s) (a : ℕ) (c : Finset (Fin (a + 1)))
    (j : Fin (a + 1)) : List (exAM_Fac (s + a * 6)) :=
  if j ∈ c then
    [⟨.site, ((exAM_linkSrc φ a j).2, 13), exAM_zeroCell _, exAM_zeroCell _⟩,
      ⟨.site, (13, (exAM_linkDst φ a j).2), exAM_zeroCell _, exAM_zeroCell _⟩]
  else
    [⟨.loc, ((exAM_linkSrc φ a j).2, (exAM_linkDst φ a j).2), (exAM_linkSrc φ a j).1,
      (exAM_linkDst φ a j).1⟩]

/-- The relation of `a` insertions: every coordinate is at most `2n + 4`, and in each insertion
the column cell precedes the row cell lexicographically. -/
def exAM_insRel (s a : ℕ) : cubAM_AffRel (s + a * 6 + 1) :=
  .inter
    (cubAN_relFin fun j : Fin a ↦ cubAN_relFin fun c : Fin 6 ↦
      cubAN_relLe (exAM_insX s a j c) (cubAN_fN2 4))
    (cubAN_relFin fun j : Fin a ↦
      exAM_relCLt (fun i ↦ exAM_insX s a j (exAM_c2 i)) (fun i ↦ exAM_insX s a j (exAM_c1 i)))

/-- The slot sum obtained from `T` by replacing the factor `φ` (an entry of `A_L⁻¹`), the other
factors being `rest`, by the chain with `a` insertions of `𝖫` and rank-one links `c`
(equations `field:dense-inverse` and `field:rank-one`): `6a` new variables, the coefficient
`2^a (-1)^{|c|}` and the power `q^{a + |c|}`. -/
def exAM_ssIns {p : ℕ} (T : exAM_SS p) (φ : exAM_Fac T.s) (rest : List (exAM_Fac T.s)) (a : ℕ)
    (c : Finset (Fin (a + 1))) : exAM_SS p where
  s := T.s + a * 6
  rel := .inter (cubAM_relComap (cubAN_embL T.s (a * 6)) T.rel) (exAM_insRel T.s a)
  coef := T.coef * 2 ^ a * (-1) ^ c.card
  pv := T.pv
  pq := T.pq + a + c.card
  fac := rest.map (exAM_facComap (cubAN_embL T.s (a * 6))) ++
    (List.finRange (a + 1)).flatMap (exAM_linkFacs φ a c)

/-- One expansion step: if the first factor is an entry of `A_L⁻¹`, it is replaced by all its
chains (`a < p` insertions, any set `c` of rank-one links), the new factors being appended at
the end; otherwise the first factor is moved to the end. -/
noncomputable def exAM_ssStep (p : ℕ) (T : exAM_SS p) : List (exAM_SS p) :=
  match T.fac with
  | [] => [T]
  | φ :: rest =>
    if φ.kind = .full then
      ((range p).sigma fun a ↦ (univ : Finset (Finset (Fin (a + 1))))).toList.map
        fun ac ↦ exAM_ssIns T φ rest ac.1 ac.2
    else [⟨T.s, T.rel, T.coef, T.pv, T.pq, rest ++ [φ]⟩]

/-- The full expansion of a slot sum: one expansion step per factor. -/
noncomputable def exAM_ssExpand (p : ℕ) (T : exAM_SS p) : List (exAM_SS p) :=
  (fun F : List (exAM_SS p) ↦ F.flatMap (exAM_ssStep p))^[T.fac.length] [T]

/-! ### Normal-form terms -/

/-- A normal-form term at precision `p`: `d` summed variables, an affine relation
`S(m, k, x)`, a coefficient in `ℤ/2^p` (sign and multiplicity), and `g` rational arrays with
labels evaluated at affine arguments `arg a : Fin 5 → form` (degree in `v`, degree in `q`, then
the three shifted spatial indices). -/
structure exAM_Term (p : ℕ) where
  /-- The number of summed variables. -/
  d : ℕ
  /-- The affine relation `S(m, k, x)`. -/
  rel : cubAM_AffRel (2 + d)
  /-- The coefficient (sign times multiplicity) in `ℤ/2^p`. -/
  coef : ZMod (2 ^ p)
  /-- The number of array factors. -/
  g : ℕ
  /-- The labels of the array factors. -/
  lab : Fin g → exAM_Lab
  /-- The affine arguments of the array factors. -/
  arg : Fin g → Fin 5 → cubAM_AffForm (2 + d)

/-- The weight of a normal-form term at `z = (m, k, x)`:
`coef · ∏_a ĝ_{lab a}(arg_a(z))` in `ℤ/2^p`. -/
noncomputable def exAM_termWeight {p : ℕ} (T : exAM_Term p) (z : Fin (2 + T.d) → ℕ) :
    ZMod (2 ^ p) :=
  T.coef * ∏ a, ((exAM_ghat (T.lab a) fun j ↦ cubAM_formEval (T.arg a j) z : ℤ) : ZMod (2 ^ p))

/-- The value of a normal-form term at the retained indices `n = (m, k)`: the bounded affine
sum `∑_{x : (m, k, x) ∈ S} weight(m, k, x)` with two retained indices (stage ExAD). -/
noncomputable def exAM_termVal {p : ℕ} (T : exAM_Term p) (n : Fin 2 → ℕ) : ZMod (2 ^ p) :=
  exAD_affSum (b := 2) T.rel (exAM_termWeight T) n

/-- Bounds of a normal-form term (the hypotheses of the bounded affine summation theorem with
several retained indices): on the fibre of `(m, k)` every summed variable is at most
`4 (1 + m + k)` and every array argument is at most `9 (1 + m + k)`. -/
def exAM_termWF {p : ℕ} (T : exAM_Term p) : Prop :=
  ∀ (n : Fin 2 → ℕ) (x : Fin T.d → ℕ), cubAM_Holds T.rel (Fin.append n x) →
    (∀ i, x i ≤ 4 * (1 + ∑ j, n j)) ∧
      ∀ a j, cubAM_formEval (T.arg a j) (Fin.append n x) ≤ 9 * (1 + ∑ j, (n j : ℤ))

/-- The embedding of the slot-sum variables `(n, x)` into the term variables
`(m, k, x, degrees)`: `n ↦ m`. -/
def exAM_embT (s e : ℕ) : Fin (s + 1) → Fin (2 + (s + e)) :=
  Fin.cons (Fin.castAdd (s + e) 0) fun i ↦ Fin.natAdd 2 (Fin.castAdd e i)

/-- The degree variable of factor `a`: its degree in `v` (`t = 0`) or in `q` (`t = 1`). -/
def exAM_degForm (s g : ℕ) (a : Fin g) (t : Fin 2) : cubAM_AffForm (2 + (s + g * 2)) :=
  cubAM_formCoord (Fin.natAdd 2 (Fin.natAdd s (finProdFinEquiv (a, t))))

/-- The degree constraint `e + ∑_a deg_{a,t} = n_t`: the degrees in `v` (`t = 0`) add up to
`m`, the degrees in `q` (`t = 1`) to `k`, after the explicit power `e`. -/
def exAM_degRel (s g : ℕ) (t : Fin 2) (e : ℕ) : cubAM_AffRel (2 + (s + g * 2)) :=
  .eqZero ⟨(e : ℤ), Fin.append (fun j : Fin 2 ↦ if j = t then -1 else 0)
    (Fin.append (0 : Fin s → ℤ)
      fun j : Fin (g * 2) ↦ if (finProdFinEquiv.symm j).2 = t then 1 else 0)⟩

/-- The label of the rational array of a factor: the ordinary Green array for an entry of
`B_L⁻¹`, the onsite array otherwise. -/
def exAM_exLab {s : ℕ} (φ : exAM_Fac s) : exAM_Lab :=
  match φ.kind with
  | .loc => .inl φ.lab
  | _ => .inr φ.lab

/-- The arguments of the array of factor `φ` (the factor `a` of `g`) with winding digits `w`:
`(ν_a, κ_a, dst - src + L (w - 1) + ν_a)`, `L = 2m + 5`, for an entry of `B_L⁻¹`
(periodization and index shift), and `(ν_a, κ_a, 0, 0, 0)` for an onsite entry. -/
def exAM_exArg {s : ℕ} (g : ℕ) (φ : exAM_Fac s) (a : Fin g) (w : Fin 3 → Fin 3) :
    Fin 5 → cubAM_AffForm (2 + (s + g * 2)) :=
  Fin.cons (exAM_degForm s g a 0) (Fin.cons (exAM_degForm s g a 1) fun i ↦
    match φ.kind with
    | .loc =>
      cubAM_formAdd
        (cubAM_formAdd
          (cubAN_fsub (cubAM_formComap (exAM_embT s (g * 2)) (φ.dst i))
            (cubAM_formComap (exAM_embT s (g * 2)) (φ.src i)))
          (cubAM_formAdd (cubAM_formConst (5 * cubAN_wv (w i)))
            (cubAM_formSmul (2 * cubAN_wv (w i))
              (cubAM_formCoord (Fin.castAdd (s + g * 2) 0)))))
        (exAM_degForm s g a 0)
    | _ => cubAM_formConst 0)

/-- The term of `[v^m q^k]` of a slot sum `T` (without entries of `A_L⁻¹`) for the winding
choice `w`. Its summed variables are the cells `x` of `T` followed by the degrees
`(ν_a, κ_a)` of each factor; its relation is the relation of `T` together with
`pv + ∑ ν_a = m` and `pq + ∑ κ_a = k`. -/
def exAM_exTerm {p : ℕ} (T : exAM_SS p) (w : Fin T.fac.length → Fin 3 → Fin 3) :
    exAM_Term p where
  d := T.s + T.fac.length * 2
  rel := .inter (cubAM_relComap (exAM_embT T.s (T.fac.length * 2)) T.rel)
    (.inter (exAM_degRel T.s T.fac.length 0 T.pv) (exAM_degRel T.s T.fac.length 1 T.pq))
  coef := T.coef
  g := T.fac.length
  lab := fun a ↦ exAM_exLab (T.fac.get a)
  arg := fun a ↦ exAM_exArg T.fac.length (T.fac.get a) a (w a)

/-- The terms of `[v^m q^k]` of a slot sum: one per winding choice `w ∈ ({-1,0,1}³)^g`, the
windings of the onsite factors being fixed to `0` (digit `1`). -/
noncomputable def exAM_exFam {p : ℕ} (T : exAM_SS p) : List (exAM_Term p) :=
  ((univ : Finset (Fin T.fac.length → Fin 3 → Fin 3)).filter fun w ↦
    ∀ a, (T.fac.get a).kind ≠ .loc → w a = fun _ ↦ 1).toList.map (exAM_exTerm T)

/-! ### The families of the corrected sums and the normal form -/

/-- The slot of position `q` of the paired endpoint list `(inf₀, sup₀, inf₁, sup₁, …)`. -/
def exAM_posSlot {m : ℕ} (q : Fin (2 * m)) : Fin m :=
  ⟨q / 2, by omega⟩

/-- The end (`0` = inf, `1` = sup) of position `q` of the paired endpoint list. -/
def exAM_posEnd {m : ℕ} (q : Fin (2 * m)) : Fin 2 :=
  ⟨q % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The label of the endpoint at position `q`. -/
def exAM_posLab {m : ℕ} (τ : Fin m → exAM_ST) (q : Fin (2 * m)) : Fin 22 :=
  exAM_endLab (τ (exAM_posSlot q)) (exAM_posEnd q)

/-- The cell forms of the endpoint at position `q`. -/
def exAM_posCell (m : ℕ) (τ : Fin m → exAM_ST) (q : Fin (2 * m)) :
    Fin 3 → cubAM_AffForm (m * 6 + 1) :=
  exAM_cellForm m (τ (exAM_posSlot q)) (exAM_posSlot q) (exAM_posEnd q)

/-- The slot sum of a skeleton `σ = (m, τ, i₀, U, S, T)` and a perfect matching `π` of the `2m`
endpoint positions (a term of the Pfaffian expansion of the constrained Pfaffian): coefficient
`α_{|U|} (-2)^{|S| + |T|} (-1)^m (-1)^{#wraps} (-1)^{cr π}`, powers `v^{#physical}`,
`q^{#field}`, and one entry of `A_L⁻¹` per pair `{q < q'}` of `π`, between the endpoints at
positions `q` and `q'`. -/
noncomputable def exAM_Yterm (p : ℕ) (σ : Σ m : ℕ, exAM_Skel m)
    (π : Finset (Sym2 (Fin (2 * σ.1)))) : exAM_SS p where
  s := σ.1 * 6
  rel := exAM_slotRel σ.1 σ.2.1 σ.2.2.2.2.2
  coef := exAL_alpha p σ.2.2.2.1.card * (-2) ^ (σ.2.2.2.2.1.card + σ.2.2.2.2.2.card) *
    (-1) ^ σ.1 * (-1) ^ (univ.filter fun a ↦ exAM_isWrap (σ.2.1 a) = true).card *
    (-1) ^ cubAI_cr π
  pv := (univ.filter fun a ↦ exAM_isPhys (σ.2.1 a) = true).card
  pq := (univ.filter fun a ↦ exAM_isField (σ.2.1 a) = true).card
  fac := π.toList.map fun e ↦
    ⟨.full, (exAM_posLab σ.2.1 e.inf, exAM_posLab σ.2.1 e.sup), exAM_posCell σ.1 σ.2.1 e.inf,
      exAM_posCell σ.1 σ.2.1 e.sup⟩

/-- The family of slot sums of the corrected sum of weight `w`, without distinguished edge
(`o = none`) or with the distinguished edge of the Euler derivative `x_i ∂_{x_i}`
(`o = some i`): one slot sum per skeleton and perfect matching of the endpoint positions. -/
noncomputable def exAM_fam (p : ℕ) (o : Option (Fin 2)) (w : ℕ) : List (exAM_SS p) :=
  (exAM_skels o w).toList.flatMap fun σ ↦
    (evenDetMatchings (Fin (2 * σ.1))).toList.map (exAM_Yterm p σ)

/-- The part of weight `w` of the corrected sums on the torus of size `L`: for `o = none`,
`∑_{(U, D), wt = w} α_{|U|} (-2)^{|D|} J_A(U ∪ E(D))`; for `o = some i`, the same sum with one
distinguished edge `e₀` (physical for `i = 0`, field for `i = 1`) added to the requirements and
summed over (tex l.4053-4060). -/
noncomputable def exAM_ser (p L : ℕ) [NeZero L] (o : Option (Fin 2)) (w : ℕ) : exAM_Sp p :=
  match o with
  | none => ∑ x ∈ (exAL_corrAll L).filter (fun x ↦ exAL_wt x = w), exAL_cterm p L ∅ x
  | some i => ∑ e₀ ∈ exAL_dslot L i,
      ∑ x ∈ (exAL_corrAll L).filter (fun x ↦ exAL_wt x = w), exAL_cterm p L {e₀} x

/-- The ordered weight lists `(w₀, …, w_ℓ)` with `w_j ≥ 1` for `j ≥ 1` and `∑ w_j < p`: the
weights of the numerator and of the `ℓ` factors `-𝓔_{p,L}` of equation
`field:logder-correction`. -/
def exAM_wset (p ℓ : ℕ) : Finset (Fin (ℓ + 1) → ℕ) :=
  (Fintype.piFinset fun _ ↦ range p).filter fun w ↦
    (∀ j : Fin ℓ, 1 ≤ w j.succ) ∧ ∑ j, w j < p

/-- The slot sums of `𝒟P_L/P_L`, `𝒟 = x_i ∂_{x_i}`, modulo `2^p`: for every `ℓ < p` and weight
list `w`, the products `(-1)^ℓ · numerator(w₀) · ∏_{j ≥ 1} correction(w_j)`. -/
noncomputable def exAM_slotFam (p : ℕ) (i : Fin 2) : List (exAM_SS p) :=
  ((range p).sigma (exAM_wset p)).toList.flatMap fun c ↦
    exAM_famScale ((-1) ^ c.1)
      (exAM_famMul (exAM_fam p (some i) (c.2 0))
        (exAM_famProd c.1 fun j ↦ exAM_fam p none (c.2 j.succ)))

/-- All normal-form terms of `𝒟P_L/P_L`, `𝒟 = x_i ∂_{x_i}`, at precision `p`: the terms of the
coefficient extraction of the full expansions of the slot sums. The list depends on `p` and
`i` only. -/
noncomputable def exAM_terms (p : ℕ) (i : Fin 2) : List (exAM_Term p) :=
  (exAM_slotFam p i).flatMap fun T ↦ (exAM_ssExpand p T).flatMap exAM_exFam

/-- The normal form
`∑_T ∑_{x : (m, k, x) ∈ S_T} coef_T · ∏_a ĝ_{lab_T a}(arg_{T,a}(m, k, x))` in `ℤ/2^p`. -/
noncomputable def exAM_nf (p : ℕ) (i : Fin 2) (n : Fin 2 → ℕ) : ZMod (2 ^ p) :=
  ((exAM_terms p i).map fun T ↦ exAM_termVal T n).sum

end Ising3D
