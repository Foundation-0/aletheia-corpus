import Ising.PaperII.Automata.Cofactors.Main

/-!
# Stage AJ: definitions of the marked-event expansion (`mod:def-marks`, tex l.2099-2113)

Definitions for Section `mod:sec-matchings` of `manuscript/cubic_ising_ams.tex`, after the
Pfaffian calculus of stage AI (`CubAIDefs`). `V` is a finite linear order, unordered pairs are
elements of `Sym2 V`, and a pair `e = {u < v}` has `e.inf = u`, `e.sup = v`.

* `cubAJ_key e = (e.inf, e.sup)` in the lexicographic order `V ×ₗ V` (the order on undirected
  edges used in the proof of Lemma `mod:lem-canonical`, l.2160-2161), `cubAJ_unkey` its inverse;
* `cubAJ_lexEnum F : Fin #F → Sym2 V`: the edges of a finite set `F` listed in increasing
  lexicographic order;
* `cubAJ_endpts m e`: the paired endpoint list `(u₀, v₀, u₁, v₁, …)` of a list of edges
  `e : Fin m → Sym2 V`, each edge oriented as `(inf, sup)`;
* `cubAJ_Jlist A m e = (-1)^m (∏_i A_{u_i v_i}) Pf(G_I)`, `G = A⁻¹`, `I = cubAJ_endpts m e`;
* marks (Definition `mod:def-marks`): a mark is identified with the set of its required edges.
  A singleton mark is `{e}` for an edge `e = {u < v}` with `ε_{uv} = -1` (`cubAJ_singleMarks`),
  a pair mark is `{e, f}` for two crossing edges (`cubAJ_pairMarks`); `cubAJ_marks E ε` is the
  finite set `𝓜` of all marks of the edge set `E`, and `cubAJ_markSet W ε` the paper's `𝓜` for
  the underlying graph of `W`. A mark `d` is present in a perfect matching `M` iff `d ⊆ M`;
* `cubAJ_reqEdges D = E(D)`, the union of the required edges of a set `D` of marks;
* `cubAJ_IsMatching F`: no pair of `F` is a loop and every vertex lies in at most one pair of
  `F`;
* `cubAJ_J A D = J_A(D)`: `0` if `E(D)` is not a matching, and otherwise
  `(-1)^r (∏ A_{uv}) Pf(G_{I_D})` for the edges of `E(D)` oriented `(inf, sup)` and listed in
  lexicographic order (any other orientation and order gives the same value,
  `cubAJ_J_eq_of_enum` in `CubAJMarked`); `J_A(∅) = 1`;
* `cubAJ_B W ε p = B_p = ∑_{D ⊆ 𝓜, 1 ≤ |D| < p} (-2)^{|D|} J_A(D)` (Prop. `mod:prop-euler`);
* the canonical data of Lemma `mod:lem-canonical`: `cubAJ_slotData E ε k m` (a strictly
  increasing list of `m` edges of `E` forming a matching, `S ⊆ {0, …, m-1}` and a set `T` of
  two-element subsets with `|S| + |T| = k`, the covering condition, negative signs on `S`,
  crossings on `T`), `cubAJ_canonData E ε k` (the union over `1 ≤ m ≤ 2k`), the decoding map
  `cubAJ_decode` (data to marks), the encoding map `cubAJ_encode` (marks to data), and
  `cubAJ_matchTerms E ε k` (the sets `D ⊆ 𝓜` with `|D| = k` and `E(D)` a matching).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [LinearOrder V] {R : Type*} [CommRing R]

/-- The lexicographic key `(e.inf, e.sup) ∈ V ×ₗ V` of an unordered pair: undirected edges are
ordered by their ordered endpoint pairs, compared lexicographically (paper, l.2160-2161). -/
def cubAJ_key (e : Sym2 V) : V ×ₗ V := toLex (e.inf, e.sup)

/-- The pair `s(a, b)` with lexicographic key `x = (a, b)`. -/
def cubAJ_unkey (x : V ×ₗ V) : Sym2 V := s((ofLex x).1, (ofLex x).2)

omit [Fintype V] in
/-- `cubAJ_unkey` inverts `cubAJ_key`. -/
theorem cubAJ_unkey_key (e : Sym2 V) : cubAJ_unkey (cubAJ_key e) = e :=
  cubAI_mk_inf_sup e

omit [Fintype V] in
/-- The lexicographic key determines the pair. -/
theorem cubAJ_key_injective : Function.Injective (cubAJ_key (V := V)) := fun e f h ↦ by
  rw [← cubAJ_unkey_key e, ← cubAJ_unkey_key f, h]

/-- The pairs of a finite set `F` listed in increasing lexicographic order of their keys
`(inf, sup)`: the `i`-th pair, `i < #F`. -/
def cubAJ_lexEnum (F : Finset (Sym2 V)) : Fin F.card → Sym2 V :=
  fun i ↦ cubAJ_unkey
    ((F.image cubAJ_key).orderEmbOfFin (card_image_of_injective F cubAJ_key_injective) i)

/-- The paired endpoint list `(u₀, v₀, u₁, v₁, …, u_{m-1}, v_{m-1})`, `u_i = (e i).inf`,
`v_i = (e i).sup`, of a list of `m` pairs (the list `I` of Lemma `mod:lem-cofactor` with every
edge oriented from its smaller to its larger endpoint). -/
def cubAJ_endpts (m : ℕ) (e : Fin m → Sym2 V) : Fin (2 * m) → V :=
  cubAI_pairList m (fun i ↦ (e i).inf) (fun i ↦ (e i).sup)

/-- The constrained Pfaffian term of an ordered list of `m` edges `e i = {u_i < v_i}`:
`(-1)^m (∏_i A_{u_i v_i}) Pf(G_I)`, `G = A⁻¹`, `I = (u₀, v₀, …, u_{m-1}, v_{m-1})`. -/
noncomputable def cubAJ_Jlist (A : Matrix V V R) (m : ℕ) (e : Fin m → Sym2 V) : R :=
  (-1) ^ m * (∏ i, A (e i).inf (e i).sup) *
    cubAI_Pf (A⁻¹.submatrix (cubAJ_endpts m e) (cubAJ_endpts m e))

/-- The singleton marks of an edge set `E` with signs `ε` (Definition `mod:def-marks`): the
one-element sets `{e}` of the edges `e = {u < v} ∈ E` with `ε_{uv} = -1`. -/
def cubAJ_singleMarks (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) : Finset (Finset (Sym2 V)) :=
  (E.filter fun e ↦ ε e.inf e.sup = -1).image fun e ↦ {e}

/-- The pair marks of an edge set `E` (Definition `mod:def-marks`): the unordered pairs
`{e, f}` of crossing edges `e, f ∈ E`. -/
def cubAJ_pairMarks (E : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  ((E ×ˢ E).filter fun q ↦ cubAI_cross q.1 q.2).image fun q ↦ {q.1, q.2}

/-- The finite set `𝓜` of all marks of an edge set `E` with signs `ε` (Definition
`mod:def-marks`). A mark is recorded as the set of the edges it requires: `{e}` for a singleton
mark, `{e, f}` for a crossing pair. -/
def cubAJ_marks (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) : Finset (Finset (Sym2 V)) :=
  cubAJ_singleMarks E ε ∪ cubAJ_pairMarks E

/-- The set `𝓜` of marks of the paper for a matrix `W` and signs `ε`: the marks of the
underlying graph `𝓔 = {{u, v} : u ≠ v, w_{uv} ≠ 0}` of `W`. -/
noncomputable def cubAJ_markSet (W : Matrix V V R) (ε : V → V → ℤˣ) :
    Finset (Finset (Sym2 V)) :=
  cubAJ_marks (cubAI_graph W) ε

/-- The set `E(D)` of required edges of a set `D` of marks: the union of the marks in `D`. -/
def cubAJ_reqEdges (D : Finset (Finset (Sym2 V))) : Finset (Sym2 V) :=
  D.biUnion id

/-- A finite set `F` of pairs is a matching: no element of `F` is a loop and every vertex lies
in at most one element of `F`. -/
def cubAJ_IsMatching (F : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ F, ¬ e.IsDiag) ∧ ∀ x : V, (F.filter fun e ↦ x ∈ e).card ≤ 1

/-- Being a matching is decidable. -/
instance cubAJ_decIsMatching : DecidablePred (cubAJ_IsMatching (V := V)) := fun F ↦ by
  unfold cubAJ_IsMatching
  infer_instance

/-- The term `J_A(D)` of Definition `mod:def-marks`: `0` if `E(D)` is not a matching;
otherwise `(-1)^r (∏_{(u,v)} A_{uv}) Pf(G_{I_D})`, `G = A⁻¹`, where the `r` edges of `E(D)` are
oriented `u < v` and listed in increasing lexicographic order, and `I_D` is their paired
endpoint list. For `D = ∅` this is `1`. -/
noncomputable def cubAJ_J (A : Matrix V V R) (D : Finset (Finset (Sym2 V))) : R :=
  if cubAJ_IsMatching (cubAJ_reqEdges D) then
    cubAJ_Jlist A (cubAJ_reqEdges D).card (cubAJ_lexEnum (cubAJ_reqEdges D))
  else 0

/-- The series `B_p = ∑_{D ⊆ 𝓜, 1 ≤ |D| < p} (-2)^{|D|} J_A(D)` of Prop. `mod:prop-euler`,
for `A` the signed matrix of `W` and `ε`. -/
noncomputable def cubAJ_B (W : Matrix V V R) (ε : V → V → ℤˣ) (p : ℕ) : R :=
  ∑ D ∈ (cubAJ_markSet W ε).powerset.filter (fun D ↦ 1 ≤ D.card ∧ D.card < p),
    (-2) ^ D.card * cubAJ_J (cubAI_signMat W ε) D

/-- The admissible data with `m` slots for mark sets of cardinality `k` (Lemma
`mod:lem-canonical`, indices `0, …, m-1`): triples `(e, S, T)` of a strictly increasing (in the
lexicographic order) list `e` of `m` edges of `E` forming a matching, a set `S` of indices and
a set `T` of two-element sets of indices, with `|S| + |T| = k`, `S ∪ ⋃ T` = all indices, every
edge indexed by `S` of negative sign and every pair indexed by `T` crossing. -/
def cubAJ_slotData (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) (k m : ℕ) :
    Finset ((Fin m → Sym2 V) × Finset (Fin m) × Finset (Finset (Fin m))) :=
  univ.filter fun x ↦
    (∀ i j : Fin m, i < j → cubAJ_key (x.1 i) < cubAJ_key (x.1 j)) ∧ (∀ i, x.1 i ∈ E) ∧
    cubAJ_IsMatching (univ.image x.1) ∧ x.2.2 ⊆ univ.powersetCard 2 ∧
    x.2.1.card + x.2.2.card = k ∧ x.2.1 ∪ x.2.2.biUnion id = univ ∧
    (∀ i ∈ x.2.1, ε (x.1 i).inf (x.1 i).sup = -1) ∧
    ∀ t ∈ x.2.2, ∀ i ∈ t, ∀ j ∈ t, i < j → cubAI_cross (x.1 i) (x.1 j)

/-- The canonical data of Lemma `mod:lem-canonical` for mark sets of cardinality `k`: an
integer `1 ≤ m ≤ 2k` together with admissible data with `m` slots. -/
def cubAJ_canonData (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) (k : ℕ) :
    Finset (Σ m : ℕ, (Fin m → Sym2 V) × Finset (Fin m) × Finset (Finset (Fin m))) :=
  (Icc 1 (2 * k)).sigma (cubAJ_slotData E ε k)

/-- The set of marks specified by data `(m, e, S, T)`: the singleton marks `{e i}`, `i ∈ S`,
and the pair marks `{e i, e j}`, `{i, j} ∈ T`. -/
def cubAJ_decode (c : Σ m : ℕ, (Fin m → Sym2 V) × Finset (Fin m) × Finset (Finset (Fin m))) :
    Finset (Finset (Sym2 V)) :=
  c.2.2.1.image (fun i ↦ {c.2.1 i}) ∪ c.2.2.2.image (fun t ↦ t.image c.2.1)

/-- The data `(m, e, S, T)` of a set `D` of marks: `e` lists the distinct required edges of `D`
in increasing lexicographic order (`m = |E(D)|`), `S` indexes the singleton marks of `D` and
`T` its pair marks. -/
def cubAJ_encode (D : Finset (Finset (Sym2 V))) :
    Σ m : ℕ, (Fin m → Sym2 V) × Finset (Fin m) × Finset (Finset (Fin m)) :=
  ⟨(cubAJ_reqEdges D).card, cubAJ_lexEnum (cubAJ_reqEdges D),
    univ.filter (fun i ↦ {cubAJ_lexEnum (cubAJ_reqEdges D) i} ∈ D),
    (univ.powersetCard 2).filter (fun t ↦ t.image (cubAJ_lexEnum (cubAJ_reqEdges D)) ∈ D)⟩

/-- The sets `D ⊆ 𝓜` of marks with `|D| = k` whose required edges form a matching (the
possibly nonzero terms of cardinality `k` of the marked identity). -/
def cubAJ_matchTerms (E : Finset (Sym2 V)) (ε : V → V → ℤˣ) (k : ℕ) :
    Finset (Finset (Finset (Sym2 V))) :=
  (cubAJ_marks E ε).powerset.filter fun D ↦ D.card = k ∧ cubAJ_IsMatching (cubAJ_reqEdges D)

end Ising3D
