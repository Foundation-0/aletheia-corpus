import Ising.Shared.HighField.Virial.ExpCore

/-!
# The block-tree identity: edge-set definitions (stage K3)

Graphs on a finite label type `ι` are represented by their edge sets `E : Finset (Sym2 ι)`, as
in `BlockEqExpCore.lean` (`blockEq_expf_pairs S`: the unordered pairs of distinct elements of
`S`; `blockEq_expf_connOn S E`: `E` connects `S`).  For a set `S` of labels:

* `blockEq_bt_blockOn S E`: `E` connects `S` and still connects `S ∖ {v}` after deleting any
  `v ∈ S` together with its edges (a block on `S`; no block on a single label);
* `blockEq_bt_ncOn r S E`: `E` connects `S` and still connects `S ∖ {r}` after deleting the root
  `r` (the root is not a cut vertex, and `S ∖ {r}` is nonempty);
* `blockEq_bt_connSum t S`, `blockEq_bt_blockSum t S`, `blockEq_bt_ncSum t r S`: the sums of the
  edge products `Π_{e ∈ E} t_e` over the edge sets `E ⊆ pairs S` of the three kinds.
-/

namespace Ising3D

noncomputable section

open Classical

variable {ι : Type*} [DecidableEq ι]

/-- `E` is a block on `S`: it connects `S`, and for every `v ∈ S` the edges of `E` not
containing `v` connect `S ∖ {v}`. -/
def blockEq_bt_blockOn (S : Finset ι) (E : Finset (Sym2 ι)) : Prop :=
  blockEq_expf_connOn S E ∧
    ∀ v ∈ S, blockEq_expf_connOn (S.erase v) (E.filter fun e ↦ v ∉ e)

/-- `E` connects `S` and the root `r` is not a cut vertex: the edges of `E` not containing `r`
connect `S ∖ {r}`. -/
def blockEq_bt_ncOn (r : ι) (S : Finset ι) (E : Finset (Sym2 ι)) : Prop :=
  blockEq_expf_connOn S E ∧ blockEq_expf_connOn (S.erase r) (E.filter fun e ↦ r ∉ e)

/-- The sum of the edge products over the edge sets inside `S` connecting `S`. -/
def blockEq_bt_connSum (t : Sym2 ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ E ∈ (blockEq_expf_pairs S).powerset with blockEq_expf_connOn S E, ∏ e ∈ E, t e

/-- The sum of the edge products over the blocks on `S`. -/
def blockEq_bt_blockSum (t : Sym2 ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ E ∈ (blockEq_expf_pairs S).powerset with blockEq_bt_blockOn S E, ∏ e ∈ E, t e

/-- The sum of the edge products over the connected edge sets on `S` for which the root `r` is
not a cut vertex. -/
def blockEq_bt_ncSum (t : Sym2 ι → ℝ) (r : ι) (S : Finset ι) : ℝ :=
  ∑ E ∈ (blockEq_expf_pairs S).powerset with blockEq_bt_ncOn r S E, ∏ e ∈ E, t e

end

end Ising3D
