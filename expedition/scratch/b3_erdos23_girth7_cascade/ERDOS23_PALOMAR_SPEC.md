# Erdos #23 Odd-Girth-7: Palomar / Registry Spec

Template: the `results/oeis-all-r-fuss-catalan-quasimodular/` package (files: `formalization.yaml`, `comparator.json`, `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean`, `lakefile.toml`, `lean-toolchain`, `SHA256SUMS`, `verify.py`, `README.md`). Source commit: `1b0c483`.

## Boundary statement
Theorem A solves Furedi-Simonovits Conjecture 14.12 for `k = 3` (cite as "attributed to Erdos in [FS13, Conj 14.12]"). Erdos #23 (`k = 2`) remains open. Classification is provisional pending the EGS 1992 full text.

## formalization.yaml (v0.4 schema, same header as template)
```yaml
version: "v0.4"
project:
  name: "Sharp N^2/49 Bipartization Bound for Triangle-Free C5-Free (Odd Girth >= 7) Graphs, with C7 Blow-up Sharpness and a C5-Count Threshold (Pure-Init Lean 4)"
  description: >-
    Pure Lean 4 (Init only, zero dependencies). Theorem A: every simple triangle-free C5-free
    graph on N vertices admits a 2-colouring with 49 * monoEdges <= N * N. Sharpness: balanced
    C7 blow-up attains N^2/49. Theorem B: 60000 * countC5 <= N^5 implies 25 * monoEdges <= N * N.
    Theorem A is the k = 3 case of Furedi-Simonovits Conjecture 14.12; Erdos #23 (k = 2) is open.
    The order-6 SDP obstruction is exact Python plus written proof, not kernel-checked.
  license: "Apache-2.0"
classification:
  arxiv: ["math.CO"]
  msc2020: ["05C35", "05C70", "68V20"]
sources:
  - title: "Furedi, Simonovits: The history of degenerate (bipartite) extremal graph problems, Conj. 14.12"
    id: "https://arxiv.org/abs/1306.5167"
    type: "survey"
    relationship: "background"
    author_endorsement: "not-contacted"
```

## comparator.json
```json
{
  "challenge_module": "Challenge",
  "solution_module": "Solution",
  "theorem_names": [
    "Erdos23E2E.erdos_odd_girth_7_bipartization",
    "Erdos23E2E.c7_blowup_sharp",
    "Erdos23E2E.erdos23_low_c5_bipartization",
    "Erdos23E2E.erdos23_low_c5_bipartization_ordered"
  ],
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]
}
```

## catalog.json entry (keys follow the existing entries: id, slug, title, area, source, source_url, upstream, mode, classification, lean_file, our_decl, summary, notes, date)
```json
{
  "id": "Erdos23/OddGirth7::erdos_odd_girth_7_bipartization",
  "slug": "erdos23-odd-girth-7-bipartization",
  "title": "Odd girth >= 7 graphs bipartize with at most N^2/49 deleted edges (sharp)",
  "area": "Combinatorics",
  "source": "Furedi-Simonovits, arXiv:1306.5167, Conj. 14.12 (k = 3)",
  "source_url": "https://arxiv.org/abs/1306.5167",
  "mode": "proves",
  "classification": "open-conjecture-solved (provisional, k = 3 only; Erdos #23 stays open)",
  "lean_file": "lean/Math0/Erdos23/Erdos23EndToEnd.lean",
  "our_decl": "Erdos23E2E.erdos_odd_girth_7_bipartization",
  "summary": "Simple triangle-free C5-free graph on N vertices has a 2-colouring with 49 * monoEdges <= N * N; sharp via C7 blow-up.",
  "notes": "Order-6 SDP obstruction is exact Python plus written proof. EGS 1992 full text not obtained."
}
```
Fill `upstream` and `date` fields per registry practice; `formal-conjectures` has `erdos_23` (triangle-free, `5n`, `<= n^2`) only, no odd-girth statement.

## Verbatim signatures (Erdos23EndToEnd.lean, namespace `Erdos23E2E`)
```lean
def Simple (N : Nat) (adj : Fin N → Fin N → Bool) : Prop :=
  (∀ u, adj u u = false) ∧ ∀ u v, adj u v = adj v u

def TriangleFree (N : Nat) (adj : Fin N → Fin N → Bool) : Prop :=
  ∀ a b c, ¬(adj a b = true ∧ adj b c = true ∧ adj c a = true)

def C5Free (N : Nat) (adj : Fin N → Fin N → Bool) : Prop :=
  ∀ a b c d e, isC5 N adj a b c d e = false

theorem erdos_odd_girth_7_bipartization (N : Nat) (adj : Fin N → Fin N → Bool)
    (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : C5Free N adj) :
    ∃ S : Fin N → Bool, 49 * monoEdges N adj S ≤ N * N

theorem erdos23_low_c5_bipartization_ordered (N : Nat) (adj : Fin N → Fin N → Bool)
    (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : 6000 * orderedC5 N adj ≤ N ^ 5) :
    ∃ S : Fin N → Bool, 25 * monoEdges N adj S ≤ N * N

theorem erdos23_low_c5_bipartization (N : Nat) (adj : Fin N → Fin N → Bool)
    (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : 60000 * countC5 N adj ≤ N ^ 5) :
    ∃ S : Fin N → Bool, 25 * monoEdges N adj S ≤ N * N

theorem c7_blowup_sharp (m : Nat) :
    Simple (7 * m) (c7Blowup m) ∧ TriangleFree (7 * m) (c7Blowup m) ∧ C5Free (7 * m) (c7Blowup m) ∧
      (∀ S : Fin (7 * m) → Bool, m * m ≤ monoEdges (7 * m) (c7Blowup m) S) ∧
      ∃ S : Fin (7 * m) → Bool, monoEdges (7 * m) (c7Blowup m) S = m * m
```

## Axiom profile
The file ends with `#print axioms` for the two main theorems, `c7_blowup_sharp`, the ordered variant, `orderedC5_eq`, `orderedMonoPairs_eq`. Expected output for each: a subset of `[propext, Classical.choice, Quot.sound]`. Zero `sorry`, custom `axiom`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`. Verified on Lean 4.36.0 and 4.37.1; `leanchecker --fresh` RC=0.

## Reproduction commands
```
git -C math0 show 1b0c483:studies/erdos23-odd-girth-7-sharp/Erdos23EndToEnd.lean > Erdos23EndToEnd.lean
lean Erdos23EndToEnd.lean            # toolchain 4.36.0; prints axiom profiles
leanchecker --fresh <compiled module>  # expect RC=0
PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_erdos23.py   # expect: ALL EXACT CHECKS PASSED
sha256sum Erdos23EndToEnd.lean Erdos23Bounds.lean verify_erdos23.py REPORT_ERDOS23.md
```
Expected SHA-256 values are in the dependency map. Open-status caveats: referee Audit2 listed report-text P1 errors (section 6 lines 145 to 147); fix before an unconditional PASS.
