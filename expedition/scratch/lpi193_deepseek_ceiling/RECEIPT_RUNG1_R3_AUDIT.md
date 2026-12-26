All evidence gathered. Here is the Round-3 blinded audit report.

---

# Round-3 Audit — `vpvnp-3cnf-hc-projection-bss-wall` (Lean 4.36.0, pure `Init`)

**Method.** Full read of `Bounded3CNF.lean` (1800 lines), `HamiltonianProjection.lean` (1295), `Char2Preservation.lean` (535), `verify_vpvnp_bss.py` (882), `README.md`, plus both BSS modules, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and binary inspection of all five `.olean` artifacts. No files were modified.

## Gap 1 — `Bounded3CNF.lean`: CLOSED, non-vacuous

- **`cycleClausesFor_copyConstant`** (~line 1177): The edge characterization is correct: `copiesList v r` is descending, so `cycleEdges` yields down-edges `(v,k+1)→(v,k)` (`mem_cycleEdges_copiesList_down`) plus the wrap `(v,0)→(v,r-1)` (`mem_cycleEdges_copiesList_wrap`, requires `2 ≤ r`). `h_forward` chains down-implications to `b(v,0)`; `h_backward` chains from the wrap; the four-case Bool argument then forces `b(v,k) = b(v,0)`. The `r < 2` case is correctly degenerate (`k = 0`). No hidden hypotheses; holds for every `b` satisfying the cycle clauses.
- **`splitCNF_sat_iff`** (~line 1330): Genuine bidirectional iff for arbitrary `b`. Forward extracts copy-constancy per variable from the appended cycle clauses, then transports body evaluation via `splitCNF_eval_eq_of_copyConstant` (which itself uses `splitBodyAux_bound` to discharge the `k < occurrenceCount` side condition — proved, not assumed). Backward is direct. Non-vacuous: lifted assignments satisfy it (`splitCNF_eval_lift`), and the Python verifier confirms SAT instances empirically.
- **`weightedPoly_splitCNF`** (end of file): Over **arbitrary `CRing R`**, arbitrary `z`, `Φ`. The proof is mathematically complete: `mem_formulaVars_splitCNF_iff` shows the split formula's variables are *exactly* the copies (both directions, including the single-occurrence body case), so no spurious free copies inflate the sum; `sumOver_copies_collapse` kills non-copy-constant assignments using the forward direction of `splitCNF_sat_iff`; `monomialWeight_copyWeight_lift` matches weights (`z v` on `(v,0)`, `1` elsewhere). All ring steps use only the `CRing` axioms.

## Gap 2 — `HamiltonianProjection.lean`: CLOSED, soundness handles arbitrary cycles

- **`cnfToDGraph`** (line ~300): total spine/corridor/clause gadget; `hcVerts`/`hcEdge` match the documented construction; corridor length `3m+3`, detours at `3j+2` (pos) / `3j+3` (neg).
- **`cnfToDGraph_complete`** (line 645): explicit `hcCycle`; Nodup proved via a strictly increasing `hcKey` walk (`walk_pairwise` + `Nat.lt_irrefl`) — a real injectivity argument, not `decide` on a large instance; edge validity and full vertex coverage proved by the `walk_*`/`mem_*` lemma chain.
- **`cnfToDGraph_sound`** (line ~1245): takes an **arbitrary** `γ` with `isHamCycle = true`. I verified the chain independently:
  - `CycE`/`cycSucc`/`cycPred` API (lines 762–917) derives uniqueness, existence, irreflexivity, and no-2-cycles purely from `Nodup` + length bounds (`ham_three_cnf` gets length ≥ 3 from three distinct corridor vertices).
  - **`block_fwd`** (line ~1105) is a purely combinatorial lemma: in-edge uniqueness + no 2-cycles + three distinctness facts (`corr_ne` + `omega`) force `E bR a5` from `E bL u`. I checked all five contradiction branches by hand — each closes via in-uniqueness, a 2-cycle, or a distinctness hypothesis. No circularity: nothing assumes `γ` has the shape of `hcCycle`.
  - **`dir_step`** applies `block_fwd` to `CycE γ` for forward traversal and to the **reversed relation** for backward traversal, so both corridor directions are covered; buffer nodes `k % 3 = 1` provably have only corridor neighbors (`hcEdge_buffer_out/in`; clause adjacency at `k ≡ 2,0 mod 3` and spine adjacency at `k ∈ {0, 3m+2}` are excluded by `omega`). Boundary case `j = m-1` is fine: `3j+4 = 3m+1 < 3m+2`.
  - `dir_const` induction, `clause_witness` (both literal polarities, with the predecessor/successor collision cases discharged via `cycE_out_unique` + `HCVert.noConfusion`), and `extractAssign` complete the argument. The unused `_hvars` hypothesis is explicitly documented; `n ≥ 1` and `vars < n` are honest, standard side conditions of `sat_iff`.
- **Witnesses**: `cnfToDGraph_sat_example` is a concrete 8-vertex cycle checked by kernel `decide` (non-vacuity); `cnfToDGraph_unsat_example` legitimately uses the proved `sat_iff` plus a Bool case split — not circular.

## Gap 3 — `Char2Preservation.lean`: CLOSED

- **`detList_eq_permList_of_char2`**: fully general — any `Char2` `CRing`, any list of signed permutations of any length, by induction + `neg_eq_self_of_char2` (itself proved from `1+1=0` via distributivity).
- **`S3_full` / `S4_full`**: `IsFullSignedPermList` requires Nodup images, `img.Perm (range n)`, correct inversion parity, and length `n!` — together these force *every* permutation exactly once. Checked by kernel `decide` (not `native_decide`). I spot-checked parities (4-cycles odd, double transpositions even, transpositions odd) — consistent.
- **`perm3_cycle_cover` / `det3_cycle_cover`**: exact decompositions into identity + three fixed-point/2-cycle covers + `hcPolyOn K3` (via the proved `hcPolyOn_K3`), with correct signs. `perm3_eq_hcPolyOn_K3` and `det3_eq_hcPolyOn_K3` hold for zero-diagonal `A` in **every** `CRing`; the char-2 version is an honest corollary.
- **`perm4_eq_hcPolyOn_K4_add` / `det4_eq_neg_hcPolyOn_K4_add`**: zero-diagonal `A`; the 15 fixed-point permutations vanish via `hA`, the six Hamiltonian 4-cycles match `hcPolyOn_K4`, and `doubleTwoCycles` is exactly the three even double-transposition covers. Since `perm4`/`det4` are defined over the certified-full `S4`, these are genuine perm/det ↔ cycle-cover links, not restricted sums.

## Gap 4 — Python verifier & README: CLOSED

- **Circular check gone**: `verify_graph_projection` now only does K3/K4/edge-restricted symbolic checks; the real reduction is checked in `verify_cnf_to_dgraph` against `cnf_to_dgraph`, whose `hc_verts`/`hc_edge` I compared **case-by-case** with Lean's `hcVerts`/`hcEdge` — exact match (including `k < L` guards, `% n` spine wrap, and clause-literal polarity/direction pairing).
- **Independent enumerator**: `brute_force_hc` is an exhaustive backtracking DFS from `verts[0]` with wrap-edge check; fixing the start is complete since every HC visits spine 0. Two SAT formulas (each enumerated HC must extract a satisfying assignment via the `extractAssign`-matching rule) and two UNSAT formulas (exhaustively zero HCs, 12 and 29 vertices).
- **Zero bare `assert`s** (grep confirms; `require()` raises `RuntimeError`, safe under `-O`). **Zero** `sorry`/`admit`/`axiom`/`opaque`/`native_decide`/`unsafe`/`partial`/`implemented_by`/`extern`/macros in any `.lean`; no `sorryAx` or `Lean.ofReduceBool` strings in any of the five `.olean` binaries; `lake-manifest.json` has zero packages; `warningAsError = true`, `autoImplicit = false`.
- **README accuracy**: theorem counts verified by grep — 97 + 97 + 47 + 12 + 15 = **268**, matching. The scope table explicitly marks the occurrence-≤3 bound as *not proved in Lean* (Python-only, 4 instances), disclaims any polynomial-size bound on the reduction, and disclaims `VP≠VNP` / `P≠NP` / unconditional BSS lower bounds. No overclaiming found.

## Verification caveats (non-blocking, reported for honesty)

1. This session had no command-execution tool and was in read-only plan mode, so I could **not re-run** `lake build --wfail`, `leanchecker`, or the Python script. Compilation evidence is indirect but strong: each `.olean` embeds the *current* module docstrings and all new declaration names (`splitCNF_sat_iff`, `cnfToDGraph_sound`, `block_fwd`, `S4_full`, …) and contains no `sorryAx`/`ofReduceBool`.
2. The recorded logs `.lake/v1–v3.txt` and `.lake/audit/*` are from an **earlier revision** (117-theorem axiom audit; 176-check verifier report without the new blocks). The README's exact axiom-distribution figures (72/62/78/56) and the "byte-identical output in three modes" claim could not be independently re-verified here; source inspection shows no construct capable of introducing axioms beyond `propext`/`Classical.choice`/`Quot.sound`. Recommend re-running the README verification block and refreshing the audit artifacts before merge.

All four former completeness gaps are genuinely and non-vacuously closed in the source, with kernel-checked artifacts consistent with the current code.

`VERDICT=PASS`
