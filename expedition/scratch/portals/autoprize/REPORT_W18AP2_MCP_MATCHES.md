# W18-AP2 — Read-Only Direct-Match Check vs `mcp.autoprize.org/mcp` (LPI-221)

**Date (UTC):** 2026-12-21 · **Mode:** strictly read-only MCP tools (`initialize`, `tools/list`, `search_problems`, `recently_solved`) · **Writes/submissions: 0** (`report_attempt` and every write endpoint never called).

## 1. Verified holdings inventory (from local files only — zero hallucination)

| Holding | Artifact | Verification status |
|---|---|---|
| math0 formal-conjectures track: **153 Lean-verified results**, incl. Erdős problems **10, 142, 319, 367, 409, 723, 750, 775, 816, 834, 835, 1000, 1008, 1010, 1026, 1048, 1098, 1119, 1121, 1136, 1148, 1180, 1193** (23 problem numbers; each proof is the specific variant/part titled in `CONTENTS.md`, checked syntactically against google-deepmind/formal-conjectures @ `c77fdd44`) | `repos/math0/results/erdos*`, `repos/math0/lean/Math0/ErdosProblems/*`, `CONTENTS.md` | **VERIFIED** (Lean kernel, math0 merge rule) |
| **112 OEIS conjecture results** (`results/oeis-*`: A195249, A083020, A090905, …) | `repos/math0/results/oeis-*` | **VERIFIED** |
| `strassen-spectrum-dsi` (292 pure-`Init` Lean 4.36.0 decls), `series-parallel-resistance-lean` (31 thms) | `repos/math0/packages/*` | **VERIFIED** |
| `certs/` collections (algebra, number-theory, …) | `repos/math0/certs/*` | certificate repos |
| Erdős #936/#977/#935/#367 "closures" | `plasma-ai/erdos` claim issues #76–#80, `math0#190` (abc-erdos-closures) | **NOT verified/merged** — claim PRs await maintainer; `math0#190` OPEN; #977 had a review strike |
| Effective Silverman/Hall/Pillai/**Brocard** bounds | `math0#196`, `studies/effective-abc-bounds/` | PR **OPEN**, unmerged; does not settle Brocard's conjecture |
| **Fermat–Catalan / Beal** | `FermatCatalanBeal.lean` | **DROPPED** (prior art found) — no artifact |
| **BSD** | `1337isnot1337/bsd-further` | repo self-declares "Verification is incomplete" — **no verified artifact** |
| **Collatz / Goldbach** | — | **No verified artifact exists in corpus** (grep of `repos/math0`, `repos/f0`, `repos/continuum`, ledger: prose mentions only). W18-AP1's listing of these as verified holdings is **not supported** by local files. |

## 2. MCP registry queries (read-only)

Session-based JSON-RPC to `https://mcp.autoprize.org/mcp`. 9 logical read operations (initialize, tools/list, 6× `search_problems`, 1× `recently_solved`); 25 HTTP requests total including session-setup retries and one parser-fix re-issue. Full responses saved in `raw/mcp_search_results.json`.

| Registry problem (queried via search) | Registry status | Our verified artifact | Match quality | Reporting warranted? |
|---|---|---|---|---|
| `wikipedia/CollatzConjecture#collatz_conjecture` (+ `#no_nontrivial_collatz_cycles`) | **open** | none (no verified Collatz solve in corpus) | **NO_MATCH** | No |
| `wikipedia/GoldbachConjecture#goldbach` (ternary: solved/Helfgott) | **open** | none | **NO_MATCH** | No |
| `millennium/BSD#strongBSD`, `#weakBSD` | **open** | `bsd-further` work, self-declared incomplete | **NO_MATCH** | No |
| `wikipedia/BrocardConjecture#brocard_conjecture`, `#large_n` | **open** | effective Brocard bounds via abc (`math0#196`, PR OPEN, unmerged; does not settle the conjecture) | **NO_MATCH** (partial advantage at most, and unmerged) | No |
| `wikipedia/FermatCatalanConjecture#fermat_catalan` | **open** | `FermatCatalanBeal.lean` dropped (prior art) | **NO_MATCH** | No |
| Erdős search (40 hits: `erdos-61`, `-375`, `-17`, `-1052`, `-106` solved, …) | mixed open/solved/independent | our 23 verified Erdős problem numbers | none of our numbers appeared in returned results; individual `check_problem` not possible within the ≤25 read-call budget | No action |
| `recently_solved` (40: erdos-1064, -652, -1069, -1079, -372, -549, -575, -656, -882, -1118, -210, -118, -446 solved; ~20 `conflict`) | solved/conflict | — | none of our holdings in the list | No |

## 3. `unsolved_full.json` scan (2,185 open Lean 4.36.0 specs)

- Composition confirmed: **2,180 Linux Kernel Verification + 5 non-kernel** (Raft, PBFT, red-black delete, k-limb Montgomery REDC, TLS 1.3 Dolev-Yao).
- 302 crypto/bit-vector/modular specs found by keyword scan — **all are Linux-kernel C-code verification specs** (X25519 clamping, Twofish/SM4/AES/MD5/SHA/GHASH bijectivity, eBPF tnum, …).
- Corpus overlap: **none**. No OS-kernel verification effort, no Curve25519/X25519 formalization, no Montgomery REDC formalization exist locally (math0 "montgomery" grep hits are Number-Theoretic-Sieve/primality C code, not kernel curve arithmetic).
- **Genuine shortcuts found: 0.** Honest tag: the 5 non-kernel specs remain SKIP (consistent with W18-AP1); the kernel specs are out of corpus scope.

## 4. Verdict

**0 EXACT_SOLVE, 0 PARTIAL_ADVANTAGE, 0 ALREADY_SOLVED_IN_REGISTRY overlaps. No registry problem matches a verified holding. Nothing is warranted for reporting, even upon PI sign-off.** Two honesty corrections to W18-AP1: (a) Collatz/Goldbach/BSD are *not* verified holdings in our corpus; (b) the Erdős #936/#977/#935 "closures" are unmerged claim issues, not verified solves.
