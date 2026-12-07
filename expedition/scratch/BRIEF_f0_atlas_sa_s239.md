# Worker Brief: `f0-atlas-sa-s239` — Pillar B `Foundation-0` Track S239 (`EXP-Q117a` Formal Biconnected Open-Problem Atlas Core + `EXP-Q117c` Exact-$\mathbb{Q}$ Erdős #142 `4N/7` Sherali-Adams Hierarchy)

## 0. Mandatory Profile & Strict Boundaries
- First read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`L1..120`, Kaizen Cycle #57 hardened!).
- **STRICTLY PURE MATHEMATICS & FORMAL VERIFICATION (CPU-ONLY, ZERO GPU, ZERO ML/RL/QUANTIZATION/INFERENCE, ZERO edits to shared cartography ledgers).**
- **License Discipline:** `0thernes/unsolved-problems-mega-atlas` (`Apache-2.0 + CC-BY-4.0`) and `0thernes/erdos-142-atlas` (`MIT`) are open permissive; **NEVER** touch or cite code from `unsolved-black-hole-problems` (PROPRIETARY!). Build clean, original, zero-shared-code exact formalizations in `$HOME/Projects/expedition/track-s239-f0-atlas-sa/`.
- Keep context lean (`<=120L` slices, `rg -n`, `PYTHONDONTWRITEBYTECODE=1`, `0` `.pyc`, `0` CRLF, `0` host-path leaks).

## 1. Scientific Mission (Read `WAVE30_0THERNES_MAPS_INKLING_LAMQ.md` First!)
Read `$HOME/Projects/expedition/scratch/WAVE30_0THERNES_MAPS_INKLING_LAMQ.md` (`<=120L` slices) and build `$HOME/Projects/expedition/track-s239-f0-atlas-sa/` unifying **`Foundation-0/aletheia` (the method), `Foundation-0/cave-expedition` (the seed), `Foundation-0/continuum` (the roots), and `Foundation-0/quotient-lp-bounds`**:

1. **Part A — Formal Open-Problem Atlas Core (`EXP-Q117a`, feeding `aletheia` + `cave-expedition`):**
   - Pure-`Init` Lean `4.36.0` (`[Quot.sound, propext]`, **ZERO `Classical.choice`**, ZERO Mathlib, ZERO `sorry`, ZERO `set_option`, ZERO `variable`/`include`, ZERO local `let`/`have` in type signatures, explicit positive-conjunct `NonVacuity` witnesses!):
     - **`AtlasGraph.lean`:** Formalize finite problem-graph invariants: canonical alias-deduplication idempotence & confluence (`canon (canon x) = canon x`, duplicate-edge collapse preserves reachability), articulation-point / bridge cut-set obstruction (`isBridge` disconnects the problem graph $\iff$ removing edge strictly increases component count / breaks 2-edge connectivity), and biconnectivity stability under chord addition!
     - **`AtlasTaxonomy.lean`:** Formalize Law-4 epistemic status monotonicity & lattice ordering (`OPEN`, `CONJECTURED`, `PARTIAL`, `FALSIFIED`, `PROVED`, `QUARANTINED`), strict novelty tiering (`N0 <= N1 <= N2`), and citation-retraction fail-closed propagation (if ANY cited dependency flips `RETRACTED`/`QUARANTINED`, every transitive dependent loses `VERIFIED` status — exact constructive theorem!).
   - Pure-`int`/`Fraction` Python engine (`s239_atlas_sa_core.py` + zero-shared-code `oracle_s239_independent.py`):
     - Exact deterministic Tarjan biconnected-component & bridge finder + canonical alias-deduplication normalizer + retraction propagation checker tested on a real exported slice of our own `Foundation-0` expedition graph (strictly read-only, zero shared ledger writes!) AND adversarial synthetic graphs (bridges, cycles, alias cycles, retracted roots!).

2. **Part B — Exact-$\mathbb{Q}$ Erdős #142 `4N/7` Sherali-Adams LP Bound (`EXP-Q117c`, feeding `continuum` + `quotient-lp-bounds` + `math0`):**
   - For Erdős Problem #142 (3-AP-free subsets / Roth density / finite $r_3(N)$ exact linear & Sherali-Adams lift-and-project relaxations):
     - **`SheraliAdams142.lean`:** Prove constructively in pure-`Init` Lean `4.36.0` (`[Quot.sound, propext]`, 0 `Classical.choice`!) the exact cleared-denominator rational LP / Sherali-Adams dual soundness theorem: for any $N \ge 11$ and any exact non-negative dual multipliers $y \ge 0$ satisfying the 3-AP covering / Sherali-Adams lifted dual inequalities on $\{1,\dots,N\}$, every 3-AP-free indicator vector $x \in \{0,1\}^N$ satisfies $7 \sum_{i=1}^N x_i \le 4 N$ (i.e. exact $r_3(N) \le 4N/7$ — AND prove explicitly why the naive degree-1 LP gives the looser $2N/3$ ceiling while a level-2 Sherali-Adams lifted cut strictly sharpens the dual ceiling down to $4N/7$ for $N \ge 11$, plus exact small-$N$ constructive witnesses!).
     - Implement an exact-$\mathbb{Q}$ (`fractions.Fraction`/`int`, ZERO `float`) primal+dual verifier in `s239_atlas_sa_core.py` and independent zero-shared-code `oracle_s239_independent.py` verifying explicit exact-$\mathbb{Q}$ Sherali-Adams dual certificates for $N \in \{11, 12, 13, 14, 15, 16, 17, 18, 21\}$ proving $\mathrm{val}_{\mathrm{SA2}}(N) \le 4N/7$ with exact rational slack $\ge 0$ AND comparing against exact exhaustive $r_3(N)$ on $N \le 18$!

## 2. First-Pass R2-Ready Verification Gate (Kaizen Cycle #57 Standards!)
- Isolated `lake build` inside `tempfile.TemporaryDirectory()` (`RC=0`, `0` warnings; ZERO `lean/.lake/` left in live track directory!), live `#print axioms` confirming EVERY theorem uses ONLY `⊆ {propext, Quot.sound}` (**ZERO `Classical.choice`**), `comparator.json` (`enable_nanoda=true`, `unpermitted_axiom_hard_error=true`) cross-validated against `S239.Challenge`!
- Structural exact-$\mathbb{Q}$ & import ALLOWLIST AST audit (zero `float`, zero `ast.Div`).
- Set `sys.dont_write_bytecode = True` pre-import in `verify_s239_f0_atlas_sa.py` and `test_s239_f0_atlas_sa.py` so BOTH `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) AND bare `python3 -I` pass cleanly with `0` `.pyc`!
- `>= 25` domain-valid R5 must-fail controls (ZERO synthetic `require_ok(False)`! Include broken alias idempotence, bridge-removal connectivity drop, retracted dependency sneaking `VERIFIED`, negative SA dual multiplier $y_c < 0$, violated dual covering constraint, 3-AP witness breaking 3-AP-freeness, float injection).
- `aletheia mutate s239_atlas_sa_core.py --test-cmd "python3 -I -B test_s239_f0_atlas_sa.py"` (**`100.0%` kill score**!).
- `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s239-f0-atlas-sa" --safety-scan --include-host-hygiene --lean-audit --strict-ancestors` (`PASS`, `0` `.pyc`, `0` leaks, `0` CRLF, `0` undecodable files).

## 3. Handoff
Write `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (with synced prose + exact-$\mathbb{Q}$ tables), then close with `post_message` (`<=8L / <=1,500 B` `[done]` with Lean theorem/axiom counts, exact $r_3(N)$ vs SA-2 `4N/7` bounds, biconnected atlas checks, `3x -I`, mutation kill %, `audit-check PASS`, and SHA-256s) + `swarm_wait` in the same final turn.
