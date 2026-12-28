# Blinded Independent Audit — LOCAL42 Post-Transformer Deliverable

Auditor: independent adversarial review. Source tree untouched (read-only); all builds/tests ran in an isolated temp copy under a cache directory with zero GPU, bytecode writing disabled, threads capped at 2; temp copy removed after audit. Post-audit re-verification: source tree still 32 files, manifest 100% OK, zero bytecode caches.

## 1. Manifest & File Integrity — PASS
`sha256sum -c SHA256SUMS`: 31/31 OK, zero failures. Only unlisted file is SHA256SUMS itself (a manifest cannot self-hash); zero extra unverified files, zero `__pycache__`/`.pyc`/object files, zero `/home/` paths, zero secrets (grep hits were column names like `token`, not credentials).

## 2. Clean C++17 + Python Rebuild + Determinism — PASS
Fresh compile with `-O3 -std=c++17 -Wall -Wextra -Werror -ffp-contract=off`: zero warnings; C++ test binary passed. Full suite re-run from scratch: finite-difference gradient checks worst error 2.2834640844848764e-09 (limit 1e-6, matches claimed 2.284e-9 rounded up); NumPy-vs-C++ parity max 4.440892098500626e-16 (claimed 4.45e-16 rounded up); teacher fit MSE 0.1329175 -> 9.2429e-06 in 150 steps (claimed 0.132918 -> 0.00000924); tied cache 8,192 vs 16,384 bytes. Length sweep 16..4,096 reproduced bit-identical `sweep.csv` and `reasoning.csv`: 4,144/4,144 matches on all six tasks (pointer, S5, boundary, cycle-flip, rejection, decimal) in both engines; 4,136 trials above length 16. Corrupted-chain rejection confirmed 4,144/4,144. Benchmark audit: 16 rows, byte formulas (616L+1800 native; 8L^2 dense) and medians verified.

## 3. Adversarial Tamper & Negative Tests — PASS
Independent from-scratch oracle (300 random trials x 4 tasks x 2 engines, fresh randomness, no shared math code): zero mismatches — no hardcoded answers. Active tampering all detected: Python source edit -> verify exit 1; C++ source edit (+0.25 in gate) -> verify exit 1, also exit 1 under `python -O` (no bare-`assert` vacuous passes; zero bare asserts in tree); saved-CSV edit -> audit raises ValueError; `sorry` injected into Lean proof -> `lake build --wfail` fails. Malformed packets (bad permutations, out-of-range digits/hops/edges) all raise ValueError; corrupted demand bits yield valid=0.

## 4. Lean 4.37.1 Fresh Replay & Axiom Audit — PASS
`lake build --wfail` clean; `leanchecker --fresh -v Local42` replay passed. Single module, `import Init` only, zero `sorry`/`axiom`/`admit`/`native_decide`/`unsafe`/Mathlib. All 28 theorems print-axioms audited: only standard logical axioms (propext, Classical.choice, Quot.sound); zero custom axioms.

## 5. Mathematical & Claims Honesty — PASS
Every headline number independently recomputed and matched: 4,144 trials (8 per power of two, 1 otherwise, lengths 16..4,096), 4,136 extrapolation trials, 60 length-16 decoder sequences / 600 learned entries, native payload (16d+4k+88)L+8(7d+1), copy-control odds 30 giving 2/2 at 16 and 1/2 above, RoPE chord 6.03e-5 and gain 0.642 at lag 710, 58,232,972-parameter formula exact, 28 theorems. Honesty checks: README explicitly states scores measure program execution, not learned algorithms; distinguishes the learned S5 decoder from typed-record tasks; states supervision is supplied; docs state order-blindness and bounded-logit/margin hypotheses explicitly and disclaim them ("neither implies that every trained model fails these finite tests"); formalization limits (reals, diameter, margin bound, kernel-formula correspondence) explicitly excluded; training plan labeled as specification, future work. No overclaiming found.

## 6. Prose & Privacy Gate — PASS (one advisory)
Mandated gate script with `--dupes --strict` on all 4 markdown files: 0 failures, 0 warnings each. Zero em dashes, zero `.html` links, zero `/home/` paths, zero flagged campaign-ID patterns. Advisory (non-blocking): the training plan's evidence section cites workspace-relative internal study paths in lowercase form (e.g. `lpi392_...`, `weft_loom_pr61/...`) which the gate's hygiene patterns (uppercase hyphenated forms) do not cover; recommend scrubbing or generalizing these before public posting.

## 7. Ship-Readiness & Target Repo — PASS
Canonical target: `Moissanite-Labs/weft-loom`, folder `experiments/` (dated experiment-directory convention, e.g. `experiments/local42-post-transformer-graph-block-2026-12-27/`), posted as the reference implementation responding to issue #61 (graph-conditioned intelligence and reconfigurable neural inference), which this deliverable's training plan explicitly builds on. Not a fit for the kernels repo (no accelerator kernels claimed) or the math forge (Lean module is supporting evidence, not the primary artifact). Blockers: NONE — READY TO SHIP, with the Point 6 advisory above.

OVERALL VERDICT: PASS (7/7)
