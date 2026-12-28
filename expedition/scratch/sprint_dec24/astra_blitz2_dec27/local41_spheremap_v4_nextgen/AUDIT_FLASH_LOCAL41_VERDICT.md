# Blinded Independent Audit — SphereMap v4 Deliverable

Auditor: independent adversarial review. Source tree read-only throughout; all builds/tests ran in an isolated temp workspace (since removed); zero GPU; source tree re-verified untouched after audit (29/29 SHA256 OK).

## 1. Manifest & File Integrity — PASS
`sha256sum -c SHA256SUMS`: 29/29 OK, exit 0. Zero extra files (only SHA256SUMS itself, expected), zero `__pycache__`/`.pyc`, zero `/home/` paths, zero secrets/credentials in any file.

## 2. Clean Rebuild & Benchmark Reproduction — PASS
Fresh venv (NumPy 2.5.5, matching recorded env; the README's fallback venv path does not exist on this host — see point 5). `verify.sh` exit 0: C++17 `-O3 -Wall -Wextra -Werror` builds clean, 9/9 CPU test groups pass, cross-language check 307,200 weights max abs err 3.98e-13. Fresh `benchmark.py --reps 12`, `blocks.py`, `phase_control.py` reproduce `paired.csv`, `summary.json`, `blocks.json`, `phase.json` **bit-identical**. All 20 arms match recorded values; 9,600 rows = 480 matrices x 20 arms. Headline numbers independently confirmed: v3 baseline 0.8066%, v4 LUT-4 0.6266% (−22.3%), v4 mixed-4 0.5861% (−27.3%), v4 mixed-3 2.2002%, LUT-3 2.3580%, LUT-2 8.6299%; wins 480/480 for LUT-4 vs v3 and mixed-4 vs v3; mixed-4 vs LUT-4 355/480; LUT-3 vs v3 0/480 — all match docs.

## 3. Adversarial Tamper & Negative Tests — PASS
Corrupted `paired.csv`, `summary.json`, `calibration.json` each make `audit.py` exit 1 with explicit errors (moment mismatch / allclose violation). Bit-stream flip, truncate, bad magic, append all rejected (CRC/header); a CRC-valid insider meta-word tamper is caught by semantic validation ("unsupported 5-bit panel"). Codebook radius tamper in `sphere.py` fails the cross-language byte-equality test. Injected `sorry` makes `lake build --wfail` exit 1. Zero bare `assert` statements; full suite passes under `python3 -O` and tampered inputs still raise ValueError under `-O`. No vacuous passes found.

## 4. Lean 4.37.1 Fresh Replay & Axiom Audit — PASS (2 advisories)
Single module `SphereMap`. `lake build --wfail` exit 0; fresh replay exit 0. `import Init` only; exactly 23 theorems; zero `sorry`/`axiom`/`native_decide`/Mathlib; lake manifest has zero dependencies. `#print axioms` on all 23 theorems: only `propext`, `Classical.choice`, `Quot.sound` — no `sorryAx`, no custom axioms. Advisory A: recorded `results/lean.txt` contains the line "Fresh replay passed.", which the installed checker does not emit (it prints only the replay banner; exit 0 verified genuine — log line not verbatim-reproducible). Advisory B: the fresh-replay checker alone exits 0 even on a `sorry`-tainted olean (tested); the effective tripwires are `--wfail` plus source grep, both verified working.

## 5. Mathematical & Claims Honesty — FAIL
Every numeric headline claim in README.md/BENCHMARK.md verifies against reproduced data; scope honesty is good (synthetic-only stated repeatedly; "Production checkpoints, device speed and language-model quality remain untested"; MATHEMATICS.md has an explicit formal-boundary section disclaiming IEEE/encoder/empirical coverage). FAIL reason: internal lowercase workspace paths leaked into public docs — BENCHMARK.md:37-39 lists three `sprint_dec24/...` source paths, and README.md:58 embeds an internal venv path (`portal_dec26_openevidence_meridian/.venv_fulcrum`) that also does not exist on this host, so the documented reproduce fallback is broken.

## 6. Prose & Privacy Gate — FAIL
`verify_apros_gate.py --dupes --strict`: all 4 markdown files PASS, 0 failures, 0 warnings; zero campaign IDs, zero `/home/` paths, zero em dashes. FAIL reason: the mandated slug grep finds `sprint_dec24` x3 in BENCHMARK.md and the internal portal path in README.md (the gate script does not scan for lowercase slugs); additionally POST_PAUSE_GPU_BENCH_SPEC.md:36,53 contain two external `.html` documentation links against the stated zero-`.html`-links criterion.

## 7. Ship-Readiness & Target Repo — BLOCKED
Canonical target confirmed: **Moissanite-Labs/quant** (local `siliquant` checkout), `experiments/` folder, following the existing cross-silicon LUT bridge precedent (upstream PR #219, `experiments/cross-silicon-lut-q15-16-bridge/`); device-kernel portions may follow to **Moissanite-Labs/kernels** (local `silikernels`). Blockers before any public ship: (1) scrub all internal workspace paths/slugs from BENCHMARK.md and README.md (points 5-6); (2) fix or remove the nonexistent venv fallback in README.md; (3) resolve the two `.html` links per the prose rule. Advisories: reconcile the `results/lean.txt` replay line with actual checker output; document that `--wfail` + source grep (not the replay checker alone) is the sorry tripwire.

Technical content itself is sound: manifests, reproduction, tamper resistance, and formal verification all pass cleanly. The deliverable is blocked solely on privacy/prose hygiene leaks, not on engineering quality.

OVERALL VERDICT: FAIL (4/7)
