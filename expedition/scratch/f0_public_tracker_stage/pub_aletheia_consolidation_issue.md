Three distinct lines of `aletheia` have drifted apart over the past two weeks, leaving verified verification gates on `main`, active CLI guards on local branches, and operational safety tooling outside the repository without a single tagged release uniting them.

### Current state across the three lines

1. **`main` (`5fd1a24`, 1 Dec 2026) — merged gates, no tagged release**
   - Includes `research-verify` (`#136`), constructive axiom-profile / non-vacuity / comparator gates (`#140`), exact integer/Fraction Bareiss LDLᵀ and diagonally-dominant PSD certification (`#141`), biconnected atlas retraction propagation (`#142`), and reciprocal upstream contribution gates (`#143`), alongside `gate-v2`, `calculus`, `diagnose`, `safety-scan`, `twin-check`, Lean `--strict-ancestors`, and the token-stream / guillemet firewall (`lean_r13b.py`).
   - Has zero GitHub Releases and zero SemVer version tags (only the archival tag `preserve/ground0/aletheia-verification-method`).

2. **Unmerged verification-engine and guard branches**
   - A standalone velocity-engine verification study (`studies/velocity-engine/`: `VelocityBounds.lean`, `fast_mutate.py`, `preflight.py`, `trust_core.py`, and its standalone verifier) exists on a separate development branch and has not yet been opened as a pull request against `main`.
   - Active CLI hardening (confirmation-stall detection, premature-closure rescue checks, and updates to `diagnose.py`, `claim_witness.py`, `flow_audit.py`, `magnetic_field_v21.py`, and `zone_b_fuzzer.py`) overlaps partially with open PR `#146` while diverging from `main`'s post-Nov-29 merges (`#136`, `#140`–`#143`), so live CLI checkouts currently miss `research-verify` and the Dec 1 gate modules.
   - Operational host-safety and worker-runner scripts (`host_resource_guard.py`, bounded external-runner wrappers, and model-routing guards) are running in daily use outside this repository and are neither version-pinned nor tested under `aletheia`'s CI.

3. **Open PR and review backlog**
   - **Nine open pull requests:** `#146` (citation witness, strict PDF airlock, Lean 4.36.0 guards), `#145` (draft history-of-science domain pack), `#139` (incremental Z-set, CoC differential kernel, LDLT/BF16/Freivalds gates), `#138` (RLVR information-theoretic bounds + 20 Pure-`Init` Lean theorems), `#131` (exact prior-tilt and reciprocity operators), `#130` (context lifecycle and cold-cache hygiene), `#109`, `#107`, and `#96` (dual Chow matroid tomography + 24 Lean theorems).
   - **Open follow-up issues linked to merged/open work:** `#118`, `#119`, `#127`, `#134`, `#135`, `#137`, and `#144`.

### Proposed consolidation sequence

- [ ] **Step 1 — Reconcile live CLI guards with `main`:** finish review of `#146`, fold the `diagnose` / `claim_witness` / `flow_audit` / `zone_b_fuzzer` hardening onto current `main` (`5fd1a24`), and retire stale pre-Dec-1 checkouts (including older `85830ca` clones).
- [ ] **Step 2 — Upstream standalone verification & resource-guard tooling:** open clean, CI-tested PRs for the velocity-engine preflight / fast-mutator / trust-core modules and `host_resource_guard.py` (with isolated `python3 -I -B` tests).
- [ ] **Step 3 — Triage open PRs (`#96`–`#146`) and close resolved follow-ups:** confirm which open study PRs still merge cleanly against `main` and resolve `#118`, `#119`, `#127`, `#134`, `#135`, and `#137`.
- [ ] **Step 4 — Cut the first tagged SemVer release:** publish a tagged GitHub Release (`v2.1.0` or `v2.2.0`) with a verified wheel/sdist, changelog from `13bd9fe` through consolidation, and pinned `aletheia audit-check` CLI contract.
