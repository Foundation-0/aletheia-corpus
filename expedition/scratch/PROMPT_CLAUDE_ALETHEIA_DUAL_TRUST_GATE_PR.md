Task: Ship a self-contained Pure-Init Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-Z/Q Python verifier PR to `Foundation-0/aletheia` under `studies/dual-trust-release-gate/`.

### Scientific Scope (Clean-Room Pure-Init Formal Verification & Release-Policy Algebra — ZERO ML/RL)
Formalize a **zero-axiom (`[]`) Pure-Init** dual-trust-ledger, three-valued fail-closed release-gate algebra for formal proof artifacts (motivated by the dual logical-axiom / execution-boundary separation and exported-vs-private replay accounting of `arXiv:2612.17783`, while strictly strengthening the decision kernel to `[]` axioms — zero `propext`, zero `Quot.sound`, zero `Classical.choice` — and extending it with risk-tiered verification levels and breakthrough-cascade monotonicity; ZERO third-party code copied!).

### Workspace & Git Hygiene (STRICT)
1. Clone `https://github.com/Foundation-0/aletheia.git` into `$HOME/.cache/aletheia-work/aletheia_dual_trust_lean` (NEVER `/tmp` tmpfs, NEVER SSH).
2. Configure git identity: `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
3. Create branch `studies/dual-trust-release-gate` from `main`.
4. Inspect existing Lean studies in `Foundation-0/aletheia` (check `studies/` or `lean/` on `main`) so `lakefile.lean`, `lean-toolchain` (`leanprover/lean4:v4.36.0`), `README.md`, `SHA256SUMS`, and conventions match cleanly.
5. ZERO internal IDs (`LPI-*`, `EXP-*`, `Portal 68*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/` host paths, ZERO AI/model/CLI names or `Co-Authored-By` trailers anywhere.

### Required Formalization Modules (Pure-Init `v4.36.0`, `0` Mathlib, `[]` Axioms!)
Organize under `studies/dual-trust-release-gate/DualTrustGate/`:
1. **`Types.lean`:**
   - Three-valued `Outcome := passed | failed | inconclusive` (with strict total precedence `failed > inconclusive > passed`).
   - Dual trust ledgers:
     - `LogicalAxiom` (`propext`, `quotSound`, `classicalChoice`, `sorryAx`, `customAxiom`) & `AxiomPolicy` (`pureInit`, `standardLean`, `custom`).
     - `ExecBoundary` (`implementedBy`, `externDecl`, `unsafeDecl`, `partialDecl`, `initHook`, `ctorIdxImplShapeVerified`).
     - `ReplayView` (`privateView`, `exportedView`) & `BuildStatus` (`clean`, `buildError`, `timeoutOom`).
     - `RiskTier` (`v0Mech`, `v1Light`, `v2Full`) & `ReleaseProfile` (required checks, permitted axioms, permitted execution boundaries, whether exported-view replay is allowed on OOM fallback, whether pre-import `initialize` scan passed, whether pre/post spec digests match).
     - `Evidence` record capturing exact deterministic gate observations.
2. **`Policy.lean`:**
   - Pure computable `decide : ReleaseProfile -> Evidence -> Outcome` implementing fail-closed evaluation:
     - Immediate `failed` on any forbidden logical axiom (`sorryAx`, unauthorized `classicalChoice`/`propext`/`quotSound`/`customAxiom`), any forbidden execution boundary (including unverified `implementedBy`/`externDecl`/`unsafeDecl`/`partialDecl` or failed pre-import `initialize` scan), spec digest mismatch (`preSpecDigest != postSpecDigest`), or build error.
     - `inconclusive` on missing/incomplete evidence, unverified replay, or `timeoutOom` without approved `exportedView` replay completion.
     - `passed` if and only if ALL required checks succeed, BOTH ledgers are clean under policy, spec digests match, and replay succeeded in an admissible view.
3. **`Theorems.lean` (`>= 40` Pure-Init `[]` theorems!):**
   - **Soundness (`passed_iff`):** Exact `Iff` characterization of `decide p e = .passed`!
   - **Fail-Closed Non-Bypassability:**
     - `sorry_always_fails`, `spec_mismatch_always_fails`, `init_hook_always_fails`, `forbidden_exec_boundary_always_fails`, `unverified_implementedBy_fails`, `pureInit_rejects_classicalChoice`, `pureInit_rejects_propext`, `pureInit_rejects_quotSound`.
   - **Dual-Ledger Orthogonality:**
     - Clean logical axioms (`[]`) NEVER mask a forbidden execution boundary (`implementedBy`/`extern`/`unsafe`/`partial`/`initHook`), and clean execution boundaries NEVER mask a forbidden logical axiom.
   - **Shape-Verified `ctorIdx._impl` Narrow Allowlist Theorem:**
     - Allowing `ctorIdxImplShapeVerified` strictly does NOT admit arbitrary `implementedBy`, `externDecl`, `unsafeDecl`, or `initHook`.
   - **Replay-View Conservativity & Monotonicity:**
     - Private-view replay passing always satisfies exported-view-admissible policies; exported-view fallback NEVER waives logical-axiom, execution-boundary, or spec-digest failures.
   - **Profile Strictness & Risk-Tier Monotonicity (`v0 <= v1 <= v2`):**
     - Tightening policy (`Profile.stricter p1 p2`) preserves `failed` and never upgrades `failed`/`inconclusive` to `passed` (`decide p2 e = .passed -> decide p1 e = .passed`).
   - **Evidence Monotonicity & Idempotent Composition:**
     - Combining two `Outcome` values via fail-closed meet (`Outcome.combine`) forms a bounded commutative idempotent monoid (semilattice) with top `passed` and absorbing element `failed`!
   - **Red-Team Fixture Matrix (`RedTeam.lean`):**
     - Formalize a concrete suite of `>= 12` adversarial red-team attack fixtures (e.g., `sorryAx` smuggling, `implemented_by` backdoor, `extern` FFI hook, `initialize` pre-import side effect, post-build spec mutation, `Classical.choice` under Pure-Init, OOM replay without fallback, partial-function hiding, etc.) and prove `decide` rejects EVERY attack (`[]` axioms)!
4. **`Audit.lean`:** Verify `#print axioms` is strictly empty (`[]`) for every exported theorem.

### Required Python Exact Verifier & Verification Gates
1. Write standalone deterministic Python reference verifier `studies/dual-trust-release-gate/verify_dual_trust_gate.py` (0 bare `assert`s, exhaustive finite state-space cross-check + all red-team fixtures + algebraic monoid laws + risk-tier monotonicity, deterministic JSON cert).
2. Run 3x parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — bit-exact SHA-256 match, `0` failures.
3. Build and verify Lean under `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/aletheia_dual_trust_lean/studies/dual-trust-release-gate" && lake build'`
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/aletheia_dual_trust_lean/studies/dual-trust-release-gate" && lake env "$HOME/.local/bin/leanchecker" --fresh DualTrustGate'`
   - Confirm `0` warnings, `0` `sorry`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`.
4. Generate & check `SHA256SUMS` (`sha256sum -c SHA256SUMS`), run `$HOME/.local/bin/aletheia audit-check` (`PASS`).
5. Push branch `studies/dual-trust-release-gate` (`git push -q -u origin ...`) and open PR via `gh pr create --body-file - <<'EOF'` in clean, direct technical prose (British/natural register, zero hype, zero internal IDs, zero AI mentions).
6. Immediately remove `$HOME/.cache/aletheia-work/aletheia_dual_trust_lean` post-PR.
7. Write compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/aletheia_dual_trust_gate_pr_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=...`, `AXIOMS_NONEMPTY=0`, `LEAN_WARNINGS=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
