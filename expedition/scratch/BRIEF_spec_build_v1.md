# Brief: `spec-build-v1` (Build & Verify Initial Results + Codebase in `Foundation-0/wc-spec` — HALO `ft-*` Play B)

## Mission
Build, locally verify (live Lean 4.36.0 kernel + `R1–R5` anti-reward-hacking oracle + `ground0` corpus pipeline!), and push the **initial working specialization codebase, real Day-1 fresh contamination-proof Lean 4.36.0 benchmark + zero-shot/baseline harness, collaborator Lean-harness adapter, and Modal/Nebius 3-seed AWS-retrainable `Halo 1.3.0` launcher** into the private team repo **`$HOME/Projects/wc-spec` (`Foundation-0/wc-spec`)** so our external researchers, hackers, and mathematicians can inspect real code + numbers and plug in their own Lean harnesses!

## Strict Safety, Hardware & Rule Guardrails (`SOP-20` / `K-06` / `H4`)
1. **CPU-ONLY LOCALLY (`K-06`):** `@fix-q129-3e` holds the local RTX 3080 right now. **DO NOT run CUDA/PyTorch GPU workloads on the local GPU!** Run pure CPU Python, live Lean 4.36.0 (`lean`/`lake`), and static verification only (`CUDA_VISIBLE_DEVICES=""`!).
2. **NO CLAUDE (`H4`):** Never invoke Claude on ML/RL/post-training/eval work.
3. **ZERO LEAKS:** Zero secrets, API keys, credit codes, `unix_home_path` leaks, `[REDACTED_EXCLUDED:peer_doc]` peer doc, or `[REDACTED_EXCLUDED:recon_ref]` notes. Confirm `isPrivate == true` on `Foundation-0/wc-spec`.
4. **Standalone Git/GH Commands (`SOP-20`):** Run `git -C ... push` and `gh` commands standalone (no `&&`/`;`/`||`/`$(...)`). `PYTHONDONTWRITEBYTECODE=1`.

## Concrete Deliverables to Build & Verify in `$HOME/Projects/wc-spec`
1. **Inspect `whitecircle/halo@competition` (`v1.3.0`) `ft-*` Harness Read-Only** (in `/tmp/halo-ref-spec`, clean up temp — never commit verbatim!):
   - Document exact `ft-*` config/API, `#340` loop-sample bug & clean fix, `BOS=2` tokenizer guard, `WhiteCircleScorer` (`#327/#322`, `5 req/s` pacing + clean offline Lean-oracle fallback while WhiteCircle credits are at capacity!), and AWS top-5 3-seed retrain contract in `docs/HALO_FT_AUDIT.md`.
2. **100% Contamination-Proof Fresh Lean 4.36.0 Benchmark & Anti-Reward-Hacking Oracle (`src/wc_spec/eval/`):**
   - `src/wc_spec/eval/fresh_lean_gen.py`: Deterministic, seed-parameterized (`seed_1`, `seed_2`, `seed_3` matching HALO's 3-seed eval!) generator of **fresh, never-before-seen Pure-`Init` Lean 4.36.0 proof obligations** across 4 difficulty tiers (T1: modular/Nat arithmetic & identities; T2: constructive `Int`/`Rat` algebra & inequalities; T3: list/finset/inductive structural theorems; T4: finite matrix/invariant-subspace / gauge-invariance lemmas). Zero Mathlib dependency (`Pure-Init`!), guaranteed solvable (with held-out reference proofs verified by live `lean` 4.36.0!), zero overlap with `ground0` training corpus!
   - `src/wc_spec/eval/lean_oracle.py`: Production-hardened **Lean 4.36.0 Kernel + `collectAxioms` Anti-Reward-Hacking Verifier (`R1–R5`)**:
     - Compiles candidate proof in an isolated temp file against `Pure-Init` Lean 4.36.0 (strict timeout, bounded memory),
     - Verifies exact theorem signature match (catches statement-mutating cheats!),
     - Runs `#print axioms` / `collectAxioms` banning `sorryAx`, `Classical.choice`, `Lean.ofReduceBool` (`native_decide`), `Lean.trustCompiler`, `unsafe`, `axiom`, `partial`, `implemented_by`, `opaque`, `set_option` hacks!
     - Ships **12+ domain-valid R5 adversarial reward-hacking tests** (each cheat attempts to fool the oracle and MUST be rejected!).
   - **RUN LIVE DAY-1 VERIFICATION ON CPU TODAY:** Generate 3 fresh eval seeds (e.g., `3 x 40 = 120` fresh theorems), verify `120/120` held-out reference proofs PASS live Lean 4.36.0 + `0` forbidden axioms, verify `12/12` R5 reward-hacking attacks are CAUGHT (`0%` false-pass rate!), and record real throughput (`verifications/sec`) in `results/DAY1_LEAN_BENCH_AND_ORACLE.md` & `results/day1_eval_metrics.json`!
3. **Collaborator Lean-Harness Adapter (`src/wc_spec/harnesses/`):**
   - Clean, typed protocol (`LeanHarnessAdapter`) + working `AletheiaPureInitAdapter` so our teammates can plug their own Lean harnesses (tactic generators, search trees, Mathlib or Pure-`Init` verifiers, reward shapers) into the exact same eval + RLVR reward loop in `<50 LoC`!
4. **Zero-Leak `ground0` SFT / RLVR Corpus Builder (`src/wc_spec/data/build_ground0_corpus.py`):**
   - Extracts clean `(theorem_statement, context, verified_proof)` pairs directly from our local public `Foundation-0/ground0` / `continuum` / `transverse-interp` Lean files (check local checkout or public GitHub — strictly zero private data!), enforces strict AST/hash/n-gram disjointness (`0` leakage) against all 3 fresh eval seeds, and records real Day-1 corpus stats (declaration counts, token length distribution, tier balance) in `results/DAY1_CORPUS_STATS.md`!
5. **Cloud 3-Seed `Halo 1.3.0` Fine-Tuning Launcher (`infra/modal_ft_train.py` + `src/wc_spec/train/halo_guards.py`):**
   - Ready-to-run **Modal (`H100/H200/B200`) / Nebius / AWS-retrainable** 3-seed SFT + RLVR launcher for `ft-gemma` & `ft-inkling` incorporating `#340` loop-sample fix, `BOS=2` guard, `W_white`/spectral LoRA option, optional paced `WhiteCircleScorer` (gracefully optional while WC credits are at capacity), and `--dry-run` local validation!
6. **Deterministic Tests & Hygiene (`tests/test_spec_v1.py`):**
   - `3x -I -B` bit-identical PASS covering fresh benchmark generation, live Lean 4.36.0 oracle + `12/12` R5 anti-cheat controls, `0`-leak disjointness, adapter protocol, and `halo_guards`!
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-spec" --safety-scan --include-host-hygiene` (0 findings/leaks, 0 binaries/`.olean` committed!).
7. **GitHub Team Update:**
   - Push cleanly to `Foundation-0/wc-spec` `main`, post a crisp Day-1 status & results comment on **`Foundation-0/wc-spec#2`** (corpus + harness adapter) and **`Foundation-0/wc-spec#3`** (live Lean 4.36.0 benchmark + `12/12` R5 anti-cheat oracle results) inviting the team's feedback!
   - Save receipt to `$HOME/Projects/expedition/scratch/WC_SPEC_V1_RECEIPT.md` + append `verification/AUDIT_LOG.md`.

## Handoff (`SOP-17`)
In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + commit SHA + Day-1 Lean bench/oracle/corpus numbers + Issue `#2/#3` URLs + receipt SHA) and `swarm_wait` in the same turn.
