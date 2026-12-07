# Brief: `scaffold-wc-opti` (Scaffold Private Team Repo `Foundation-0/wc-opti` — HALO Optimization Track / Play A)

## Mission
Scaffold the newly created private team repository **`Foundation-0/wc-opti`** with our clean, collaborator-ready HALO `opt-*` optimization ideas, brainstorming docs, verified links to our public SiliStack/Aletheia/Lean research, benchmark/verification protocols, and 3 starter GitHub Issues so our external team of researchers, hackers, and mathematicians (who bring their own Lean harnesses alongside Aletheia) can jump straight into GitHub discussion.

## Strict Safety, Privacy & Command Rules (`SOP-20`)
1. Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (bounded slices).
2. **Verify Repo Visibility First (Standalone `gh`):**
   - Run `gh repo view Foundation-0/wc-opti --json isPrivate,defaultBranchRef,nameWithOwner` standalone. Confirm `isPrivate == true` (this is an explicit private team repo created by the user!).
3. **ZERO LEAKS:**
   - **ZERO secrets, API keys, credit redemption codes, promo codes, invite links, or `unix_home_path` leaks!**
   - **ZERO references to private/unattributed `[REDACTED_EXCLUDED:peer_doc]` peer GDoc or private `[REDACTED_EXCLUDED:recon_ref]` recon!**
   - Every external link to our prior research MUST point ONLY to **verified live public repos (`isPrivate == false` checked via `gh`)** or public HF repos — verify each URL before writing so zero 404s or private links leak in!
4. **Standalone Git/GH Commands:** Run `git -C ... push` and `gh ...` standalone (no `&&`/`;`/`||`/`$(...)`). CPU-only, low RAM, `PYTHONDONTWRITEBYTECODE=1`.

## Sources to Ground On (Read Boundedly)
- `$HOME/Projects/expedition/scratch/PORTAL_374_WHITECIRCLE_HALO.md` (exact `whitecircle/halo@competition` `v1.3.0` mechanics, rubric, `<30m` rerun, 50-branch GitHub App 30-min tracking, `#267`, `FrozenBank` 9s/19s gap, `*-cpu16`, supported GPUs `H100/H200/B200/B300/RTX 6000 PRO`, `PyTorch 2.11 + cu130`, `Halo + Apache-2.0` split, cutoff `Dec 10 22:59 UTC`).
- Enumerate verified public repos under `Moissanite-Labs`, `Foundation-0`, `siliconcordat` (`gh repo list <org> --visibility public --limit 50 --json nameWithOwner,description,url`) so all links to SiliStack (`silitok`, `siliquant`, `weft`, `SiliKernels`, `HoloSphere`, `transverse-interp`), `Foundation-0/ground0` (`6,043` Pure-`Init` Lean 4.36.0 decls, `PR#4..#11`), `Foundation-0/continuum` (`sm86-workqueue-verifier` etc.), `Foundation-0/math0`, and `ahrazzle` HF models are 100% accurate!

## Files to Scaffold in `Foundation-0/wc-opti` (clone into `/tmp/wc-opti` or `$HOME/Projects/wc-opti` — use `$HOME/Projects/wc-opti` cleanly!)
1. `README.md`: Crisp team hub — HALO `opt-*` rubric (`35%` E2E geomean, `20%` Uniqueness / 30m GitHub App `<=50` branches, `15%` single-step, `15%` LoC/modularity, `15%` writeup), why our modular SiliStack + formal-verification approach wins, repo layout, branch discipline, and active Discussion Issue links.
2. `docs/BRAINSTORM_OPTI.md`: Concrete, high-leverage optimization attack directions (open for team debate & additions!):
   - **Kernel Fusion (`halo#267`):** `GluCombine.softcapped_silu` + 1-GEMM `[gate|up]` fusion (`<150 LoC` toggleable module).
   - **Cold/Recompute Gap Elimination:** `FrozenBank` cache (`9s / 19s` gap).
   - **CPU Pipeline Unblocking (`*-cpu16`):** `silitok` Arrow CPU tokenization & sequence packing.
   - **Target Architecture Focus (`opt-gemma`, `opt-inkling`, plus open team votes):** Gemma PLE/hybrid sliding window/softcapping + Thinking Machines `Inkling` (brand-new architecture, high Uniqueness!), `torch.compile(fullgraph=True)`, `cu130` kernels (`H100`/`H200`/`B200`/`B300`/`RTX 6000 PRO`).
   - **The "Whoa Factor":** `<150-LoC` toggleable speedup waterfall, exact numerical equivalence (`max|Δloss|`, `max|Δgrad|`), `20 Hz` NVML J/step telemetry, `sm_86`/SASS/workqueue static checks, and **Pure-`Init` Lean 4.36.0 equivalence/invariant proof certificates** (inviting cross-checking with collaborators' own Lean harnesses!).
3. `docs/PRIOR_WORK_AND_REFERENCES.md`: Curated, verified public links to our SiliStack, Lean (`ground0`/`continuum`/`math0`), `transverse-interp` (`8/8` arms), and `whitecircle/halo` (`v1.3.0`) anchors.
4. `docs/HARNESS_AND_BENCHMARK_PROTOCOL.md`: Reproducibility protocol, `<30m` rerun constraint, **GitHub App 50-branch budget** (how we name/merge/prune branches cleanly while preserving an authentic 30-min Uniqueness trail!), numerical parity kill gates, and cross-harness Aletheia × Collaborator Lean verification interface.
5. `docs/DAY1_TO_DAY8_ROADMAP.md`: Concrete Day 1–8 sprint schedule (`Dec 2 -> Dec 10 22:59 UTC`) & high-level compute/credit planning (provider names & GPU tiers only — ZERO redemption codes!).
6. `CONTRIBUTING.md` + `.github/ISSUE_TEMPLATE/opt_proposal.md` + `.github/ISSUE_TEMPLATE/ablation_report.md`: Welcoming, peer-to-peer GitHub-first collaboration guide.

## Starter GitHub Issues to Open on `Foundation-0/wc-opti`
1. `[Track & Hardware] Target Models (opt-gemma / opt-inkling / others), GPU Tier Allocation & 50-Branch GitHub App Strategy`
2. `[Brainstorm] Optimization Waterfall — GluCombine 1-GEMM (#267), FrozenBank Cache (9s/19s), silitok (*-cpu16) + Team Ideas`
3. `[Verification & Lean] Cross-Harness Equivalence Proofs & Numerical Parity Gates (Aletheia Pure-Init Lean 4.36.0 × Team Lean Harnesses)`

## Verification & Handoff (`SOP-17`)
1. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-opti" --safety-scan --include-host-hygiene` (must be 0 findings, 0 host path leaks, 0 secrets!).
2. Commit cleanly to `main` (check existing commits on `Foundation-0/wc-opti` first so we never clobber anything!) and fast-forward push (standalone `git -C "$HOME/Projects/wc-opti" push origin main`).
3. Open the 3 GitHub Issues cleanly (standalone `gh issue create`), save receipt (commit SHA + 3 issue URLs + file SHA-256s) to `$HOME/Projects/expedition/scratch/SCAFFOLD_WC_OPTI_RECEIPT.md`, and append a concise receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
4. In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + commit SHA + 3 issue URLs + `audit-check` verdict + receipt SHA) and `swarm_wait` in the same turn.
