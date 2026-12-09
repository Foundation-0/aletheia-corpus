# Findings: Verified `SOP-23` Upstream Bug Reports Filed (`2026-12-09`, `$0` Spend)

- **Verdict:** **`2/2 FILED_PUBLIC`** as `@ahrazzle` (PI-approved `SOP-23`, strict `H4` zero-Claude, `apros` prose, isolated blinded read-only peer `PASS` on both, `$0.00` GPU spend). `gh` auth restored cleanly to `orda-aska`.

## 1. Live Public Upstream GitHub Issues
1. **`whitecircle/halo#460` (`OPEN`, `@ahrazzle`):** https://github.com/whitecircle/halo/issues/460
   - **Body:** `12,071 B`, SHA-256 `43aad46f395931a748345b42d53b9ce50683538991d31eb5c27fd950df21bb87`.
   - **Scope (`v1.3.1`, `main@b83f48e1` / `competition@f46dfdbb`, `0` `halo/` diffs):** (1) Attention TP (`tp_size>1`) & `EP+TP` (`layer.py:99-130`, `parallelize_attention.py:138-193`) lack `AgreeAcrossGroup`; (2) `EPGemma4MoELayer` (`gemma4.py:20-40`, `parallelize.py:50`) runs 4 sequential broadcasts/layer under ETP (2 redundant router outputs; `+5-6%` ETP2 step cost); (3) Liger `cross_entropy` (`cross_entropy.py:63-67`, `sft.py:186-195`) zeroes `-100` rows in `fp32` `outputs.logits` on `no_grad` eval (`compute_metrics` / `preprocess_logits_for_metrics`); (4) FP8 `"dequantize": true` (`quantization_routes.py:156-170,232-255`) bypasses warning and checks `shape[-2:] % block` only, admitting unpaired 3-D fused FP8 MoE banks unscaled; (5) SM90 H200 `Muse-Glimmer-30B` LoRA `hopper-1.3.1` vs `hopper-1.3.0` convergence shift (`-0.1587` vs `-0.16716`, base invariant; notes `backend_setup.py:46,163-182` cuDNN guard active in both & SM100-only `#435` GPU gate).
2. **`lamm-mit/FormalGen#4` (`OPEN`, `@ahrazzle`):** https://github.com/lamm-mit/FormalGen/issues/4
   - **Body:** `6,934 B`, SHA-256 `d38c0b6db39ffb52d40b95ba0705563005d5fd6197d0b36dffa5dea45b5f9803`.
   - **Scope (`main@84c9d2a5`):** (1) `formalgen/lean_static.py:429` (`docs/verification.md:16`) `nonempty_O*` existential empty-fiber vacuity bug with standalone Lean 4 reproducer (compiled cleanly under local `lean 4.36.0`; `10/11` empty fibers / `9/10` target violations passing) + fiberwise `∀ p : O0, ValidParameters p → ∃ x, ValidO_k p x` witness-transport fix; (2) exact-$\mathbb{Q}$ Schur-complement concavity identity ($Q_{66}^*=55300/19149$ GPa, $+10.26$ MPa at $16.26^\circ$, $2.46\times\to 3.355\times$ at $\frac{1}{2}Q_{66}^*$) & Timoshenko crossover $(L^*)^2=163075/4843\Rightarrow(\ell/r_o)^*\approx 5.8028$ (`SI Table 3` $\chi(5)=0.958<1$, $\gamma\approx 2.46$).

## 2. Duplicate, License, `CONTRIBUTING.md` & Blinded Peer Verification
- **`whitecircle/halo`:** `isPrivate: false`, `isArchived: false`, `license: Other` (`Apache-2.0` + `$20M` TaaS Terms), `CONTRIBUTING.md` + `bug_report.md` followed strictly (`[bug]` title, Halo Competition checkbox ticked, issue-first `/approve` gate respected — `0` PRs opened, `0` benchmark-score loopholes). Checked `#448`, `#435`, `#250`, 40 recent issues & 30 PRs: `0` duplicates.
- **`lamm-mit/FormalGen`:** `isPrivate: false`, `isArchived: false`, `Apache-2.0`, no `CONTRIBUTING.md`. Checked all issues (`#2`) & PRs (`#1`, `#3`): `0` duplicates.
- **Blinded Independent RO Verification (`ext_worker_run.py --read-only`, non-Claude `vibe`, `0` vendor/CLI names in prompts):**
  - `ISSUE_WHITECIRCLE_HALO.md`: **`VERDICT: PASS`** (`95.5s`, every cited file/line verified against `f46dfdbb`; 3 minor citation/heading nits tightened pre-post).
  - `ISSUE_FORMALGEN.md`: **`VERDICT: PASS`** (`161.7s`, every line citation, Lean 4 proof, Schur identity on 82 random rational SPD mixtures, and Timoshenko exact rationals independently verified).

## 3. Privacy, Hygiene & Queue Teardown Receipt
- **Zero-Leak Scan (`python3 -I -B` regex gate pre-post):** `0` hits across both drafts (`0` internal IDs, `0` private repo/track/dataset slugs, `0` raw home paths, `0` secrets, `0` vendor/CLI names).
- **Auth & Queue:** `gh auth switch --user ahrazzle` -> filed `#460` & `#4` -> restored `gh auth switch --user orda-aska` (`Active account: true` verified). Updated `cartography/UPSTREAM_PR_QUEUE.md` (`§4` summary, `whitecircle/halo`, `lamm-mit/FormalGen`) to `FILED_PUBLIC` with live URLs.
- **Clean Teardown:** Deleted `$HOME/.cache/aletheia-snaps/upstream_sop23_audit/` cleanly (`rmdir` verified), `PYCACHE=0`, `chabi=0`, `H4` (`0` Claude), `$0` GPU spend.
