# Risk-Tiered Verification Protocol (`V0` / `V1` / `V2` — `SOP-26` / `LPI-94`)

> **Core Principle:** Scale *extra LLM audit overhead* strictly to **risk and irreversibility**, while keeping **Laws 1–5**, **`H4`** (`0` Claude on RL/ML/arch/quant/kernels/HALO/Meta/WSP), **`PRIV=0`**, **`apros`** (`SOP-24`), and **deterministic mechanical verification gates** 100% intact across every tier.

---

## 1. Systemic Root Cause (`SOP-26` / `LPI-94`)

Running heavy cross-family blinded LLM audits (`V2`) on every pull request — including PRs targeting repositories that already enforce upstream maintainer or branch-protected review prior to merge (such as `1337isnot1337/alpoge-lean-deobfuscated` and our 6 branch-protected public org repos) — introduces redundant latency, saturates the external CLI pool (`K-06`, max `3` concurrent peers), and slows delivery relative to direct solo PR throughput without improving deterministic correctness.

The systemic fix separates **deterministic mechanical verification** (always mandatory, fast, reproducible, `0` extra LLM calls) from **additional LLM peer audit** (allocated strictly by risk tier `V0` / `V1` / `V2`).

---

## 2. The Three Verification Tiers

| Tier | Extra LLM Audit | Target Scope | Mandatory Author Mechanical Gate (Non-Negotiable) | Shipping Action |
|---|---|---|---|---|
| **`V0` — Deterministic-Only 1-Pass Direct Ship** | **`0` extra LLM audits** | PRs to repos with external/upstream or branch-protected review before merge: `1337isnot1337/alpoge-lean-deobfuscated`, our 6 branch-protected public org repos (`Foundation-0/*`, `Moissanite-Labs/*`, `siliconcordat/*`, `aska-physical/*`, `Proven-Commons/*`, `ahrazzle/*`), and doc/guide/translation/chore PRs. | Run all applicable deterministic checks in 1 pass: repo suite (`scripts/check.py` / `pytest` exit `0`), `3x -I` exact verifier/citation checks (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` mismatches, `0` bare `assert`s), `lake build` + `$HOME/.local/bin/leanchecker --fresh` `RC=0` (serialized via `K-06` Lean pool) + `#print axioms` when Lean is touched, `$HOME/.local/bin/aletheia audit-check <target> --safety-scan` `PASS` (`0` secrets, `0` host paths, `PRIV=0`), `apros` (`SOP-24`) prose pass, & honest `Law 4` scope. | Open PR directly in **1 pass**. Maintainer / branch-protected review provides downstream scrutiny. |
| **`V1` — Fast Light Sanity (`<= 120s`)** | **1 fast light/flash RO pass (`<= 120s`)** | Standalone mid-stakes internal artifacts without immediate maintainer PR review: internal memos, Stage-2 draft reports, convergence weaves, early pre-freeze paper drafts, or non-spend standalone scripts. | All applicable `V0` mechanical gates **plus** one `<= 120s` RO sanity check by a fast/light model: `muse-ember-1.1`, `opencode/subq-savant-1.4-free` (`low`), `vibe --thinking low`, `hermes :free`, or (strictly pure-math / `alpoge` / non-RL ONLY per `H4`!) Haiku/Sonnet `--effort low`. **ZERO** frontier Gemini (`SOP-11c`/`K-14`), `gpt-6.3-astra`, or `claude-opus-5-5`. | Fix concrete findings directly in `<= 1` round; log concise receipt; no audit ping-pong. |
| **`V2` — Full Heavy Cross-Family Blinded Peer Audit** | **Full blinded cross-family RO audit** | Strictly reserved for high-stakes, irreversible, public flagship, or spend milestones: (1) public AlphaXiv/arXiv papers (`SOP-29` `B3`/`B4`); (2) public Hugging Face releases (`SOP-13`, `ahrazzle/*`); (3) frontier novel breakthroughs (`B3`/`B4` / flagship Palomar Registry mints); (4) paid cloud/GPU/API spend gates (Modal H200, Brev, paid APIs); (5) uninvited 3rd-party code PRs (`SOP-23` / `SOP-11b` Lane 2, + explicit PI sign-off). | All `V0` mechanical gates **plus** isolated read-only cross-family blinded audit (`0` model/vendor/CLI names in prompt, independent zero-shared-code exact verifier where applicable, `verification/reports/BLIND_AUDIT_*.md` report, `verification/AUDIT_LOG.md` row, `0` blocking findings before ship/spend). | Ship / publish / spend ONLY after `PASS` (`0` blocking) + required PI sign-off (`SOP-11b` Lane 2). |

---

## 3. Tier Routing & Escalation Rules

1. **Default to Lowest Qualifying Tier:** Classify every task into `V0`, `V1`, or `V2` *before* spawning any auditor. Never default a `V0` PR to `V2`.
2. **Never Bypass Mechanical Gates:** A `V0` direct ship is valid **only** when every applicable deterministic mechanical check exits `0` (`3x -I` parity, `lake build` + `leanchecker --fresh`, `scripts/check.py`, `aletheia audit-check --safety-scan`, `apros`, `Law 4`).
3. **Never Downgrade `V2` Milestones:** Public papers (`B3`/`B4`), public HF checkpoints (`SOP-13`), flagship Palomar mints, paid spend gates, and uninvited 3rd-party PRs stay strictly `V2`.
4. **Targeted Auto-Escalation:** Escalate `V0 -> V1` only when deterministic checks cannot resolve a genuine semantic/mathematical ambiguity; escalate `V0/V1 -> V2` only when an artifact crosses a `V2` publication, spend, or uninvited-3rd-party boundary.
5. **Routing Invariants (`H4` / `LPI-90` / `LPI-91` / `SOP-11c`):**
   - `1337isnot1337/alpoge-lean-deobfuscated` remains a free/expiring-compute side-project sink (`muse-ember-1.1`, `subq-savant-1.4-free`, `swe-2-1`, plus moderate-pace `claude-opus-5-5 --scope pure-lean`; `0` `gpt-6.3-astra`, `0` frontier Gemini) and ships in **`V0`** once mechanical checks pass.
   - Permanent `H4` quarantine applies to all tiers: `0` Claude models on RL, ML, quantization, architecture, kernels, HALO, Meta, or WSP work.

---

## 4. `SOP-26` Pairwise-Distinct Alternates (`LPI-94`)

- **Option A (Recommended — ACTIVE):** Explicit 3-tier `V0` / `V1` / `V2` protocol documented here and wired into `AGENTS.md`, `SKILL.md`, and `QUICK_REFERENCE.md` (`<= 150 B` pointers), eliminating redundant LLM audits on reviewed PR repos while preserving 100% of deterministic gates and `V2` protection on high-stakes milestones.
- **Option B (Alternative — Async Post-PR Light Audit):** Open all reviewed-repo PRs immediately in `V0` (1-pass mechanical only), and trigger a non-blocking asynchronous `V1` check *only after* the PR is open if it exceeds `300` changed lines or waits `> 24h` without maintainer review, pushing any fixes as follow-up commits rather than delaying PR creation.
- **Option C (Alternative — Allowlist Manifest + Fail-Open Hook):** Add a machine-readable `data/verification_tiers.json` mapping repo/artifact patterns to `V0`/`V1`/`V2`, paired with a fail-open `PreToolUse` advisory hook warning whenever a heavy `V2` auditor is spawned on a `V0`-allowlisted PR target without an explicit `[V2_OVERRIDE]` tag.
