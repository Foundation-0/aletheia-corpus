# Task: Ship Audited Unconditional Proof of Hagihara Example 3.7 (`#3904`) to `Foundation-0/math0` + `1337isnot1337/solved-conjectures#3904`

## Pre-Approval & Scope
- **`Foundation-0/math0` PR:** Standard Build-in-Public PR under `studies/hagihara-example-3-7-sign-changes/` on branch `feat/hagihara-example-3-7-sign-changes`.
- **Third-Party Contribution (`1337isnot1337/solved-conjectures#3904`):** **PI ALREADY PRE-APPROVED THIRD-PARTY PR / ISSUE CONTRIBUTIONS TO `1337isnot1337/solved-conjectures` — EXECUTE AUTONOMOUSLY** after the blinded audit passed (`PASS_WITH_FIXES`) and after applying all audit hardening fixes (`candidate_hardening.patch`).

---

## Verified Source & Audit Hardening Artifacts
1. Candidate source:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus51_conjectures_hagihara_3904/`
2. Cross-family blinded audit (`PASS_WITH_FIXES`) + verified `candidate_hardening.patch` (`patched/` tree already verified `12/12` R4 + zero escapes!):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/conjectures_hagihara_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/conjectures_hagihara_blinded_audit_r1/candidate_hardening.patch`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/conjectures_hagihara_blinded_audit_r1/patched/`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/conjectures_hagihara_blinded_audit_r1/independent_audit_hagihara.py`

Read `BLINDED_AUDIT_VERDICT.md` (especially `B1`, `B2`, `N1..N8`, and the `Prior art and caveats` table) BEFORE drafting any prose so you NEVER reintroduce either fixed blocker (`B1`: `L5` restricted to finite nonzero points; `B2`: NO global characteristic-root dominance claim since $t=-1000$ is a counterexample)!

---

## Part 1 · Ship to `Foundation-0/math0` (`studies/hagihara-example-3-7-sign-changes/`)
1. Stage a clean clone of `Foundation-0/math0` inside `$HOME/.cache/pr_stage/math0_hagihara_3904/` (NEVER `/tmp`!). Create branch `feat/hagihara-example-3-7-sign-changes` from `origin/main`.
2. Build `studies/hagihara-example-3-7-sign-changes/` from the **patched** candidate release (applying `candidate_hardening.patch` cleanly with `patch -p1 --fuzz=0`, OR copying the verified patched release files + adding a concise, self-contained `README.md` and `independent_audit_hagihara.py` if compatible cleanly without breaking `manifest`/`SHA256SUMS` — verify `SHA256SUMS` and `MANIFEST` stay 100% consistent!).
3. **Zero-Leak Hygiene (CRITICAL):**
   - ZERO `.log`, ZERO `BRIEF_*`, ZERO `__pycache__`, ZERO `/home/<user>` host paths, ZERO internal IDs (`OPUS-51`/`OPUS51`/`ASTRA-51`/`ASTRA51`/`LPI-*`/`SOP-*`/`CS-*`/`EXP-Q*`/`Track S*`), ZERO model/vendor/CLI names (`claude`/`opus`/`anthropic`/`codex`/`astra`/`openai`/`gemini`/`neon`/`carbon`/`helium`/`vibe`/`mistral`/`hermes`/`opencode`/`qwen`/`deepseek`/`devin`), ZERO em dashes (`—`), ZERO en dashes (`–`), ZERO `@`-mentions!
   - Preserve all legitimate mathematical attributions (`Hagihara`, `Davis`, `Pringsheim`, `Lagrange-Burmann`, `Liouville`, `Cauchy-Hadamard`, `Zeilberger`).
   - Run full regex leak scan across EVERY file in `studies/hagihara-example-3-7-sign-changes/` -> MUST return `0` hits!
4. **Verification Before & After Push:**
   - Run `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`) on `verify_conjectures_exact.py`, `independent_recheck.py`, and `mutate_conjectures_exact.py` (`346/346`+ killed, `0` survivors, `0` stderr, byte-identical stdout per script!).
   - Verify `sha256sum -c SHA256SUMS` exits `0`.
5. **Mandatory `apros` External Writing Gate (`0/0` — SOP-24):**
   - First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
   - Write `studies/hagihara-example-3-7-sign-changes/README.md`, clean up `CANDIDATE_REPORT.md` (rename to `PROOF_REPORT.md` if aligned with verifier/manifest, or keep exact filename verified by patched checker while ensuring `0` internal IDs and `apros 0/0`!), and write the GitHub PR body (ending with exact line: `Posted via an automated research workflow on behalf of ahrazzle.`).
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, the report, and the staged PR body -> ALL MUST PASS `0/0`!
6. Push branch `feat/hagihara-example-3-7-sign-changes` to `Foundation-0/math0`, open PR via `gh pr create --repo Foundation-0/math0 ...`, re-fetch LIVE PR body and re-verify `apros 0/0` + `0` leaks.
7. **Fresh-Clone Verification:** Clone `Foundation-0/math0` at branch `feat/hagihara-example-3-7-sign-changes` into `$HOME/.cache/pr_stage/math0_hagihara_3904_fresh/`, run `sha256sum -c SHA256SUMS` + `3x R4` on `verify_conjectures_exact.py`, `independent_recheck.py`, and `mutate_conjectures_exact.py` (`0` stderr, byte-identical stdout, `0` leaks), then delete both `$HOME/.cache/pr_stage/math0_hagihara_3904*` dirs.

---

## Part 2 · Third-Party Contribution on `1337isnot1337/solved-conjectures#3904`
1. **Check Live Repo State & Contribution Rules FIRST:**
   - Run `gh issue view 3904 --repo 1337isnot1337/solved-conjectures --comments` and check open/merged PRs on `1337isnot1337/solved-conjectures` plus its `CONTRIBUTING.md` / `README.md`!
   - Confirm `#3904` is STILL open with no existing proof closing $(\beta, \alpha)$! (If someone already posted a complete proof of $(\beta, \alpha)$, do NOT duplicate — record honestly in the receipt and stop Part 2.)
2. **Format According to `1337isnot1337/solved-conjectures` Conventions:**
   - Check how solved conjectures are submitted in `1337isnot1337/solved-conjectures` (whether via issue comment, PR to a specific directory, or both).
   - Post a clear, self-contained, polite mathematical solution comment on **`1337isnot1337/solved-conjectures#3904`** (and open a clean fork PR ONLY if `CONTRIBUTING.md` requests PRs and your fork format matches their repo conventions cleanly!).
   - Include in the comment:
     - The exact statement proved (**Theorem A:** for every real $t < \alpha$, where $\alpha \approx -0.15064425142615$ is the unique negative root of $p(t) = t^3 - 24t^2 + 3t + 1$, $f(n, t)$ takes both strictly positive and strictly negative values infinitely often, unconditionally closing the entire open interval $(\beta, \alpha)$ with no interval subdivision; plus **Theorem B** exact convergence radius $R(t) = 1/|\lambda_\pm(t)|$ with restricted `L5` and **Theorem C** exact order-3 polynomial creative-telescoping certificate),
     - The 1-line core algebraic identity:
       $$p(t) - 27t^2 g(w, t) = (3tw + 1 + t)^2(1 + t - 6tw), \qquad g(w, t) = 2tw^3 + (1 + t)w^2 - 1,$$
       and the concise 3-step analytic chain (Lagrange-Burmann $F(z) = \phi(w)/(-g(w))$, Liouville + Cauchy root bound giving $0 < R < \infty$, real-analytic continuation across $z = R$ via $g(w,t) < 0$ on $w \ge 0$, Pringsheim contradiction),
     - Honest scope note: does not settle positivity on $(\alpha, 0)$ or the general existential statement in Conjecture 3.3, and is verified in exact pure-stdlib rational arithmetic (not Lean-formalized),
     - Link to the live `Foundation-0/math0` PR (`https://github.com/Foundation-0/math0/pull/<num>`) containing the standalone zero-float verifiers, `346+`-mutant suite, and exact recurrence/witness certificates.
   - **STRICT `apros 0/0` & ZERO-LEAK GATE on the `#3904` comment (and any PR body):**
     - `verify_apros_gate.py --dupes --strict` MUST pass `0/0` BEFORE posting AND on the LIVE re-fetched comment!
     - ZERO internal IDs, ZERO model/vendor/CLI names, ZERO host paths, ZERO em/en dashes, ZERO `@`-mentions!
     - End with: `Posted via an automated research workflow on behalf of ahrazzle.`

---

## Deliverable Receipt
Write complete receipt to:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HAGIHARA_3904_SHIP_RECEIPT.md`

including:
- Live `Foundation-0/math0` PR URL, branch, exact HEAD SHA, file count, fresh-clone `3x R4` & mutation counts, `apros 0/0` staged+live, `0` leaks,
- Live `1337isnot1337/solved-conjectures#3904` comment URL (and PR URL if applicable), live `apros 0/0` check, `0` leaks, and confirmation that staging directories were cleaned!
