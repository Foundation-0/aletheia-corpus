#!/usr/bin/env python3
"""Setup LPI-267 metadata-only SOP-12 records + strictly public math0#301 apros-gated review prompt.
ZERO private repo prose, ZERO em dashes (U+2014), ZERO en dashes (U+2013).
"""
from __future__ import annotations

import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path

EXP = Path.home() / "Projects" / "expedition"
MATH0_DIR = EXP / "scratch" / "math0_pr301"
MATH0_DIR.mkdir(parents=True, exist_ok=True)

PROMPT_POST_MATH0_PR301 = r"""# Post Public apros-Gated Technical Review Comment on Foundation-0/math0 PR #301

## Strict Rules (Public Repo + SOP-24 apros)
1. **STRICTLY PUBLIC:** NEVER mention any private repository, private issue, or internal tracking codes (`LPI-*`, `SOP-*`, `EXP-Q*`, `Track S*`, `CS-*`, `AUDIT-*`). Only reference public `Foundation-0/math0` PR `#301` and our independent public audit in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/`.
2. **MANDATORY `apros` SKILL (`SOP-24`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` BEFORE drafting the comment.
   - Write in crisp, direct, collaborative technical prose matching Raz's voice: concise, collegial, concrete, zero fluff/stock intros, zero em dashes (U+2014), zero en dashes (U+2013), paragraphs under 420 chars (passes A8 cleanly!).
3. **MANDATORY GATE (`0F/0W`):**
   - Save draft to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/DRAFT_PR301_REVIEW_COMMENT.md`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/DRAFT_PR301_REVIEW_COMMENT.md`.
   - Iterate until it passes with **EXACTLY `0` failures and `0` warnings (`0F/0W`)** AND `em=0 en=0`. NEVER post if it fails!
4. **Content to Include (Grounded in `REPORT_MATH0_PR301.md` & `SOP27_WHY_PEEL_MATH0_PR301.md`):**
   - Thank `@orda-aska` for PR `#301` (`abc-improved v2`, cutting `e(0)` from `89` down to `75`).
   - Share our independent zero-shared-code exact verification (`83` exact `int`/`Fraction` checks passing in all 3 Python R4 modes, zero bare asserts):
     - Confirmed `e(0) = 75` is globally sharp within the stated `Tuned.lean` certificate inequalities (`19 * 1031 * 211815584 * 4000 * 2304 * 513 = 19,616,883,228,635,332,608,000`).
     - Point out the sharp margin: that exact product is `74832470812360125 / 72057594037927936 * 2^74`, exceeding `2^74` by only **3.85%** (so shaving ~4% from any single factor in the certificate would immediately drop `e(0)` to `74`!).
     - Independently derived the necessary leading lower slope **`235 / 21`** (~`11.1905`) from `D > (t+2)j`, `63j >= 5640d + 189`, and `D = 16d(l+3)` (`l >= (235/42)t`, two factors linear in `2^l`).
   - Offer 3 clean, constructive review items to help land PR `#301`:
     1. Re-enable or run the Lean package CI workflow on this exact head (`7f6d4fa2`) so the sharp build, `leanchecker` replay, and `#print axioms` output run in CI alongside CodeQL.
     2. Note explicitly in the README/comments that the global optimality floor is within the stated certificate inequality system, and pair the script with a short note on the residue-class room reduction and outside-box monotone cutoff for easier independent review.
     3. Add a small non-vacuity example for the endpoint and clarify the distinction between the verified asymptotic upper slope (`23/2`) and the necessary lower slope (`235/21`).
5. **Post & Emit Receipt:**
   - First check `gh pr view 301 --repo Foundation-0/math0 --json comments` to confirm we are not duplicating an existing comment.
   - Post via `gh pr comment 301 --repo Foundation-0/math0 --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/DRAFT_PR301_REVIEW_COMMENT.md`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/RECEIPT_PR301_COMMENT_POSTED.md` (`<=18` lines): exact comment URL, `verify_apros_gate.py --dupes` verdict (`0F/0W`), draft SHA-256, `em=0 en=0`.
"""

p_post = MATH0_DIR / "PROMPT_POST_MATH0_PR301_REVIEW.md"
p_post.write_text(PROMPT_POST_MATH0_PR301, encoding="utf-8")
txt = p_post.read_text(encoding="utf-8")
if "\u2014" in txt or "\u2013" in txt:
    raise RuntimeError(f"Dash violation in {p_post}")

now_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

# 1. Record LPI-267 in PI_IDEAS_LEDGER.md (metadata-only, 0 private Issue #1 text)
ledger_path = EXP / "cartography" / "PI_IDEAS_LEDGER.md"
ledger_txt = ledger_path.read_text(encoding="utf-8")
if "### LPI-267" not in ledger_txt:
    entry = f"""
### LPI-267: Recursive SOP-27 Why-Peel on LPI-266 Subpoints 3-5 (Finite-Pool Death / `rad(m)` vs `r(p)`, `ADAMS` vs `FLIP_TWISTED_ADAMS`, and `Z[C_4]` Borger Breach + Independent `T_avg` Cone)
- **Logged:** {now_utc}
- **Status:** `ALIVE` (dispatched immediately via `SOP-12`/`CS-33`; strictly air-gapped metadata-only record; ongoing active collaborator sync with `@orda-aska` authorized by PI)
- **Raw PI Insight:** Apply deeper recursive `SOP-27` Why-peel specifically to subpoints 3, 4, and 5 of `LPI-266` (`92,835` exact checks):
  - Subpoint 3: Why every finite prime pool dies (`21` least killer, `rad(m)` dependence vs `r(p) \\nmid m` prime-power sensitivity, deterministic moving prime `p(m)` growth rate vs tower-height obstruction).
  - Subpoint 4: Why ZERO non-Adams 5th operators survive out of 15 tested while EXACTLY TWO survive (`ADAMS` + `FLIP_TWISTED_ADAMS`), and whether a single unified obstruction invariant kills all 13 rejected operators.
  - Subpoint 5: Why `Z[C_4]` `FLIP_TWISTED_ADAMS` passes both arms yet breaks Borger axiom `(iii)` (`psi^3(x) == x^3 mod 3`), whether Frobenius congruence at odd primes `p >= 3` kills all odd-prime twists while leaving a residual `p = 2` parity twist (`-1 == +1 mod 2`), and whether `(Borger Lambda-ring mod 2-twist, Moving-Prime Functor, Independent Archimedean T_avg Cone)` are pairwise independent via 3 explicit 2-of-3 counterexample rings.
- **Dispatched Strikes:** Blinded dual-frontier (`LPI-267A` `codex/gpt-6.3-astra --thinking xhigh` + `LPI-267B` `claude/claude-opus-5-5 --thinking high --scope pure-lean`, air-gapped `0600`) + ongoing collaborator posts (`[REDACTED_SECRET:private_org_ref]#4` air-gapped + `Foundation-0/math0#301` public, both `apros 0F/0W`).
- **Kill Gate:** 3-mode R4 bit-exact `int`/`Fraction` verifiers (`0` floats, `0` bare asserts, `<=15s/mode`), T1-T4 false-bedrock sieve on all 3 subpoints, explicit 2-of-3 independence witnesses (or proof of hidden implication!).
"""
    ledger_path.write_text(ledger_txt.rstrip() + "\n" + entry.lstrip(), encoding="utf-8")

# 2. Append LPI-267 to PI_INBOX.jsonl
inbox_path = EXP / "cartography" / "PI_INBOX.jsonl"
if '"LPI-267"' not in inbox_path.read_text(encoding="utf-8"):
    rec = {
        "id": "LPI-267",
        "kind": "deep_why_peel_subpoints_3_5",
        "ts_utc": now_utc,
        "text": "Deep recursive SOP-27 Why-peel on LPI-266 subpoints 3-5 (finite-pool death / rad(m) vs r(p), ADAMS vs FLIP_TWISTED_ADAMS & 13-loser unified obstruction, Z[C_4] Borger breach / p=2 residual twist / 3-axiom pairwise independence) + ongoing active @orda-aska collaboration.",
        "status": "ALIVE",
        "active_operators": [
            "rad_m_vs_rank_of_apparition",
            "flip_twisted_adams_p2_parity",
            "unified_13_loser_obstruction",
            "borger_f1_arakelov_triad_independence",
            "ongoing_orda_aska_sync",
        ],
        "pointers": [
            "cartography/PI_IDEAS_LEDGER.md#LPI-267",
            "scratch/math0_pr301/PROMPT_POST_MATH0_PR301_REVIEW.md",
        ],
    }
    with inbox_path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(rec, ensure_ascii=True) + "\n")

# 3. Update EXPERIMENTATION_QUEUE.md
queue_path = EXP / "cartography" / "EXPERIMENTATION_QUEUE.md"
q_txt = queue_path.read_text(encoding="utf-8")
if "EXP-Q-LPI267" not in q_txt:
    row = f"| EXP-Q-LPI267 | RUNNING | P0 | LPI-267: Blinded dual-frontier `SOP-27` Why-Peel on `LPI-266` subpoints 3-5 (`rad(m)` vs `r(p)`, `ADAMS` vs `FLIP_TWISTED_ADAMS` / `p=2` twist, Borger/Arakelov 3-axiom independence; `LPI-267A` Astra xhigh + `LPI-267B` Opus high, air-gapped `0600`, `{now_utc}`). |"
    queue_path.write_text(q_txt.rstrip() + "\n" + row + "\n", encoding="utf-8")

open_count = sum(
    1 for line in queue_path.read_text(encoding="utf-8").splitlines()
    if line.startswith("|") and ("| OPEN |" in line or "| RUNNING |" in line)
)

print(json.dumps({
    "status": "OK",
    "ts_utc": now_utc,
    "prompt_post_math0_sha12": hashlib.sha256(p_post.read_bytes()).hexdigest()[:12],
    "queue_open_or_running": open_count,
}, indent=2))
