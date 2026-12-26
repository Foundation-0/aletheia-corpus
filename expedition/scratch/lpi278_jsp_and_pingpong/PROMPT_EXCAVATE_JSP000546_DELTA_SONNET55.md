# Live Delta & Deep Portal Excavation: dawncx0825/JSP-000546 (SOP-9/10/18/19/27)

## Context
Previously audited at commit `42df82f64f7d85cf791057d154f135521ba10885` (`Portal 759`: Erdos #672 negative answer, 232 Lean files). The PI just re-submitted `https://github.com/dawncx0825/JSP-000546` on 2026-12-21, and Plasma's `erdos/wiki` also links `dawncx0825/JSP-000546` on E0267, E0145, E0212! Check EVERYTHING that has changed since `42df82f64f7d85cf791057d154f135521ba10885`, plus all branches, open PRs, and author `dawncx0825`'s full public GitHub portfolio (`isPrivate == false`).

## Required Tasks
1. **SOP-9 & SOP-10/18 Live GitHub Enumeration:**
   - Query `gh api repos/dawncx0825/JSP-000546`, all branches (`branches`), all commits since `42df82f64f7d85cf791057d154f135521ba10885`, all open/closed PRs (`pulls?state=all`), and all issues.
   - Enumerate ALL public repos (`isPrivate == false`) of `dawncx0825` (check for new repos or new commits since `dff28d2` in `PTD-PO-repo`, etc.) and check any outbound public links (arXiv, HF, GitHub, PDFs).
   - Clone or shallow-fetch `dawncx0825/JSP-000546` into `./repo_snapshot` (inside current scratch dir, NOT `/tmp`). Record exact HEAD SHA, license status, toolchain, module count, axiom usage (`sorry`/`axiom`/`native_decide` scan), and EVERY newly added problem/proof/directory since `42df82f64f7d85cf791057d154f135521ba10885`!
2. **Exact-Operator Extraction (Law 5 Stage A -> B) & Independent Exact Checks:**
   - Read the actual Lean proofs, papers, and scripts (no title-skimming, `K-11`!).
   - Strip vocabulary to exact mathematical operators (Stage A -> B) for every major theorem/problem in the repo (especially any newly added Erdos solves or partial formalizations or open neighbor problems!).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "dawncx0825/JSP-000546 delta" --text "..." --json > turn0_interpose.json` (`SOP-19`), and independently verify at least 3 core exact-integer / rational identities or small-case certificates in `verify_jsp_delta.py` (3-mode R4 parity, zero floats, zero bare `assert`s).
3. **SOP-27 Why-Peel + Open Ping-Pong Strike Targets:**
   - Apply `SOP-27` Why-Peel (T1-T4 false-bedrock sieve) to the repo's core proof architecture and any newly added Erdos solves.
   - Identify the TOP 2-3 cleanest, genuinely OPEN neighbor problems or unformalized/strengthenable gaps directly unlocked by `JSP-000546` that are ideal for cross-architecture frontier math ping-pong (`claude-opus-5-6` paired with `gpt-6.3-astra`, `gemini-4-neon-xhigh`, and `mistral-5-0-flash`).
4. **Disk Logging (`SOP-7/12`):**
   - Append a crisp update entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (`id="LPI-278"`). Never touch any private files or mention private repo content.

## Deliverables (in current working directory)
- `JSP000546_DELTA_REPORT.md` (comprehensive full report, zero em/en dashes)
- `JSP000546_SUMMARY.md` (`<=30` lines executive summary with exact HEAD SHA, delta since `42df82f`, all problems/proofs found, SOP-19 hits/obstructions, and top 2-3 open strike targets)
- `verify_jsp_delta.py` (3-mode R4 verified)
- `turn0_interpose.json`
