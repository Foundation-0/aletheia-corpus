# SAVANT-11 TRIAGE SUMMARY — SOP-25 x SOP-27 peel (state verified 2026-12-27T10:20Z, post-snapshot)

| ID(s) | Class | Evidence (verified on disk) |
|---|---|---|
| R-1, S-3 | IN_FLIGHT_NOW | Ledgers still 0 hits (12 probe terms grepped); sync launched 10:15Z (`PROMPT_FLASH_SAVANT11_LEDGER_SYNC.md`, log empty at 10:20Z) |
| R-2, S-4 | IN_FLIGHT_NOW | Dup `LPI-356` confirmed `PI_INBOX.jsonl:363` vs `:406` (407 rows); `LPI-379` verified free for renumber |
| R-3, S-5, S-21 | IN_FLIGHT_NOW | Inbox/ledger status drift (LPI-356/358/374/376); phi "strictly wins" withdrawal already live in definition#22 (commit `62d11aed`) |
| R-4 | NEEDS_IMMEDIATE_FIX | `org_prs_triple/PR_BODY_DEFINITION.md:5-7` still carries withdrawn `112.13x`; live PR corrected — archive/annotate local draft |
| R-5, S-13 | NEEDS_IMMEDIATE_FIX | `frontier_v4_open_conjectures/deliverable/verify_conjecture_result.py`: 24 bare asserts (grep-verified); only `m_3≤34` is Lean-proved |
| R-14 | NEEDS_IMMEDIATE_FIX | `unitaryfoundation/qldpc-challenge#18389` held `action_required` (maintainer approval); #18384/85/86 CI PASS — external blocker, not code |
| S-8, S-16b | NEEDS_IMMEDIATE_FIX | `math0#364` (Laver conjectures, commit `431cd598`) open, 0 hits in `UPSTREAM_PR_QUEUE.md` — add queue row + review |
| R-7, S-14 | IN_FLIGHT_NOW | `math0#367` REVIEWED (comment `8117622732`, `NANO_REVIEW_MATH0_367_RECEIPT.md`; leanchecker 60s-timeout caveat); `silic0n#23` re-review in flight, no receipt |
| S-1, S-2 | IN_FLIGHT_NOW | 8-paper suite + `frontier_v1..v10` still 0 ledger hits; `definition#39/#40/#41/#42/#43` + `math0#368` shipped; V10 `deliverable/` empty, Opus log active 10:17Z |
| S-6, S-7, S-10, S-11, S-15, S-16, S-17, S-18, S-20 | IN_FLIGHT_NOW | Ledger-recording items covered by 10:15Z sync; partial prior recording: meridian#32/fulcrum#25/OpenStriker#1 in LPI-354, `kernels#54` row at `EXPERIMENTATION_QUEUE.md:62`, RailCert-Q shipped as `definition#44` (`5c6e1b3b`); civ_strike21/22 stalled (logs idle since 06:35Z, no FINDINGS) |
| R-8, S-12 | ALREADY_SHIPPED_DEC27 | `definition#42` (`93c37faf`) shipped with R2 renames; 0 `.lean` files (verified) — blueprint self-labels uncompiled; cite R2 only |
| R-11 | ALREADY_SHIPPED_DEC27 | `definition#43` (`a82fb4f2`, `NANO_SHIP_V5_METAMATERIALS_RECEIPT.md`, 14/14 Lean, CI PASS) — PARTIAL scope travels |
| R-18 | ALREADY_SHIPPED_DEC27 | `math0#368` (`1f702c99`, `NANO_SHIP_V6_M2_RECEIPT.md`) — scaled-Kannan `REPAIRABLE_GAP` scope travels |
| R-6, R-9, R-10, R-12, R-13, R-15, R-16, R-17, R-19, R-20, R-21, S-9, S-19 | DEFER_OR_FALSE_ALARM | Scope/citation discipline only, no mechanical defect: Gemma FAIL = workspace-hygiene scan (release dir clean); V8/V9 PARTIAL; CDQI KILL correctly labeled on disk; stage-timing sums; Paper7 `RESOLVED_IN_TEXT` supersedes; Puli license/LUT; M3 caveats; Blood Stage-1; read-only sweep by design; pure-Init vs Mathlib; Mira manuscript unverified |

**Verdict (3 lines):**
1. Genuine drift, certified bedrock (T1–T4): no mechanical coupling of artifact completion to registration/ID/status/review/braid — prose SOPs cannot fix it (proven by #10→#11 recurrence); invariants I-1..I-7 in the peel close it.
2. Immediate fixes: R-4 (stale local PR body), R-5/S-13 (24 bare asserts), R-14 (#18389 maintainer hold), S-8 (math0#364 queue row); everything else ledger-related is IN_FLIGHT via the 10:15Z sync — re-check it before re-triaging.
3. Sweep #11's snapshot undercounted in-flight resolutions (math0#365/#367, definition#38, kernels#63, weft-loom#59, silic0n#19/#20 reviewed; definition#39–#44, math0#368 shipped) — classify against live state, not mtime snapshots (invariant I-7).

SHA-256 of `SOP27_WHY_PEEL_SAVANT11.md`: `ad9cbeaec0c78807d2070cc563c9903076e665d42c5c623525c3915789241569`
