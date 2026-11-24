# Clean-Room Verification Report: `REVIEW-MATH0-19-21` (`Foundation-0/math0#19, #20, #21`)

- **Target Repository & PRs:** `Foundation-0/math0` PRs `#19` (Round 7, `3` studies), `#20` (Round 8, `3` studies), and `#21` (Round 9, `5` studies) — `11` self-contained pure-$\mathbb{Z}/\mathbb{Q}$ (`int`, `fractions.Fraction`) studies total, authored by `abu-aska` and rebased onto `main` by `zero-aska`.
- **Execution Discipline:** Strictly read-only clean-room verification in isolated `0o700` snapshots (`0` GitHub writes/reviews/comments/pushes; `AUDIT_LOG.md` untouched; all temporary snapshots deleted after verification).
- **Per-PR Verdicts:**
  - **`Foundation-0/math0#19`** (`b1f3ae66157c0abbd90f14cdb7efb76989c20238`): **`APPROVE`** (`0` blocking defects, `0` code defects)
  - **`Foundation-0/math0#20`** (`7320c200ed6d021c6419b878a40c898cf9bb9da5`): **`APPROVE`** (`0` blocking defects, `0` code defects)
  - **`Foundation-0/math0#21`** (`8c496ddcaabace789120d8a7771f0697ab166f0c`): **`APPROVE`** (`0` blocking defects; `2` non-blocking notes documented in Section 4)

---

## 1. Live PR State, Commit Identity & Merge-Tree Matrix

| PR | Live `headRefOid` | Merge-Base (`origin/main`) | State / Mergeable / Decision | Scope (`origin/main...HEAD`) | `merge-tree` vs `main` | `merge-tree` vs `#30..#37` | Pairwise `#19/#20/#21` |
|---|---|---|---|---|---|---|---|
| `#19` | `b1f3ae66157c0abbd90f14cdb7efb76989c20238` | `00d5729342fe` | `OPEN` / `MERGEABLE` / `REVIEW_REQUIRED` | `18` files, `+5,505 / -0` (`7` `.py`) | **`RC=0`** | **`8/8 RC=0`** | `README.md:15` only |
| `#20` | `7320c200ed6d021c6419b878a40c898cf9bb9da5` | `00d5729342fe` | `OPEN` / `MERGEABLE` / `REVIEW_REQUIRED` | `18` files, `+6,327 / -0` (`7` `.py`) | **`RC=0`** | **`8/8 RC=0`** | `README.md:15` only |
| `#21` | `8c496ddcaabace789120d8a7771f0697ab166f0c` | `00d5729342fe` | `OPEN` / `MERGEABLE` / `REVIEW_REQUIRED` | `29` files, `+12,005 / -0` (`12` `.py`) | **`RC=0`** | **`8/8 RC=0`** | `README.md:15` only |

- **Prior Review History:** Each PR was previously `APPROVED` by `zero-aska` (`2026-11-24T08:03Z`) and checked clean by `ahrazzle` steward (`01:02Z`); `zero-aska`'s subsequent merge-with-`main` sync (`08:05Z`) dismissed the earlier approvals, leaving all three cleanly `MERGEABLE` and `REVIEW_REQUIRED`.
- **Zero Study-File Overlap (`0/62`):** Across all `65` changed file entries (`62` unique new files under `studies/` plus `README.md`), the ONLY pairwise overlap between `#19`, `#20`, and `#21` is the `+1` bullet each inserts at `README.md:15` (between `data/codetables/` and `studies/ROUND5_PURE_MATH_PROVENANCE.md`). Merging them sequentially requires only a trivial 1-line `README.md` union on the second and third PRs; all `24/24` pairwise `git merge-tree --write-tree` checks against our open PRs `Foundation-0/math0#30..#37` returned `RC=0`.

---

## 2. Complete 11-Study Clean-Room Execution, SHA-256 & Pillar Parity Table

Every study was executed across all **4** isolated Python 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`) using the exact standalone command specified in `ROUND{7,8,9}_PURE_MATH_PROVENANCE.md` (`score_centering_tomography.py` defaults to standalone mode under `--json` without `--repos-dir`). All `11/11` studies produced `RC=0` and bit-identical stdout across all `4` modes, matching the full 64-hex stdout SHA-256 recorded in their provenance table **`11/11` (`100.0%`)**.

| PR | Study Directory | 4-Mode Standalone Stdout SHA-256 (Matches Provenance) | R5 Test Suite (`4/4` Modes `RC=0`) | Cert Internal Self-Hash & Pillar Parity | `audit-check` (`--strict-ancestors --safety-scan`) |
|---|---|---|---|---|---|
| `#19` | `studies/zenodo-rns-pnp-tomography` | `d2fed613467f9bca...3015be41` (**EXACT**) | `7/7 OK` | `878f2500fedd58ac...` (`inner:sort_compact`); `10/10` math keys equal | **`PASS`** (`0` findings) |
| `#19` | `studies/frobenius-sat-forensics` | `9eb4f1f3fff05dd2...59e7885` (**EXACT**) | `4/4` groups OK | `5518b2fcab456c6a...` (`outer:sort_compact`); `12/12` keys identical (`0` diff) | **`PASS`** (`0` findings) |
| `#19` | `studies/openresearch-index-polytope-identifiability` | `f0ad643d1f0a6a4e...ecde657cd` (**EXACT**) | `21/21 OK` | `e240f393f6a92233...` (`inner:sort_compact`); `12/12` math keys equal | **`PASS`** (`0` findings) |
| `#20` | `studies/workers-dns-tcp-channel-capacity` | `c8e473b1e21e47d3...4a54f7a0` (**EXACT**) | `15/15 OK` | `f882efc25019643d...` (`outer:sort_compact`); `7/7` math keys equal | **`PASS`** (`0` findings) |
| `#20` | `studies/langchain-knowledge-factory-governor` | `a50d62df7dbc34fc...ce35640` (**EXACT**) | `14/14 OK` | `9485e1ce726b8b05...` (`inner:sort_compact`); `10/10` math keys equal | **`PASS`** (`0` findings) |
| `#20` | `studies/cpu-arc-reasoning-cache-governance` | `12ca8a4cd5c19491...9320425` (**EXACT**) | `7/7 OK` | `9b2740560b324dac...` (`outer:sort_compact`); `9/9` math keys equal | **`PASS`** (`0` findings) |
| `#21` | `studies/jdpru-epistemic-weighting-audit` | `e64823e3fff017db...e43cb22` (**EXACT**) | `4/4 PASS` | `0a58dfd9e60fbe7f...` (`outer:sort_compact`); `8/8` + pillar1 math keys equal | `FAIL` (`36` self-ref fixtures; Sec 4.1) |
| `#21` | `studies/ripo-riemannian-rl-tomography` | `d9914c85d6044856...9bc5c15` (**EXACT**) | `ALL_PASS` | `3e6ab695d0a77e36...` (`outer:sort_compact`); `10/10` math keys equal | **`PASS`** (`0` findings) |
| `#21` | `studies/score-centering-tomography` | `f52b7105b92679f1...9d23547` (**EXACT**) | `12/12 OK` | `dc9671d3fda0adfd...` (`outer:sort_compact`); `7/7` math keys equal | **`PASS`** (`0` findings) |
| `#21` | `studies/rl-triad-composition-audit` | `7d822647b1332ff4...03f2068` (**EXACT**) | `19/19 OK` | `14020a61d781cf7b...` (`outer:sort_compact`); `10/10` math keys equal | **`PASS`** (`0` findings) |
| `#21` | `studies/bellman-policy-optimization-bpo` | `95bde80a95a483b0...47b8a31` (**EXACT**) | `5/5 PASS` | `5dec537c60105301...` (`outer:sort_compact`); `13/13` math keys equal | **`PASS`** (`0` findings) |

- **Mathematical Pillar Parity (`11/11`):** In every single study, 100% of pure-$\mathbb{Z}/\mathbb{Q}$ theorem, proof, oracle, and certifier fields emitted in `--standalone` mode match the committed `*_certificate.json` identically (`0` numerical or structural discrepancies). The only keys differing between live standalone output and committed live-anchored certificates are the expected external-source metadata keys (`mode`/`execution_mode`, `sources`/`staged_source_verification`/`upstream_repo_verification`/`pinned_read_only_anchors`/`live_source_verification`/`artifact_sha256`/`live_ces_claude_md_self_audit`, and outer digest). All `11/11` committed certificate internal SHA-256 self-hashes verify cryptographically (`sort_keys=True, separators=(",",":")`), and all `11/11` appear in their provenance doc (`#19`, `#20`) or study `*_REPORT.md` & `README.md` (`#21`).
- **Provenance Docs & `README.md` (`6/6 PASS`):** `studies/ROUND7_PURE_MATH_PROVENANCE.md`, `studies/ROUND8_PURE_MATH_PROVENANCE.md`, `studies/ROUND9_PURE_MATH_PROVENANCE.md`, and `README.md` on all three branches pass `aletheia audit-check --strict-ancestors --safety-scan` with `RC=0` (`0` leaks, `0` CRLF, `0` safety findings).

---

## 3. AST, Pure-Rational & Security Hygiene Audit (`26` `.py` Files)

- **Zero Bare `assert` Statements (`0/26`):** AST inspection across all `26` Python files added by `#19` (`7`), `#20` (`7`), and `#21` (`12`) confirms `0` bare `assert` statements (`audit-check studies` reports `bare_assert_count: 82` strictly from pre-existing `origin/main` studies, not from `#19/#20/#21`).
- **Zero Floats in Oracles & Audit Scripts (`0/15`):** AST scan confirms `0` floating-point literals and `0` `float()` calls in any oracle or audit script (`100%` pure `int` / `fractions.Fraction`). Float literals occur solely inside R5 negative tests verifying fail-closed float rejection.
- **Zero Dangerous Imports or Dynamic Code Execution (`0/26`):** AST scan across all `26` `.py` files found `0` imports of `subprocess`, `socket`, `urllib`, `http`, `ftplib`, `requests`, `ctypes`, or `shutil`, and `0` calls to `eval()`, `exec()`, `system()`, `popen()`, or `__import__()` (the only `compile()` calls are `re.compile()` regex patterns).
- **Zero Artifact, Binary, Secret, or Path Leaks:** `0` ELF binaries, `0` CRLF endings, `0` `.pyc` files, `0` secrets, `0` private-org additions in diffs, and `0` host-path leaks (`CPU_ARC_GOVERNANCE_AUDIT_REPORT.md:76` and `WORKERS_DNS_TCP_AUDIT_REPORT.md:89` in `#20` only state in prose that `audit-check` verified zero host-path leaks; `audit-check` reports `leak_count: 0` across all `11/11` study directories). Post-execution git status remained strictly clean (`DIRTY=0`).

---

## 4. Non-Blocking Notes (PR `#21` & Operational Merge)

1. **`INFO` — PR `#21` `studies/jdpru-epistemic-weighting-audit/` Self-Referential `safety-scan` Hits (`36/36` Confirmed Benign):**
   - Running `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` on `studies/jdpru-epistemic-weighting-audit/` reports `36` findings (`27` `CYA-GAP-02`, `2` `CYA-GAP-03`, `7` `CYA-GAP-05`) across `5` files: `JDPRU_EPISTEMIC_WEIGHTING_REPORT.md` (`16` hits at `L61-62, L67, L78, L81, L98-102`), `test_jdpru_epistemic_r5.py` (`11` hits at `L297, L335-336, L340-341`), `jdpru_epistemic_weighting_oracle.py` (`3` hits at `L37`), `jdpru_epistemic_audit.py` (`3` hits at `L435`), and `jdpru_epistemic_certificate.json` (`3` hits on `L1`).
   - **Root Cause & Verification:** `AUDIT-078R` is the original study that specified the `CYA-GAP-01..05` scanner rules by auditing `jdpru/cover-your-ais` and `jdpru/CES-Accuracy-Analysis/CLAUDE.md`. Line-by-line inspection confirms `36/36` hits are strictly quoted regex pattern definitions (`L37`), negative string fixtures fed into `audit_agent_safety_surface()` (`L297, L335-341, L435`, plus the JSON serialization of that probe), and Markdown documentation quoting audited findings (`L61-102`). There are zero executable shell calls, zero real host-home dependencies, and zero security defects. If `math0` later adds repo-wide `--safety-scan` CI, this directory will simply need a scoped fixture exclusion.
2. **`LOW` — PR `#21` `studies/jdpru-epistemic-weighting-audit/jdpru_epistemic_audit.py:276` (`.isdigit()` Unicode Edge Case):**
   - `_parse_int_comma()` validates `cleaned.isdigit()` before `int(cleaned)`. In Python, `str.isdigit()` accepts Unicode superscript digits (which then raise uncaught `ValueError` inside `int()` rather than `JdpruOracleError`). Not reachable from verified ASCII CSV/LaTeX inputs and non-blocking; `cleaned.isascii() and cleaned.isdigit()` is a cleaner guard if the file is ever revised.
3. **`INFO` — Sequential Merge & Commit Trailers:**
   - Merge `#19`, `#20`, and `#21` sequentially with a trivial 1-line `README.md:15` union (preserving all three `ROUND7`, `ROUND8`, `ROUND9` index bullets); zero conflicts exist in any study file or against `Foundation-0/math0#30..#37`.
   - Note that commits in `#19`, `#20`, and `#21` do not carry `Signed-off-by` trailers (`math0` has no DCO CI check; recorded for completeness).

---

## 5. Final Recommendation for Live GitHub Reviews

- **`Foundation-0/math0#19` (`b1f3ae66`):** **`APPROVE`** — Ready to approve and merge.
- **`Foundation-0/math0#20` (`7320c200`):** **`APPROVE`** — Ready to approve and merge (1-line `README.md` union after `#19`).
- **`Foundation-0/math0#21` (`8c496ddc`):** **`APPROVE`** — Ready to approve and merge (1-line `README.md` union after `#19/#20`), optionally mentioning the two non-blocking notes (`36` benign self-referential `CYA-GAP` scanner fixtures in `jdpru-epistemic-weighting-audit/` and `jdpru_epistemic_audit.py:276` `.isdigit()`) in the approval comment.
