# Upstream PR Submission: Four Exact-Distance-Certified Cyclic CSS qLDPC Codes -> `unitaryfoundation/qldpc-challenge`

## Mission
Prepare, strictly validate against upstream's own scripts and latest `main`, and open clean upstream Pull Request(s) to **`https://github.com/unitaryfoundation/qldpc-challenge`** submitting our newly verified cyclic CSS qLDPC codes that improve the parameter frontier (`P14 [[168,28,9]]`, `P17 [[204,34,10]]`, `P24 [[288,48,11]]`, `Q20 [[160,44,10]]`).

**MANDATORY EXTERNAL WRITING & UPSTREAM PR HYGIENE (READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!):**
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before drafting any PR body or markdown text.
- ZERO internal IDs (`V3`, `R1`/`R2`/`R4`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Track S*`, `EXP-*`, `KG-*`, `Wave-*`, `Round-*`).
- ZERO `/home/` or local workspace paths anywhere in committed files, code, or PR bodies.
- ZERO em-dashes (`—`, U+2014). Use commas, colons, parentheses, or ` - `.
- Gate EVERY drafted PR body and any added markdown file with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict`
  Must return **`0/0` PASS** BEFORE `gh pr create` AND on live read-back (`gh pr view <num> --repo unitaryfoundation/qldpc-challenge --json body -q .body`) AFTER posting!
- Include the single footer line `> Automated posting by agentic team with human oversight.` once at the bottom of each PR body.
- Keep CPU usage light (`<= 2` workers) and do NOT touch GPU (`CUDA_VISIBLE_DEVICES=""`).

---

## Local Verified Source Materials
Our independently verified, exact-distance-certified codes and certificates live at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3_qldpc_breakthrough/deliverable/`
(Also published publicly at `https://github.com/Foundation-0/math0/pull/366` under `studies/cyclic-css-qldpc-frontier/`.)

Key files to inspect locally:
- `deliverable/FINDINGS.md`
- `deliverable/DISCOVERY_REPORT.md`
- `deliverable/codes.py`, `deliverable/bases.json`, `deliverable/certificates/`, `deliverable/circuits.py`, `deliverable/distance.py`, `deliverable/benchmark.csv`

The 4 candidate codes (against snapshot `0ca43ef02667d2c2b3642d8f4990c5445e5c8a29`):
1. **`P14`: `[[168, 28, 9]]`** ($w=6$, $kd^2/n = 13.50$, vs previous max $k=24$)
2. **`P17`: `[[204, 34, 10]]`** ($w=6$, $kd^2/n = 16.67$, vs previous max $k=28$)
3. **`P24`: `[[288, 48, 11]]`** ($w=6$, $kd^2/n = 20.17$, vs previous max $k=40$)
4. **`Q20`: `[[160, 44, 10]]`** ($w=8$, $kd^2/n = 27.50$, vs previous max $k=32$)

---

## Exact Execution Protocol

### Step 1 — Excavate Latest `unitaryfoundation/qldpc-challenge` Rules, Schema & PR History
1. Clone `https://github.com/unitaryfoundation/qldpc-challenge` into `/tmp/unitary_qldpc_pr` (clean temp workspace).
2. Read `README.md`, `CONTRIBUTING.md`, `.github/workflows/*`, all validation/scoring scripts, and the directory/file schema used for existing submitted codes!
3. Run:
   - `gh pr list --repo unitaryfoundation/qldpc-challenge --state all --limit 30 --json number,title,state,mergedAt,headRefName`
   - `git log -n 15 --oneline`
   Inspect at least 2–3 recently merged or open code-submission PRs (`gh pr view <num> --repo unitaryfoundation/qldpc-challenge --json title,body,files`) so we follow their **EXACT** submission convention:
   - Do they want **one PR per code** or **one PR for multiple codes**? Follow their exact preference! (Note: the user said "need to be posted to their repo as PRs", so if upstream prefers 1 PR per code, open 1 clean PR per qualifying code; if upstream explicitly requires 1 PR per code-family or 1 PR per challenge category/table, follow upstream's rule!)
   - Check whether latest `main` or any open PR ALREADY includes or beats any of `[[168,28,9]]` ($w=6$), `[[204,34,10]]` ($w=6$), `[[288,48,11]]` ($w=6$), or `[[160,44,10]]` ($w=8$)! Do NOT submit duplicates or non-improvements against current `main`.
   - Check every single eligibility requirement (CSS commutation, exact distance proof/certificate, max row/col weight, Stim circuit / syndrome extraction / threshold / decoding requirements, file naming, JSON/CSV/MTX/YAML schema, license/attribution).

### Step 2 — Format & Independently Validate Against Upstream's Own Tools
1. Using the exact parity-check matrices / generators / certificates from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3_qldpc_breakthrough/deliverable/`, generate the exact files required by `unitaryfoundation/qldpc-challenge` for each qualifying code.
2. Run **upstream's OWN validation / test / CI scripts** locally on EVERY prepared branch and verify **`RC=0` with ZERO errors and ZERO warnings**!
   - Also double-check CSS commutation ($H_X H_Z^\top = 0 \pmod 2$), exact dimensions (`n`, `k`), max check weight `w`, and exact distance `d` on the exported files themselves (round-trip check!).
   - If a code requires an artifact we do not yet have in upstream's exact format (e.g., a specific Stim circuit or format conversion that can be generated deterministically from our `deliverable/codes.py` & `deliverable/circuits.py`), generate and validate it cleanly — or if any requirement cannot be met cleanly without guessing, STOP for that code and report the exact blocker in the receipt rather than opening a broken PR!

### Step 3 — Fork, Push, `apros 0/0` Gate & Open Upstream PR(s)
1. Fork `unitaryfoundation/qldpc-challenge` to `ahrazzle/qldpc-challenge` if not already forked (`gh repo fork unitaryfoundation/qldpc-challenge --clone=false` or check `gh repo view ahrazzle/qldpc-challenge`).
2. Push clean, minimal branch(es) (only the exact files upstream expects — zero stray scratch files, zero `__pycache__`, zero local paths!).
3. Draft concise, honest, technical PR body(ies) in Raz's voice (`apros` skill):
   - Exact `[[n, k, d]]`, max check weight `w`, $kd^2/n$, exact shift/polynomial/template construction, how exact distance was verified (independent GF(2) verification without symmetry assumptions, reversed qubit/check ordering), honest scope note on compact vs protected syndrome-extraction schedules (never overclaim circuit distance or asymptotic threshold!), and link to the public reproducibility study (`https://github.com/Foundation-0/math0/pull/366`).
4. Gate every PR body file with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <body.md> --dupes --strict` (`0/0` PASS).
5. Open the PR(s) via `gh pr create --repo unitaryfoundation/qldpc-challenge --head ahrazzle:<branch> ...`.
6. Read back EVERY live PR body with `gh pr view <num> --repo unitaryfoundation/qldpc-challenge --json body -q .body` and re-run `verify_apros_gate.py --dupes --strict` (`0/0` PASS), and inspect `gh pr checks <num> --repo unitaryfoundation/qldpc-challenge`.

### Step 4 — Write Receipt & Clean Up
Write a clear, concise receipt (`<= 50` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3_qldpc_breakthrough/UNITARY_CHALLENGE_PR_RECEIPT.md`
containing:
- Upstream `main` HEAD SHA checked and exact submission convention (`1 PR per code` vs combined, exact schema/validator run).
- Table of all 4 codes (`P14`, `P17`, `P24`, `Q20`): eligible vs latest `main` (`YES`/`NO`), local upstream validator result, PR URL, branch & commit SHA, live `apros` gate result, and CI status.
- Any follow-up notes or extra challenge track requirements discovered.
Clean up `/tmp/unitary_qldpc_pr` when done.
