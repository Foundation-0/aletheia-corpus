You are executing a focused, single-scope pure-mathematics translation strike on the public Lean 4 deobfuscation repository `1337isnot1337/alpoge-lean-deobfuscated` (working clone already prepared at `/var/tmp/alpoge_opus_strike1`).

### Strict Constraints
1. **PURE MATH & SOURCE REVIEW ONLY:** Do NOT run `lake build` or `lean` locally (the repo uses Lean v4.34.1 and host memory is constrained). Only read the deobfuscated Lean archive files, edit `Guides/TorsionConjecture.md`, run `python3 -I -B scripts/check.py`, and run your own standalone Python citation-verification script.
2. **NO LOCAL PR OPEN YET:** Stop cleanly after committing on your feature branch and writing a verified citation-audit script + receipt. A separate cross-family peer will perform the blinded review and open the PR. (You MAY check live open issues/PRs via `gh` and open the claim issue on `1337isnot1337/alpoge-lean-deobfuscated` ONLY if no existing open issue/PR overlaps `Guides/TorsionConjecture.md` lines 64–72!)
3. **FOLLOW EVERY RULE OF MAINTAINER GUIDANCE & APROS:**
   - First read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/MAINTAINER_GUIDANCE_1337.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Enforce ALL maintainer conventions verbatim:
     - Short declarative sentences; ZERO em-dash rhetoric; ZERO hype/meta-commentary.
     - Archive line references beside EVERY proof step (`P.Mxxxxx:line` or `P.Mxxxxx:a-b`).
     - Quote Lean headers / signatures accurately, labeling abbreviated forms explicitly as `"Lean excerpt"` or `"abbreviated form"` (NEVER invent fake code or drop exact `+1` / hypothesis conditions / choice ordering!).
     - ZERO uncalled black-box symbols: every symbol mentioned must be introduced or traced to its archive file & line.
     - Explicit scope note separating statements traced directly in the source from cited inputs, stating cleanly: `"This is a source review only. No Lean build is claimed."`
     - ZERO internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`), ZERO `/home/` host paths, ZERO AI/model/CLI names in any repo file or issue text!

### Single-Scope Task: `Guides/TorsionConjecture.md` Trace-Projection Multiplier Chain
1. Check `cd /var/tmp/alpoge_opus_strike1 && git fetch origin && git checkout main && git pull --ff-only`.
2. Check open issues/PRs on `1337isnot1337/alpoge-lean-deobfuscated` via `gh issue list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 30` and `gh pr list --repo 1337isnot1337/alpoge-lean-deobfuscated --state open --limit 30` to confirm ZERO overlap with `Guides/TorsionConjecture.md` lines 64–72 (`P.M98369`, `P.M35410`, `P.M84879`, `P.M29306`).
   - If NO overlap exists, open a clean claim issue on `1337isnot1337/alpoge-lean-deobfuscated` using `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/claim_torsion_body.md` (title: `Translate Guides/TorsionConjecture.md trace-projection multiplier chain (P.M98369, P.M35410, P.M84879, P.M29306)`), and capture the issue number `#<N>`. (If an overlap DOES exist, pick the next unclaimed gap in `Guides/TorsionConjecture.md` or report `OVERLAP_BLOCKED` and stop!)
3. Create branch `git checkout -b feat/translate-torsion-trace-multiplier`.
4. Read `Guides/TorsionConjecture.md` in full AND read the exact Lean source lines in `/var/tmp/alpoge_opus_strike1` for:
   - `P.M98369` (lines 1–80, focusing on 31–65: `v233583`, `w369628`, `w627975`, lattice presentation `T, T'` with `T'T = TT' = n·1`, uniform `N ≤ X`)
   - `P.M35410` (lines 1–140, focusing on 53–55, 64–74, 98–123: `W_60`, `W_61`, doubled record `(L∘r) ⊕ (L∘r)^c`, `w704268`, `v537254`, `W_18`, `Δ = ⊥`, `w323364`, `diag(J, -J)`)
   - `P.M84879` (lines 1–80, focusing on 49–61)
   - `P.M29306` (lines 1–130, focusing on 63–67, 109–111)
   - Plus any direct helper definitions referenced in those lines so ZERO symbols are left as black boxes!
5. Edit `Guides/TorsionConjecture.md` cleanly to expand the single-sentence summary at lines 68–72 into a crisp, line-anchored mathematical walkthrough + exact source dictionary (quoting verbatim headers or explicitly labeled abbreviated forms) + scope note. Preserve all existing guide structure, tone, and formatting!
6. Run `python3 -I -B scripts/check.py` and verify exit code `0`.
7. Write `/var/tmp/alpoge_opus_strike1/verify_torsion_citations.py` (ZERO bare `assert`s, `PYTHONDONTWRITEBYTECODE=1`, checks EVERY `P.Mxxxxx:line` reference and EVERY quoted Lean identifier/header in our diff against the actual archive files in `/var/tmp/alpoge_opus_strike1`) and run it under `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming `0` mismatches! (Do NOT commit `verify_torsion_citations.py` into the git repo — move it to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_alpoge_dec14_2026/verify_torsion_citations.py` before `git add Guides/TorsionConjecture.md`!)
8. Commit ONLY `Guides/TorsionConjecture.md` cleanly on `feat/translate-torsion-trace-multiplier` (do NOT push or open PR yet).
9. Write a concise receipt (<=15 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alpoge_torsion_opus_phase2_receipt.txt` reporting:
   - Claim issue URL & number
   - Branch & commit SHA in `/var/tmp/alpoge_opus_strike1`
   - `scripts/check.py` exit status
   - Exact citation count & `0` mismatches from `verify_torsion_citations.py` (`3× -I`, SHA-256)
   - Hygiene scan (`0` `/home/`, `0` internal IDs, `0` AI names, `0` em-dash rhetoric)
   - Ready status for cross-family blinded audit + PR open.
