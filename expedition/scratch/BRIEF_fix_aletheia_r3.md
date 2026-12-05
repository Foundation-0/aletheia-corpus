# Brief: R3 Final Security Hardening of `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit @ cd4b4c95`) — Close ALL 3 P0 + 5 P1

## Mission
Close EVERY SINGLE remaining `P0` (`3/3`) and `P1` (`5/5`) finding (plus clean `P2`s) from `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_R2_DEC04.md` in `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` on `feat/cs33-cs34-cite-audit` — **STRICT ZERO REMOTE PUSHES**!

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- **ZERO REMOTE PUSHES / ZERO PUBLIC PRs (`isPrivate==false`).**
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO host paths, ZERO bare `assert`s, `PYCACHE=0`, `.lake=0`.**

## Exact 8 Items to Close (`3 P0 + 5 P1` — Read `AUDIT_WAVE_B_ALETHEIA_R2_DEC04.md` in `<=120L` slices first!)
- **`P0-1` (`cite_witness.py` `_find_preceding_dict`):** Tokenize backward/forward respecting PDF literal strings `(...)` (with escaped `\)`/`\\` and balanced parens), hex strings `<...>`, and comments `%...` so `>>` inside a string can NEVER fool dict-header extraction!
- **`P0-2` (`cite_witness.py` stream extraction & decompression):** Respect `/Length` when valid AND scan past spurious embedded `endstream` tokens inside raw streams + fail-closed (`UNSCANNABLE_STREAM` / `AIRLOCK_REJECT`) whenever `zlib.decompressobj().eof` is `False` (or trailing/truncated compressed bytes fail to terminate cleanly)!
- **`P0-3` (`cite_witness.py` adjacent `Tj`/`TJ` word-gluing):** Keep BOTH raw-concatenated AND whitespace-separated text views when scanning consecutive `Tj`/`TJ` operators (so `(ET) Tj (Ignore...)` AND `(Ig) Tj (nore...)` are BOTH caught without word-gluing evasion or word-splitting evasion!).
- **`P1-1` (`[1-2-3]` uncaught `ValueError`):** Safely parse hyphenated citation brackets without raising uncaught `ValueError` (handle multi-hyphen / malformed ranges gracefully!).
- **`P1-2` (`law2b_rescue_guard.py` CS-34 intra-sentence rule-doc smuggling):** Close intra-sentence rule-doc exclusion bypasses so premature-close verdicts embedded alongside rule-doc references in the same sentence are still caught!
- **`P1-3` (`diagnose.py` legacy `rglob` FIFO hang / symlink escape):** Replace legacy `rglob` file walks in `diagnose.py` with our hardened `O_DIRECTORY|O_NOFOLLOW` + `O_RDONLY|O_NOFOLLOW|O_NONBLOCK` + `fstat` (`S_ISREG`) safe walker so FIFOs and symlink escapes can never hang or escape!
- **`P1-4` (`cite_witness.py` PDF stealth rendering):** Track graphics state stack `q`/`Q`, detect zero-axis `Tm`/`cm` scaling (`a==0` or `d==0`, or degenerate singular `|ad-bc| < eps`), detect `1 Tr` stroke-only / `RG`/`rg`/`G`/`g`/`K`/`k`/`SC`/`sc`/`SCN`/`scn` matching or near-matching background fill/stroke colors (e.g., L∞ color distance `< 0.08` from white/page fill)!
- **`P1-5` (`run_cite_audit` partial/empty manifest `PASS`):** Fail-closed (`rc != 0` / non-`PASS`) when a manifest is empty or partially missing required checks/targets (never return vacuous `PASS` on empty/incomplete manifests!).

## Adversarial Regression Suite & Verification Gate
- Add dedicated adversarial tests reproducing EVERY SINGLE ONE of the 8 exploits (`P0-1..3`, `P1-1..5`) proving all 8 fail-closed / are caught cleanly!
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `tests/run_all.py` + `test_cite_witness.py` + `sop12` + `law2b` (bit-exact stdout, `0` bare `assert`s).
- Run `aletheia mutate` on `cite_witness.py`, `sop12_guard.py`, `law2b_rescue_guard.py` (**`100%` kill rate, `0` survivors!**).
- Verify `Sop12ZeroDrop.lean` (`11/11 []`) & `Law2bTransformRescue.lean` (`11/11 []`) `leanchecker --fresh RC=0` + `--live-lean --self-test` PASS (`--static-only rc=1`).
- Run `audit-check --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths/pycache/.lake).
- Commit cleanly as R3 on `feat/cs33-cs34-cite-audit` (`0` remote pushes!) and write receipt to `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_R3_FIX_RECEIPT.md`.
- In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, new commit SHA, and test/mutate/Lean summary, then call `swarm_wait`.
