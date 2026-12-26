# Task: Fix `POST_SCRUB_SECRETS_REMAIN` (`excluded_recon_ref`) + Run In-Place Full-History Safety Scan on `aletheia-corpus`

Do NOT run a full 16-minute `compile_aletheia_corpus.py` compile inside this CLI session! Keep this pass fast (`<= 3 min`), surgical, and zero-copy (`NEVER` clone or copy `aletheia-corpus` — it is `17 GiB` and `/tmp` is `16 GiB`!).

Write a compact `<= 25L` receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_CORPUS_SCRUB_AND_HISTORY_AUDIT.md`

---

## Deliverable 1: Diagnose & Fix `POST_SCRUB_SECRETS_REMAIN`
1. Read the final `ERROR [POST_SCRUB_SECRETS_REMAIN]` line in:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/corpus_compile_0llm.log`
2. List EVERY failing file and `kinds` from that error.
3. Inspect the matching scrubber/detector rule for `excluded_recon_ref` (and any other failing kind) inside:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus/tools/compile_aletheia_corpus.py`
4. Determine root cause cleanly:
   - Is `compile_aletheia_corpus.py` detecting `excluded_recon_ref` in post-scrub verification WITHOUT having a matching redaction/scrub substitution for it during the scrub pass? OR are those files genuinely containing a filename/token that should be scrubbed to `[REDACTED_RECON_REF]`?
   - Apply the clean, minimal fix in `tools/compile_aletheia_corpus.py` (never weaken real secret detection — ensure `excluded_recon_ref` is genuinely redacted/scrubbed to a safe placeholder during the scrub pass, OR exclude the offending scratch file if appropriate, so post-scrub verification legitimately sees `0` remaining matches!).
   - Unit-test the fixed scrub + post-scrub detector directly on ALL failing source files (confirm `0` remaining hits, `< 5 s` runtime, ZERO full compile yet!).

---

## Deliverable 2: In-Place Fail-Closed Full-History Public Safety Audit (`origin/main`)
Raz lifted the competition privacy embargo on HALO/WC/B24 data and asked to flip `Foundation-0/aletheia-corpus` public **IF AND ONLY IF** full git history has `0` live secrets and `0` Meta `HOLD_PRIVATE_TOS` raw files.
Run a fast in-place git audit inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus` on `origin/main` (do NOT copy/clone anything, do NOT flip visibility yet!):
1. Enumerate all paths across `origin/main` history (`git rev-list --objects origin/main`) for `chabi/`, `.env`, `*.pem`, `*.key`, `id_rsa`, `id_ed25519`, or Meta `HOLD_PRIVATE_TOS` raw theorem dumps (`meta_lean*`, `48170`, `HOLD_PRIVATE_TOS` raw files).
2. Scan `origin/main` blobs for real live secret tokens (`ghp_`, `gho_`, `github_pat_`, `sk-ant-`, `sk-proj-`, `hf_`, `AKIA[0-9A-Z]{16}`, `AIzaSy`, `BEGIN RSA PRIVATE KEY`, `BEGIN OPENSSH PRIVATE KEY`), clearly distinguishing real live tokens from regex definitions or `[REDACTED]` placeholders.
3. Count whether any `[REDACTED_SECRET:unix_home_path]` host paths exist in `origin/main` HEAD vs older commits.
4. State clearly: **`HISTORY_PUBLIC_SAFE: YES`** or **`HISTORY_PUBLIC_SAFE: NO`** with exact offending commit SHA(s) and path(s) if `NO`.

Write exact findings to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_CORPUS_SCRUB_AND_HISTORY_AUDIT.md`.
