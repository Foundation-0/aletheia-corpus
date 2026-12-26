# Rule-8 Corpus Sync Finisher (`Foundation-0/aletheia-corpus#5`)

The corpus compiler (`tools/compile_aletheia_corpus.py`) ALREADY finished compiling fresh files into `$HOME/Projects/expedition/publish/aletheia-corpus` (`CORPUS_MANIFEST.json` updated `Dec 19 21:44`). Do NOT re-run compilation unless `--verify-only` fails!

## Exact Steps
1. Verify `publish/aletheia-corpus`:
   - Run `3x` `--verify-only` via `$HOME/Projects/expedition/tools/compile_aletheia_corpus.py --output "$HOME/Projects/expedition/publish/aletheia-corpus" --verify-only` under:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B ...`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B ...`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error ...`
     Verify all 3 return `RC=0`, `valid: true`, and bit-exact identical SHA-256!
   - Run `cd "$HOME/Projects/expedition/publish/aletheia-corpus" && sha256sum -c SHA256SUMS --quiet` (`RC=0`).
   - Check `SECRET_SCRUB_RECEIPT.json`: confirm `live_secrets_remaining == 0`.
   - Check `git -C "$HOME/Projects/expedition/publish/aletheia-corpus" status --short`: verify zero `.olean`, `.lake`, `__pycache__`, `*.sqlite*`, or files > 95 MiB.
2. Stage all changes (`git add -A`) in `$HOME/Projects/expedition/publish/aletheia-corpus` on branch `corpus-sync-123-dec08-harvest` and commit with DCO (`git commit -s`) as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` with message: `corpus sync: Dec 19-20 wave (math0#201-#284, openai/math#10 peel, holospheric recursion, ping-pong v2)`.
3. Push strict fast-forward (`git push --quiet origin corpus-sync-123-dec08-harvest`, NEVER force push!) and verify `gh pr view 5 --repo Foundation-0/aletheia-corpus --json state,mergeable,headRefOid`.
4. Write a concise `<= 20`-line receipt to `$HOME/Projects/expedition/scratch/FINDINGS_CORPUS_SYNC_DEC20.md` with parent SHA -> new SHA, file count delta, `3x --verify-only` SHA-256, `sha256sum` RC, `live_secrets_remaining`, and `aletheia-corpus#5` PR state.
