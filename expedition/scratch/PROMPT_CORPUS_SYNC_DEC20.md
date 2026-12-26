# Rule-8 Corpus Sync (`Foundation-0/aletheia-corpus`) — Dec 20 Snapshot

You are executing a clean, bounded Rule-8 (`SOP-8`) secret-scrubbed corpus compilation and verification pass for `Foundation-0/aletheia-corpus` (`$HOME/Projects/expedition/publish/aletheia-corpus`).

## Exact Steps
1. Inspect `git -C "$HOME/Projects/expedition/publish/aletheia-corpus" status -sb` and `git -C "$HOME/Projects/expedition/publish/aletheia-corpus" log -n 3 --oneline` and inspect `$HOME/Projects/expedition/tools/compile_aletheia_corpus.py --help` (and how the previous commit invoked it — check `CORPUS_MANIFEST.json` top lines in `publish/aletheia-corpus/` for the exact flags used!).
2. Run the secret-scrubbed compiler cleanly with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/tools/compile_aletheia_corpus.py"` using the same canonical flags (e.g., `--output "$HOME/Projects/expedition/publish/aletheia-corpus"` and current swarm head cutoff if applicable; preserve all privacy exclusions and zero `unix_home_path` / secret leaks!).
3. Run the mandatory Rule-8 verification suite:
   - `3x` `--verify-only` under `-I -B`, `-I -O -B`, and `-I -B -W error` — confirm bit-exact identical output SHA-256 and `valid: true`.
   - `cd "$HOME/Projects/expedition/publish/aletheia-corpus" && sha256sum -c SHA256SUMS --quiet` -> `RC=0`.
   - Verify `SECRET_SCRUB_RECEIPT.json` has `live_secrets_remaining == 0`.
   - Check `git status --short` in `publish/aletheia-corpus`: confirm zero `.olean`, zero `.lake`, zero `__pycache__`, zero `*.sqlite*`, zero secrets, zero `/home/` paths in newly staged files, zero files > 95 MiB.
4. Commit with DCO (`git commit -s`) as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` on the active open PR branch (`corpus-sync-*` -> `Foundation-0/aletheia-corpus#5`) with a clear commit message summarizing the Dec 19–20 milestone wave (`math0#201..#282` incl. Erdős #811 `#277`, Universal Curvature-Rigidity `#275`, Master-Key Spectral Defect `#279`, Holospheric $\Phi_4$ `#282`, `openai/math#10` HARD layer-peel, Holospheric Recursion Dec-20, Ping-Pong v2).
5. Attempt a strict fast-forward push (`git push --quiet`) to `origin` on the active PR branch (NEVER force push!). If network/auth permits, confirm `gh pr view 5 --repo Foundation-0/aletheia-corpus --json state,mergeable,headRefOid`. If push is blocked by sandbox/network, leave the clean local commit ready and state the exact branch + commit SHA in the receipt.
6. Write a concise `<= 25`-line receipt to `$HOME/Projects/expedition/scratch/FINDINGS_CORPUS_SYNC_DEC20.md` containing:
   - Branch, parent SHA -> new commit SHA, push status (`PUSHED` or `COMMITTED_LOCAL_ONLY`)
   - Total compiled file count, delta files added/modified, uncompressed size
   - `3x -I` `--verify-only` SHA-256, `sha256sum -c SHA256SUMS` RC, `SECRET_SCRUB_RECEIPT.json` `live_secrets_remaining` count
   - Zero-leak audit summary.
