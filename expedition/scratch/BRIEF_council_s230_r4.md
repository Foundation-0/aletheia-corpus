# Brief: `council-s230-r4` — Blinded 2-CLI Non-Claude R4 Final Sign-Off of `Track S230` (`track-s230-hinged-anna-gpu/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
HARD RULE: **ZERO Claude models**. Route strictly to **TWO independent non-Claude external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 900` (`<=500L` parallel `read_file` slices, terse rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s230_audit/r4/` containing ONLY `track-s230-hinged-anna-gpu/` files (`chmod -R a-w`, zero `__pycache__`).
2. Clean prompt to BOTH CLIs (**ZERO model/vendor/tier/CLI names, ZERO internal IDs**): verify full closure of R3 **`S230-R3-M1`** (exact-$\mathbb{Q}$ proof that $\phi''(t) > 1/14 > 0$ on all $(0,1]$ and inflection root $t^* \in (1531/1000, 1532/1000)$ / $r^* \approx 4.6241$, clarifying $g_{10}''$/$g_6''$ tangent inflection checks) AND `R3-L1..L5` (`r_eff=4` boundary, PREREG-bound KG-1 keys, AST `posix_spawn`/`fork`/`ctypes`, `R5_63..67`), with zero regressions or new `HIGH`/`MED` defects, confirming locked `PREREG.json` (`8705ba42`) & raw GPU `outcomes.json` (`0ee71ac4`) remain verbatim and honest `FALSIFIED` (`KG-1..4=T/F/F/T`) holds!
3. Also verify `6x -I --check`, `--cpu-selftest` (`67` R5), CPU `--torch-selftest` (`CUDA_VISIBLE_DEVICES=""`), and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s230-hinged-anna-gpu --safety-scan --include-host-hygiene --strict-ancestors`.
4. Synthesize report to `$HOME/Projects/expedition/verification/reports/AUDIT-S230-HINGED-ANNA-R4.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS`, clean up `$HOME/.cache/aletheia-snaps/s230_audit/`.
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, closure counts, final R4 verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
