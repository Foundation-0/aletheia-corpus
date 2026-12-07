# aletheia-hygiene — mechanical context-hygiene enforcement

Deterministic, stdlib-only hooks (`python3 -I -B`, ~22 ms median) driven by
`hooks/hygiene_policy.json`. Wired in the plugin-root `hooks.json` as the named hook
`aletheia-context-hygiene` (the existing `aletheia-post-compaction-reanchor` hook is unchanged).

| Event | Matcher | Script | Role |
| --- | --- | --- | --- |
| `PreToolUse` | `read_file`, `run_command`, `search_web`, `read_board` | `context_hygiene_pre.py` | H1/H2/H3/RB/H4 gates |
| `PostToolUse` | `read_file`, `run_command`, `read_board` | `context_hygiene_post.py` | byte accountant + watermarks |
| `PreInvocation` | — | `context_hygiene_reset.py` | turn/compaction reset, ping delivery |

## Antigravity contract facts (from `agy-customizations/docs/hooks.md`, live-verified 2026-12-01)
* Deny = `{"decision":"deny","reason":"[HYGIENE-… BLOCKED] …"}`. agy prints
  `tool call denied by pre-tool hook: <reason>`, so `reason` must NEVER be empty.
* Pass-through = explicit `{"decision": <pretool_passthrough_decision>}` (policy knob, default
  `"allow"` — matches this host's TURBO/EAGER preset; use `"ask"`/`"force_ask"` on stricter hosts).
  agy rejects `{}` / unknown decisions as a BLANK deny, so a decision is ALWAYS emitted.
* There is no `UserPromptSubmit` event: turns reset in `PreInvocation` on new `USER_INPUT`
  transcript steps or a changed `lastUserInput` (a `UserPromptSubmit` event, if ever sent, also resets).
* `PostToolUse` gets no tool output and cannot add context: bytes come from
  `<brain>/.system_generated/steps/<stepIdx>/output.txt`, and threshold pings are queued for the
  next `PreInvocation` `systemMessage` (1 line, only when crossing 75% turn / 100 KB / 160 KB session).
* Compaction = new `CHECKPOINT` transcript step → `session_bytes = 0`.

## Scope (coordinator-only strictness)
`transcriptPath = <BRAIN_ROOT>/<id>/.system_generated/logs/transcript.jsonl`, first match wins:
1. `ALETHEIA_HYGIENE_ROLE=coordinator|worker|root` in the agy environment (operator override).
2. **worker**: `<BRAIN_ROOT>/*/.system_generated/subagents/<conversationId>.json` exists.
3. **coordinator**: own `swarm/swarm.json` `swarm_id == conversationId`, or `swarm/members.json`
   lists `{"role":"coordinator","conversation_id":<id>}`.
4. **root** (un-swarmed session): not enforced unless `scope.enforce_on_unswarmed_root`.

H1/H2/H3/read_board apply to the coordinator only; H4 (No-Claude-on-ML) applies to every role.

## Gates
* **H1** `read_file`: deny unbounded reads of files > 4,096 B, spans > 40 L, wide ledgers/reports/logs
  (and `*.json` > 4 KiB) > 20 L. Allowed: `*_RECEIPT.md` <= 2,500 B, images (`.png/.jpg/.jpeg/.webp`, uncounted).
* **H2** deny `search_web`, `curl/wget/lynx/hf/huggingface-cli`, `gh api|pr view|repo view|issue view|search`,
  multi-line `python3 -c`, raw `cat` of reports/logs or > 4 KiB, `sed/awk/grep/rg/jq/...` on reports/logs
  (unless count-only or bounded by `| head/tail -n <=8`), worker CLIs streaming stdout into context.
  `bash -c`, `eval`, `$(...)`, backticks, heredocs and line continuations are analyzed.
  Never blocked/counted: `ext_worker_run.py`, `reanchor_receipt.py`, `host_resource_guard.py --status`,
  worker CLIs redirected to a log, `hyprctl grim aletheion-* pgrep ps sha256sum wc`,
  `systemctl --user`, `nvidia-smi --query-gpu=...`, and all `write_file` (PROMPT_/BRIEF_ briefs).
* **H3** <= 2 inspection calls and < 4,096 B inspection output per user turn; `read_board` needs
  `limit <= 2` (or `seqs` <= 2 items).
* **H4** `claude` prompt launches (direct, `bash -c`, stdin, `$(cat PROMPT)`, `ext_worker_run.py --cli claude`)
  are denied when the prompt matches ML/RL/quant/inference/post-training/LoRA/ES/architecture terms;
  unresolvable prompt sources fail closed. Opt-out for genuine systems work: a line
  `ALETHEIA-SCOPE: systems|ui|pure-lean` in the prompt (or `ext_worker_run.py --scope`).

## State & failure policy
`$HOME/.cache/aletheia-hygiene/<conversationId>.json` (0700 dir, `flock`, `O_NOFOLLOW`, temp + `os.replace`).
The core's code object is marshal-cached there too (`-B` keeps the plugin tree `__pycache__`-free).
Verified violations fail closed; only an unexpected internal crash fails open (explicit `allow`
for PreToolUse, `{}` for PostToolUse/PreInvocation), logged to `hook_errors.log` and surfaced once
as a `[HYGIENE-WARN]` system message. A self-contained bootstrap guard in each hook also catches
import/load-time crashes (e.g. a half-written core mid-edit) so they can never yield a blank deny.

## Helpers
* `scripts/ext_worker_run.py --cli qwen|claude|vibe|muse|opencode|hermes|commandcode --prompt P --log L
  [--receipt R] [--expect F ...] [--cwd D] [--timeout 1200] [--scope ...] [--dry-run]` — <=18 L / <=1,800 B summary.
* `scripts/reanchor_receipt.py` — <=22 L / <=160 cols / <3,200 B Turn-1 re-anchor.
* Tests: `python3 -I -B -m unittest discover -s tests -p 'test_context_hygiene.py'` (also `-O`, `-W error`).
