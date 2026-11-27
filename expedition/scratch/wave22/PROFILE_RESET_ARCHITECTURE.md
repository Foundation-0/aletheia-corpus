# Antigravity Persistent Worker Profiles & Stateless Context-Flush Architecture (`EXP-Q50`)

**Status:** Verified Local Prototype (`aletheia-research` v2.0.0) · **0** Hook Regressions · **3x `-I` Parity + `audit-check --safety-scan` PASS**  
**Artifact Path:** `scratch/wave22/PROFILE_RESET_ARCHITECTURE.md` (expedition workspace)

---

## 1. Verified Native Antigravity Primitives (Zero-Guessing Audit)

Verified directly against local built-in customization documentation (`$HOME/.gemini/antigravity-cli/builtin/skills/agy-customizations/SKILL.md`, `docs/{hooks,plugins,rules,skills,json_configs}.md`), built-in swarm/plugin skills (`builtin/skills/{native_swarm,plugin}/SKILL.md`), live official docs (`https://antigravity.google/docs/{hooks,plugins,build-plugins,subagents,swarm,rules,customization-discovery}.md`, `learn/context-and-tokens.md`, `commands/compact.md`), and local `agy` CLI (`agy --help`, `agy plugin validate --json`, `agy plugin list --json`, `agy agent --help`).

### 1.1 Plugin & Agent Primitives
| Mechanism | Native Support Status | Exact Verified Behavior & Constraints |
|---|---|---|
| **Plugin Root Bundle (`plugins/<name>/`)** | Supported (Global & Workspace `.agents/plugins/`) | Bundles `plugin.json`, `skills/<name>/SKILL.md`, `rules/AGENTS.md` (or `rules/*.md`), `hooks.json`, `agents/<name>.md`, `mcp_config.json`. Runtime discovery loads `hooks.json` strictly at `<plugin-root>/hooks.json`. |
| **Plugin `agents/<name>.md` (Custom Agents/Subagents)** | Supported (`agents/<name>.md` or `agents/<name>/agent.md`) | YAML frontmatter: `name`, `description`, `tools`, `mainAgent` (`true`), `subagent` (`true`), `model` (`inherit`/`flash_lite`/`flash`/`pro`), `commandExecutionPolicy`, `skills`, `inheritMcp`, `inheritCustomizations`. Selectable via `agy --agent <name>`, `/agents`, or `invoke_subagent`. **Known Antigravity caveat:** misspelled/unmapped `tools` names can cause subagents to hang (`docs/subagents.md`). Does **not** automatically bind as a `swarm add` worker role template. |
| **Transient `define_subagent` + `invoke_subagent`** | Supported | `define_subagent` registers a session-only subagent (`name`, `description`, `system_prompt`, `enable_mcp_tools`, `enable_write_tools`, `enable_subagent_tools`). `invoke_subagent` spawns a 0-history background subagent (`inherit`, `branch`, or `share`; max nesting depth `10`). Reports privately to parent rather than shared board. |
| **Native Swarm (`swarm{action:"add" | "kill" | "fork" | ...}`)** | Supported (`/swarm`) | `add` creates an independent **0-context** worker conversation (`brief` is public on board and is **everything** the fresh worker sees beyond loaded rules/plugins). `fork:"<member>"` copies warm conversation history. `kill` is **permanent** and **deletes `share`/`branch` workspaces** (always land work first). `kill` + fresh `add` (`<role>-v2` / wave suffix) gives an **instant zero-token RAM flush** with zero compaction loss. |
| **Context Commands (`/compact`, `/clear`, `/btw`)** | Supported | `/compact [focus]` replaces conversation turns with a checkpoint summary while keeping system instructions, rules, tools, and active subagents/tasks. `/clear` (`/new`) resets thread history; `/btw` opens a read-only side lookup without entering main history. |

### 1.2 Lifecycle Hook Primitives (`hooks.json`) & Verified Gaps
| Hook Event | Supported? | Target / Payload Contract | Architectural Implication |
|---|---|---|---|
| `SessionStart` | Supported (flat handler list) | Fires once on new session before first model call; stdout `{"injectSteps": [...]}`. | **Not used in `aletheia-research/hooks.json`:** fires unconditionally on all sessions, has no `role` stdin field, and literal `SessionStart` hooks trigger `CYA-GAP-02` (`session_start_hook`) in `aletheia audit-check --safety-scan`. |
| `PreInvocation` | Supported (flat handler list) | Fires before each model call (`invocationNum`, `initialNumSteps`, common fields); stdout `{"injectSteps": [...], "terminationBehavior": ...}`. | Used cleanly by existing `scripts/post_compaction_reanchor.py` (tails `transcriptPath` incrementally for `CHECKPOINT` events). Injecting `systemMessage` repeats into history if emitted every turn (`docs/hooks.md`), so role profiles belong at turn-0 spawn rather than repeated `PreInvocation` calls. |
| `PostInvocation` | Supported (flat handler list) | Fires after model call completes; can `force_continue` or `terminate`. | Not needed for profile injection. |
| `PreToolUse` / `PostToolUse` | Supported (`matcher` + `hooks`) | `PreToolUse` can `"allow"`, `"deny"`, `"ask"`, `"force_ask"`, or shallow-merge `"overwrite"` on tool args; `PostToolUse` sees `toolCall` + `error` (not tool output) and returns `{}`. | Rewriting `swarm` args dynamically via `PreToolUse` `overwrite` risks mutating `kill`/`status`/`monitor`/`narrator` or unprofiled briefs unexpectedly; explicit spawn-time resolution via `worker_profile_loader.py` is deterministic and transparent. |
| `Stop` | Supported (flat handler list) | Fires on loop stop (`terminationReason`, `fullyIdle`, `continuationActive`); stdout `{"decision": "continue", "reason": ...}`. | Used for stop gating, not spawn injection. |
| **`SubagentStart` / `PreCompact`** | **NOT SUPPORTED** | Absent from both `agy-customizations/docs/hooks.md` and live `antigravity.google/docs/hooks.md`. | Confirms why `post_compaction_reanchor.py` polls `transcriptPath` on `PreInvocation` and why spawn-time compilation beats implicit hook magic. |
| **`role` / `agentName` stdin field** | **NOT SUPPORTED** | Common stdin fields are strictly `conversationId`, `workspacePaths`, `transcriptPath`, `artifactDirectoryPath`, `modelName`, `lastUserInput`, `hookEventName`, `cwd`. | Hooks cannot reliably identify a worker's role without an explicit user/brief marker (supported optionally by `worker_profile_loader.py --hook-stdin` via `[aletheia-role:<role>]` or `ALETHEIA_WORKER_ROLE`). |
| **Rules Budget** | Enforced by runtime | `24,000` bytes max per rule file (after `@[label](path)` expansion); `20,000`-token aggregate budget for global + `always_on` rules (`docs/rules.md`). | Putting all 6 role profiles inside `rules/AGENTS.md` would bloat unrelated sessions and crowd the `20,000`-token global rules budget. Dedicated `profiles/` loaded on demand avoids both. |

---

## 2. Two-Tier Persistent + Disposable RAM Architecture

Implemented inside `$HOME/.gemini/config/plugins/aletheia-research/`:

1. **Tier 1 — Immutable Base Role Profile (`profiles/<role>.md`):**
   - Six concise, machine-neutral role contracts (~35–48 lines each, zero host-user home paths, zero timestamps):
     - `thin-worker.md`: `SOP-20` / `CS-29` context-absorbing ops/reads/edits/sweeps worker returning `<= 8`-line receipts.
     - `council-router.md`: `SOP-11` cross-family external CLI verification router enforcing blinded clean prompts and external provenance logging.
     - `verifier.md`: Independent zero-shared-code Adversarial Tomography Oracle (`G_obs`, R1–R7, `aletheia mutate`, `N0`/`N1`/`N2`).
     - `cartographer.md`: `SOP-9/10/16/18/19` active portal-keeper, recursive link/portfolio excavator, and Turn-0 domain-stripped interposer.
     - `shipper.md`: `SOP-13/14/15` PR/release hygiene, safety scan, inherited license preservation, and accountable-human sign-off gate.
     - `probe.md`: First-principles domain experiment and formal proof builder (`exact`/`sampled`/`anchor` oracles, `CS-04` anti-proxy).
   - **Why `profiles/` instead of `agents/` by default:** `profiles/` avoids polluting every Antigravity workspace's `/agents` picker and avoids the documented Antigravity `tools` validation hang hazard while remaining immediately usable for `swarm add`, `invoke_subagent`/`define_subagent`, or optional `PreInvocation` `--format hook-json`.

2. **Tier 2 — Bounded Rolling State Card (`.aletheia/state_cards/<role>.md` or `--state-card PATH`):**
   - Holds ONLY minimal cross-flush state: active goal, pinned artifact paths + SHA-256 digests, verified verdicts/blockers, and exact next action.
   - **Hard Fail-Closed Ceiling:** Enforced programmatically by `scripts/worker_profile_loader.py` at **`<= 40` lines AND `<= 4096` UTF-8 bytes** (`STATE_CARD_LINE_CAP_EXCEEDED` / `STATE_CARD_BYTE_CAP_EXCEEDED`), plus LF-only, symlink refusal (`O_NOFOLLOW` ancestor + leaf traversal), non-regular-file refusal, and BiDi/control-char refusal (`INVALID_LINE_ENDINGS`, `SYMLINK_REFUSED`, `HIDDEN_UNICODE_REFUSED`). State cards can never silently re-bloat.

3. **Tier 3 — Disposable Context RAM (`E_ram`):**
   - Ephemeral worker conversation holds raw file reads, grep outputs, build/test traces, and trial edits.
   - Once durable outputs + state card updates are written to disk and a concise receipt is posted, `swarm kill` flushes `E_ram -> 0` instantaneously (`SOP-17`) instead of compacting stale trajectories.

---

## 3. Prompt-Cache Stability & Pure-Q Flush Economics

`scripts/worker_profile_loader.py` constructs every spawn brief in strict prefix-preserving byte order:
```text
[ALETHEIA-PROFILE role=<role> sha256=<16-hex>]   <-- Byte 0: immutable across turns & respawns
<immutable profiles/<role>.md body>
[ROLLING-STATE-CARD lines=N/40 bytes=B/4096 sha256=<16-hex>]  <-- Bounded Tier 2 (optional)
<state card body>
[TASK-DELTA]                                      <-- Ephemeral per-spawn delta (last)
<task prompt>
```
- **Within-Session Prefix Cache:** Because Tier 1 sits at byte `0` with zero timestamps or dynamic IDs, turns `1..T` inside any worker session preserve an exact KV prefix hit across `(L_sys + P_role + S_card)`.
- **Cross-Spawn Prefix Alignment:** Across back-to-back respawns of the same `<role>` within cache TTL ($\tau_{\text{TTL}}$), `(L_sys + P_role)` stays byte-identical (whether a given inference backend hits KV cache across separate conversation IDs depends on provider routing/prefix sharing; within-session prefix hit is guaranteed deterministically).
- **Exact Pure-$\mathbb{Q}$ Cost Dominance (`CS-26` / `SOP-20`):** For accumulated context $L$ vs. fresh startup $L_0 = L_{\text{sys}} + P_{\text{role}} + S_{\text{card}} + \Delta_{\text{task}}$, cold reactivation costs $C_{\text{cold}} = c_{\text{miss}} L$, compaction costs $C_{\text{compact}} = c_{\text{hit}} L + c_{\text{out}} S_{\text{comp}} + c_{\text{miss}}(L_{\text{sys}} + S_{\text{comp}})$ plus summary degradation (`23%` empirical tax noted in `EXP-Q42d`/`SOP-17`), and stateless flush/respawn costs $C_{\text{flush}} = c_{\text{miss}} L_0$. Whenever $L > P_{\text{role}} + S_{\text{card}} + \Delta_{\text{task}}$ (typically $100\text{K}$–$300\text{K}$ vs. `~1–2K`), `kill` + fresh `add` cuts reactivation token billing while eliminating stale-assumption carry-over.

---

## 4. Integration & Hook Decision (`0` Regressions)

- **Existing Hooks Preserved Untouched:** `hooks.json` (`PreInvocation` -> `./scripts/post_compaction_reanchor.py`) and `plugin.json` were left untouched (`0` regressions).
- **Why No `SessionStart` Hook Was Added:** Verified `agy-customizations/docs/hooks.md` lacks `SubagentStart` and `role` metadata, global session-start injection would apply to non-worker conversations, and `aletheia audit-check --safety-scan` flags literal `SessionStart` hooks under `CYA-GAP-02` (`session_start_hook`).
- **Two Clean Native Call Patterns:**
  1. **Swarm / Subagent Spawn (Primary):** Coordinator or launcher resolves `python3 -I -B <plugin>/scripts/worker_profile_loader.py --role <role> --workspace <dir> --task "..."` and passes the output as `swarm{action:"add", brief:...}` or `invoke_subagent` prompt.
  2. **Opt-In `PreInvocation` Wrapper:** Workspaces wishing to trigger profile injection via a tagged prompt (`[aletheia-role:<role>]`) can invoke `worker_profile_loader.py --hook-stdin`, which emits Antigravity's `injectSteps[0].systemMessage` schema (`--format hook-json`) and fails open to `{}` for untagged prompts.

---

## 5. Created Files, Digests & Verification Ledger

All files created in `$HOME/.gemini/config/plugins/aletheia-research/`:

| File | Role | SHA-256 |
|---|---|---|
| `profiles/README.md` | Architecture, 2-tier model, flush math, CLI usage | `39c4ba9a66ab9a0a6af381c7d5075232d4c244967513eef4eafa45f47396553a` |
| `profiles/thin-worker.md` | `SOP-20` context-absorbing ops/retrieval/edit profile | `48795ddca50b230b96dcc4ad55680aea8de4ca86e87ff0c2eac2bc6db3d0dda6` |
| `profiles/council-router.md` | `SOP-11` external-CLI verification router profile | `f981439381b6959e8acb9fd21adf965d3b25434878778172c8e84670ad703093` |
| `profiles/verifier.md` | Adversarial tomography oracle (`R1–R7`) profile | `877238d1e77121a5ae5f9495857ecda3d6a07946e838335d0fbc9610813c8f82` |
| `profiles/cartographer.md` | Portal-keeper / web-indexer (`SOP-16/18/19`) profile | `a61f54bebe4b94c0485fe13135398bdbb89bbca1cb76b177270a02d00450f106` |
| `profiles/shipper.md` | PR/release hygiene & CI publisher profile | `2128a2e6699530bce23bc2901b11e954323a17151dc63ebcf17ff78ff8b96246` |
| `profiles/probe.md` | Domain experiment & formal proof builder profile | `061f6c8901c121f19024bfbd85ea32d9e300ae2de51b50064f034d8f54f22a68` |
| `scripts/worker_profile_loader.py` | Stdlib-only fail-closed brief/hook compiler + self-test | `0fb2b49a08c56c51ef4c9c2c1a05a603e14a8037c0faa33bc09a460bc82ca16c` |

Existing hook artifacts unchanged (`0` regressions):
- `scripts/post_compaction_reanchor.py`: `4c1aa7bea5774e89f2c14603c12759c39b820f1b01882b91f2cecc3e92a617a9`
- `hooks.json`: `42aec782d29e1829f2a8960357181d3e0749403ed0be1b0f9e156e8eaaf82e98`
- `plugin.json`: `bb93f8c571bae2136a7bdd5242b329eaff05048621afb4ed379e6814889157ad`

### Verification Verdicts
1. **3-Mode Isolated Parity (`--self-test` under `-I -B`, `-I -O -B`, `-I -B -W error`):** **PASS** — `3/3` exit `0`, bit-identical stdout SHA-256 `44833296969fd7115bfd3c906912171deba74649ccecbafe811a8f56d47a9ea3`, `6/6` roles verified, `9/9` negative controls (`41` lines, `4097` bytes, CRLF, BiDi `\u202e`, symlink, missing file, `../README`, `readme`, unknown role) + untagged/tagged `--hook-stdin` checks + internal 3-mode R4 parity check.
2. **`aletheia audit-check .../profiles --safety-scan --json`:** **PASS** — `7/7` files scanned, `0` CRLF, `0` leaks, `0` `CYA-GAP` findings.
3. **`aletheia audit-check .../scripts --scripts worker_profile_loader.py post_compaction_reanchor.py --safety-scan --json < /dev/null`:** **PASS** — `2/2` scripts passed 3-mode R4 parity (`worker_profile_loader.py` `c09fc513d3d476a6c8d360086d4a9c73e3de19d7f3ab4a52ea63a19b9f1e5e61`; `post_compaction_reanchor.py` `ca3d163bab055381827226140568f3bef7eaac187cebd76878e0b63e9e442356`), `0` bare `assert`s, `0` leaks, `0` `CYA-GAP` findings, `0` regressions on existing compaction hook. (Note: `< /dev/null` supplies clean stdin EOF to `post_compaction_reanchor.py` during non-interactive `audit-check --scripts`.)
4. **`agy plugin validate --strict --json .../aletheia-research`:** **`0` errors, `0` warnings** (`components: {agents: 0, hooks: 1, mcpServers: 0, rules: 1, sidecars: 0, skills: 1}`, only pre-existing `note` for optional `logo`).
