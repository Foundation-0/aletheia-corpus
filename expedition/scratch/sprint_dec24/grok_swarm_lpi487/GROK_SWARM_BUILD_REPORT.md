# Grok Swarm build receipt

Built in `grok_swarm_repo/`. The real two-worker test passed with rc=0. No upstream files or global MCP configuration changed.

## Source and integration

The xai-org/grok-build checkout is `2bdd1d6a6369de0e8c68132ea4539e9abd9e14a8`, SOURCE_REV `559751fdcec02d413e4c57c8832ab275e4f44980`. Cargo 1.94 metadata found 107 packages and no warm target directory. Offline dependency resolution lacked the async-openai Git checkout. The full workspace was not compiled.

Under crates/codegen, xai-grok-pager/src/app/cli.rs defines PagerArgs and Command. xai-grok-pager-bin/src/main.rs handles identity, policy and async_main dispatch. The patch adds typed Rust parsing and execs the shared grok-swarm engine. git apply --check passed. The standalone harness passed three unit tests and one end-to-end test covering all eight operations and timeout status 124. Initial targeted compilation took 6.32 seconds.

xai-agent-lifecycle exposes contributor registries. xai-acp-lib carries ACP messages. Pager headless.rs loads configured MCP servers for session creation and resume. xai-grok-shell/src/session/acp_session_impl/mcp_init.rs registers tools through register_mcp_tool and ToolBridge. Session lookup lives in session/persistence.rs and child turns in agent/subagent/attempt_runner.rs. No global tool registry changes are needed.

## Runtime

The Python standard library engine adapts Vibe Swarm main and PR 4. WAL, atomic publish and cursor updates, PID birth checks, workspace teardown, RAM/load/slot limits and restart replay are shared across adapters. Real interop passed on boards created by each CLI against both main and PR 4. Codex and Vibe worker turns used offline doubles. Antigravity's generated stdio command was tested directly.

Grok 1.0.122 returned PONG within the five-second probe. It rejects --thinking, --context and --mcp-config. The adapter maps thinking to --reasoning-effort, logs unsupported context, reads JSON and resumes by UUID. The coordinator MCP server is separate.

## Verification

Python -I -B, -I -O -B and -I -B -W error all exited zero with empty stderr and byte-identical stdout per suite.

- Verification SHA-256 `7624ba3c4eb22e40f97621b84a4cae03c354634cfcc5112ea37b5e5a2f304d4c`
- Mutation SHA-256 `5149e25e04732f342bb5eb4f85c89c2b908a086ca84b7b84e4a8e8726e0f678b`

All six fault groups passed, covering write contention and rollback, mid-turn mentions, kill safety, supervisor SIGKILL recovery, rejected resume and malformed replies, memory denial and timeouts.

## Live transcript

Two grok-4.7-build-fast workers at low effort completed four turns including two resumes. Both parked waiting with no retries. The test matched board posts to Grok JSON, session identity and model usage.

```text
#1 coordinator> @alpha First turn output exactly @beta PING. Once beta sends PONG, output exactly [done] @coordinator ACK.
#2 coordinator> @beta If alpha has posted PING output exactly @alpha PONG. Otherwise output exactly READY.
#3 alpha> @beta PING
#4 beta> READY
#5 beta> @alpha PONG
#6 alpha> [done] @coordinator ACK
PASS rc=0
```
