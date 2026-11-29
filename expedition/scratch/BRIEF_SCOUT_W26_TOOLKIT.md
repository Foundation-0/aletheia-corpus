# Brief: `scout-w26-toolkit` — Wave-26 Cluster D Toolkit Excavation (`gemini-skills`, `mcp-toolbox`, `modelcontextprotocol/servers`)

## Objective (Strictly CPU-Only, Zero GPU/PyTorch, Zero Credential/Sandbox Violations)
Excavate and evaluate three ecosystem toolkit repositories for concrete, safe, high-ROI integration into our Antigravity + Aletheia research workflow:
1. **`P288a`:** `https://github.com/google-gemini/gemini-skills`
2. **`P288b`:** `https://github.com/googleapis/mcp-toolbox`
3. **`P288c`:** `https://github.com/modelcontextprotocol/servers`

## Mandatory SOPs & Evaluation Scope
1. Inspect live public GitHub metadata (`isPrivate == false` verified), repo trees, READMEs, releases, non-`main` branches, and high-signal open PRs (`SOP-9`, `SOP-18`).
2. Compare against our EXISTING Antigravity skills (`$HOME/.gemini/config/skills/`, `$HOME/.agents/skills/`, `$HOME/.gemini/config/plugins/aletheia-research/`) and MCP configuration (check read-only, NEVER expose tokens/secrets/credentials!).
3. Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "..." --text "..." --json` (`SOP-19`) to capture structural/tool resonance with `Aletheia`, `epistemic_rag.sqlite`, `aletheia-corpus`, and `Moissanite-Labs`/`Foundation-0` workflows.
4. Produce a crisp, actionable **Adopt / Adapt / Skip** integration matrix:
   - **Tier 1 (Immediate High-ROI Safe Wins):** e.g., `mcp-toolbox` read-only SQLite toolset directly querying `cartography/epistemic_rag.sqlite` with parameterized queries, specific `gemini-skills` patterns that sharpen our Aletheia skills, specific official reference MCP servers (`fetch`, `git`, `memory`, `sequentialthinking`, `filesystem`, etc.) that genuinely beat our existing tools without adding bloat or weakening sandbox boundaries!
   - **Tier 2 (Adapt as Aletheia/Plugin Upgrade):** Reusable patterns (skill packaging, evals, tool schemas, progressive disclosure).
   - **Tier 3 (Skip / Redundant / Security Risk):** Servers redundant with native Antigravity tools or requiring unsafe wide permissions/credentials.
   - Do **NOT** modify `~/.config` or install global MCP servers yet — produce the verified architectural design + exact safe install/config snippets on disk for PI/coordinator review!

## Deliverables (Disk-Backed, Zero `unix_home_path` Leaks)
1. `$HOME/Projects/expedition/scratch/WAVE26_CLUSTER_D_TOOLKIT.md`
2. `$HOME/Projects/expedition/scratch/WAVE26_CLUSTER_D_DAG.json`
3. Verify `audit-check` cleanly (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check ... --safety-scan --include-host-hygiene`).

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board with:
- Repo stats (stars, branches, open PRs, key skills/servers/tools found)
- Top 3–5 Tier-1 Adopt/Adapt wins for Antigravity + Aletheia
- Report + DAG paths, SHA-256s, and `audit-check` result
- Immediately call `swarm_wait` in the same final turn.
