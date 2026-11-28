# Worker Brief: `p244-demolab-nvclock` — Wave-23c Portals (`P244a`: `google-gemini/demolab` Deep Research + `P244b`: `kuraneko1/nvidia-idle-clock`) Cross-Pollination (`Foundation-0/aletheia` + `Moissanite-Labs/silisense`)

## Mission & Strict Constraints (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-20`)
- **CPU-ONLY DEEP REPO EXCAVATION & INTEGRATION BLUEPRINT.** NEVER touch GPU clocks/settings on the host (DO NOT run `nvidia-smi -lgc` or mutate system services!), NEVER touch GPU/PyTorch/Claude, NEVER bypass any gate. Keep RAM `< 512 MiB` and context `< 250K` (`rg -n`, `<= 120L` slices, `gh ... 2>/dev/null`).
- **Public-Only:** Verify `isPrivate == false` on all inspected GitHub repos.
- **Zero `unix_home_path` leaks:** Use `$HOME` / relative paths everywhere.
- *(Note: `FBR-ROM/FBR-RAM-Downloader` is already being excavated by `p242-silicon-moe-scout` — focus strictly on `P244a` and `P244b`!)*

## Two Target Portals (`P244a..b`) — Full `SOP-9` / `SOP-10` / `SOP-18` Excavation
1. **`P244a` (`https://github.com/google-gemini/demolab` — Notably Deep Research!):**
   - Verify `isPrivate == false`, enumerate ALL branches (`SOP-9`), open/recent PRs, and top-level project directories inside `google-gemini/demolab`.
   - Deep-read the **Deep Research** implementation (prompt/graph architecture, iterative search/planning loop, source grounding, citation verification, reflection/stopping criteria, streaming/UI/state schema, tool schemas) AND scan sibling demos in `demolab` for any other high-signal reusable patterns!
   - **Direct `Foundation-0/aletheia` & `aletheia-research` Integration Blueprint:**
     - Compare `demolab` Deep Research against our **Aletheia Method** (`5 Laws`, `SOP-1..SOP-22`, `portal_ingest_interpose.py`, `forward_unlock_explorer.py`, `aletheia` CLI `v2.1.0`, `epistemic_rag.sqlite`):
     - Identify exact concrete components to integrate cleanly into **`Foundation-0/aletheia`** (e.g., structured query-plan -> grounded evidence graph -> claim-to-citation verifier -> Law-4 `N0`/`N1`/`N2` + oracle-class gate!) AND note what Aletheia already does stronger (adversarial multi-architecture tomography, `3x -I` exact oracles, `CS-01..CS-31` cave-shadow detection, `SOP-16` heritage interposition) so zero `N0` duplication occurs!
2. **`P244b` (`https://github.com/kuraneko1/nvidia-idle-clock`):**
   - Verify `isPrivate == false`, enumerate ALL branches/PRs/issues (`SOP-9`), scan **`kuraneko1`**'s public GitHub portfolio (`SOP-10`), and read the FULL source code of `nvidia-idle-clock` (systemd/daemon design, NVML/ioctl/sysfs/nvidia-smi P-state & clock locking mechanics, Linux laptop power/thermal behavior, safety bounds & reset-on-exit!).
   - **Direct `Moissanite-Labs/silisense` & `host_resource_guard.py` Integration Blueprint:**
     - Compare directly against `$HOME/Projects/silisense` (or `$HOME/Projects/expedition/publish/silisense`) and `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py`!
     - Extract safe, read-only / opt-in NVML telemetry improvements (e.g., logging live P-state `p0..p8`, SM/memory clock MHz, throttle reasons bitmask `nvmlDeviceGetCurrentClocksThrottleReasons`, and idle-clock stability check BEFORE & AFTER every `SiliQuant`/`SiliGemma`/`SiliQwen`/`Silqing`/`SiliSphere` energy benchmark so our NVML `J/tok` readings separate genuine silicon efficiency from dynamic boost/thermal throttling!! — NEVER mutating host root clocks silently without explicit opt-in!).
   - Also check `Foundation-0/continuum` / `cave-expedition` / `bayt-al-hikma` (`SOP-16`) for any exact-operator or obstruction notes.

## Deliverables & Verification
- Save recursive outbound link DAG (`depth 1 -> 2`, cycle-safe) to `$HOME/Projects/expedition/scratch/p244_demolab_nvclock_link_dag.json`.
- Produce `$HOME/Projects/expedition/scratch/PORTALS_P244_DEMOLAB_NVCLOCK.md` with exact SHAs, licenses, `N0`/`N1`/`N2` tags, concrete `Foundation-0/aletheia` PR spec (`EXP-Q102a`) & `Moissanite-Labs/silisense` NVML throttle/P-state telemetry PR spec (`EXP-Q102b`).
- Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTALS_P244_DEMOLAB_NVCLOCK.md" --safety-scan --include-host-hygiene` -> **`PASS (0 leaks)`**! (Do NOT edit `frontier_portals.md` / `EXPERIMENTATION_QUEUE.md` directly to avoid write races with `p242`/`p243` scouts.)

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (`PORTALS_P244_DEMOLAB_NVCLOCK.md` + link DAG paths & SHA-256s, exact `demolab` Deep Research -> `aletheia` integration plan, exact `nvidia-idle-clock` -> `silisense` NVML clock/throttle telemetry plan, `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!
