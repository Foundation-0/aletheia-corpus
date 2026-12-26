# Writeup 4 for `Foundation-0/math0` Blog: Empirical Capability-Boundary Routing (`ant-router`) & Multi-Family Adversarial Verification

## Mandatory Writing Voice & Style (`apros` — READ FIRST!)
Before writing, read completely:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`

Follow `apros` strictly:
- Raz's direct, concise, conceptually dense voice; British spelling where natural; **ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`)**; **ZERO internal tracking IDs** (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `Track S*`, `AUDIT-*`, `#45xx`), **ZERO local host paths** (`[REDACTED_SECRET:unix_home_path]`), and **ZERO private repository names** (`definition`, `[REDACTED_SECRET:private_org_ref]`, etc.!).

## Primary Verified Sources to Read
1. `[REDACTED_SECRET:unix_home_path]/Projects/ant-router/README.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/ant-router/docs/ROUTING_MANUAL.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/ant-router/data/boundary_stats_98.json`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5/audit_r1/AUDIT_REPORT_ERDOS23_K5_R1.md` (for a concrete real-world example of blinded zero-shared-code multi-family verification!)

## Target Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/04-multi-family-math-routing-and-blinded-verification.md` with clean YAML frontmatter (`title`, `slug`, `date: 2026-12-22`, `category: methodology`, `tags`, `summary`, `status`):
- Explain the practical research strategy we converged on for doing frontier mathematics with heterogeneous SOTA models:
  1. **The Frontier Trio Division of Labour:** structural exploration & cross-domain mapping (Gemini Neon), adversarial obstruction mapping & zero-shared-code verification (Astra 6.3), and core theorem proving / algorithm / certificate synthesis (Opus 5.6 inside its permitted domains).
  2. **Empirical Capability-Boundary Mapping (`n = 98` sessions -> `ahrazzle/ant-router`):**
     - Present the clean empirical numbers from `data/boundary_stats_98.json` honestly (`n = 98` runs, `76` clean passes vs `22` boundary-triggered runs, why silent fallbacks corrupt controlled experiments, why `--fail-on-fallback` + honest pre-routing beats fighting or retrying boundaries, and how unrestricted peers handle the out-of-scope slices cleanly without obfuscation or workarounds).
     - Show concrete proof that compliant GREEN pre-routing works: once we routed purely combinatorial, graph-theoretic, and spectral problems through `ant-router`, our live fleet went **3-for-3 with zero fallbacks** (`k = 5` odd-girth `N^2/121`, Frankl `27/55` & `23/47`, and EFGW non-dominating joins `s^- >= n`)!
  3. **Blinded Zero-Shared-Code Adversarial Verification:**
     - Explain why no machine-generated proof gets trusted on a single model's self-check: isolate the snapshot, strip author/model identity, require a different model family to write a **0-shared-code** exact rational verifier from scratch + try to break every boundary case (citing the `k = 5` audit checking `23` adversarial graphs across `6,248,249` tuples and explicitly testing `C_{11} + K_1` stationarity & split-class blow-ups!).
- Run a quick hygiene check (`0` em/en dashes, `0` `/home/` paths, `0` internal tracking IDs, `0` private repo names) and write a `<= 12L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/RECEIPT_POST4.md`.
