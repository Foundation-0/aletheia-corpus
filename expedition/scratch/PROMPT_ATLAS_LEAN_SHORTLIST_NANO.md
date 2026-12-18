# Task: Extract Surgical High-Signal PR Shortlist from `overlaps_and_alerts.json` (`vibe/mistral-5-0-nano`)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/overlaps_and_alerts.json` (253 KB) and any raw JSONs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/` to build a crisp, deduplicated, clickable-URL shortlist of the highest-convergence PRs in `facebookresearch/atlas-lean` for our exact research pillars!

## Extract Exact PR # + Title + Author + State + URL for:
1. **ALL matches** in small high-signal buckets: `ecdlp` (3), `H4` (2), `faulhaber` (1), `fejer_riesz` (1), `cerny` (9), `kerr` (13), `lattice_gaussian` (30), and genuine `erdos` problem PRs (filter out `198` Annals citation noise and year ints — list ONLY genuine Erdős problem PRs!).
2. **Top 15–20 most relevant matches** (filtered for genuine mathematical signal, not incidental mentions) in: `p-adic/supercongruence` (239), `bell` (72 — separate Bell polynomials vs Bell numbers vs Bell inequality!), `hankel` (49), `jacobson` (46 — separate Jacobson radical vs Jacobson entanglement/horizon!), `bernoulli` (top 15 supercongruence/number-theoretic ones), and `schur complement` / `effective resistance` / `delsarte` / `leech` / `kissing`.
3. Write two outputs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/`:
   - `HIGH_SIGNAL_PR_SHORTLIST.md` — full clean markdown tables with `https://github.com/facebookresearch/atlas-lean/pull/<N>` links.
   - `SHORTLIST_SUMMARY.md` — **STRICTLY `<=30` lines** summarizing the top 10–12 must-read PRs across our pillars (`Foundation-0/math0`, `incentre-lattices`, `gravity`/`continuum`/`fractals`, `Moissanite-Labs/siliquant`) and noting any false-positive keyword collisions (e.g. Jacobson radical vs Ted Jacobson, Bell inequality vs Bell numbers).
