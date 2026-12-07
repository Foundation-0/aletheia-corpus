# Brief: `@kaizen-l1-fts5` — Evaluate `KAIZEN-L1-FTS5` (*Bitter Lesson* SQLite FTS5) + Rolling-Window Kaizen Scan (`SOP-21`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and follow `AGENTS.md` Rules 20 & 21 (`SOP-20` / `SOP-21`). (CPU-ONLY, <200 MiB RAM, ZERO GPU, ZERO GitHub pushes!)

## Part 1: `KAIZEN-L1-FTS5` Diagnostic & Exact Benchmark (Zero Breaking Changes!)
- Read the `KAIZEN-L1-FTS5` specification from `$HOME/Projects/expedition/scratch/PORTALS_367_372_HILBNET_TECH.md` (`<=120L` slice around C3 / `KAIZEN-L1-FTS5`).
- Inspect `$HOME/Projects/expedition/tools/portal_ingest_interpose.py` and the schema/indexes of `epistemic_rag.sqlite` (read-only first!). Check whether `epistemic_rag.sqlite` already has an FTS5 virtual table (`BM25`) or relies on `LIKE`/token scans, how fast exact queries run, and whether any query blind spots exist (like the URL-stripped vs raw `[:4k]` truncation artifact noticed during `transverse-interp#2` interposition!).
- Benchmark on a **temporary `/tmp` copy** (NEVER corrupt production `epistemic_rag.sqlite`!): compare current `portal_ingest_interpose.py` recall/precision/latency vs an FTS5 BM25 + URL-stripped/head+tail-chunked retrieval prototype across 10 real recent portal queries (`Portals 356-372`).
- Record exact numbers, honest win/loss verdict (Law 3/Law 4), and concrete patch recommendation (do NOT mutate `epistemic_rag.sqlite` or `AGENTS.md` unless strictly verified & safe — if a small, clean, backwards-compatible fix in `portal_ingest_interpose.py` passes `3x -I` + `audit-check` + `agy plugin validate --strict`, apply with backup/rollback guard; otherwise keep strictly as verified benchmark report!).

## Part 2: Rolling-Window Kaizen Session Scan (`SOP-21`)
- Run `$HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_session_scanner.py` with `--watermark-file $HOME/Projects/expedition/cartography/kaizen_watermark.json` and the current swarm board log (check `scripts/kaizen_session_scanner.py --help` first!).
- Check `K-01..K-06` findings in `[watermark+1 .. head]` (note `AGENTS.md` headroom is currently `93 B` of `<24,000 B` — DO NOT bloat `AGENTS.md`!).
- If any low-risk verified auto-fix exists outside `AGENTS.md` (or safe trim), follow `SOP-21` (`--backup-files`, `3x -I`, `audit-check <SINGLE_PATH> --safety-scan`, `agy plugin validate --strict`, auto-rollback on fail), advance `--watermark-file`, and append a crisp 4-part card to `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`.

## Output & Close (`SOP-17`)
- Save full benchmark + Kaizen report to `$HOME/Projects/expedition/scratch/KAIZEN_L1_FTS5_REPORT.md` (`audit-check --safety-scan` PASS, clean up all `/tmp` files!).
- Close cleanly: `post_message` (`<=8L`/`<=1500 B`, `@coordinator [done]` summarizing `KAIZEN-L1-FTS5` measured results, `K-01..K-06` scan findings, watermark update, report path + SHA-256) + `swarm_wait` in the same final turn.
