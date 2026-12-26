You are a fast, bounded repository aggregation and verification engineer for `Foundation-0/math0`.

### Mission: Sync `Foundation-0/math0#200` (`site/headliners-first`) for PRs `#253` through `#266` + Update Ledgers (Fast ~4-Minute Pass — Do NOT Run Corpus Sync!)
1. **Sync `site/headliners-first` on disk:**
   - Clone `https://github.com/Foundation-0/math0.git` (or fetch `origin/site/headliners-first`) into `$HOME/Projects/expedition/scratch/pr_stage/pr_math0_site_headliners_253_266` on branch `site/headliners-first`.
   - Fetch exact metadata for every PR from `#253` through `#266` (using `gh pr view <N> --repo Foundation-0/math0 --json number,title,headRefName,url` and the `HEADLINER_ENTRY.json` / `HEADLINER_ENTRIES.json` files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/`):
     - `#253` (`feat/erdos-open-solves-wave2` — Erdős `#324`, `#212` Erdős–Ulam, `#208` Part I!)
     - `#254` (`feat/erdos-open-solves-wave3` — Erdős `#364` spacing conjecture + `#885` sharp thresholds!)
     - `#255` (`feat/shifted-distinct-weighted-schur-thresholds` — complete 2-parameter $D_k(s)$)
     - `#256` (`feat/k4-spine-hyperbook-exact-frustration` — complete 2-parameter $K_4$-spine hyperbook frustration, 34 zero-axiom thms)
     - `#258` (`feat/spectral-online-conservation-and-helicoid-norm` — 100 pure-`Init` thms)
     - `#259` (`feat/erdos-open-solves-wave4` — Erdős `#700(a)` close-triple formula, 5-prime minima `21,630`/`48,174`, 9 forum disproofs)
     - `#260` (`feat/reversed-laguerre-dyadic-valuation-law` — reversed Laguerre dyadic valuation law)
     - `#261` (`feat/adversarial-frobenius-deletion-threshold` — sharp Frobenius threshold under adversarial deletions)
     - `#262` (`feat/higher-order-padic-odd-walls-and-kpoint-trees` — 166 pure-`Init` thms classifying prime-power displacement trees on $\ge 4$ points)
     - `#263` (`feat/davenport-support4-and-3d-box-spectrum` — 147 pure-`Init` thms, 2D/3D box Davenport spectrum & support-5 collapse)
     - `#264` (`feat/eight-row-bipartite-ramsey-multiplicity` — exact 8-row bipartite Ramsey $M_8(n,t)$)
     - `#265` (`feat/ks-spine-signed-frustration-law` — exact maximum frustration of $K_{2,3,m}$)
     - `#266` (`feat/q2-variance-record-and-nonhilbert-duality` — **251 pure-`Init` thms**, unrestricted $Q_2 \le 62.0188$, binary $Q_2 \le 56.837$, Non-Hilbert Krein Duality!)
   - Update `site/records.json` (`headliners` array, matching existing schema, clean British-English `apros` voice, ZERO duplicates, ZERO internal IDs, ZERO model/CLI/vendor names, ZERO `[REDACTED_SECRET:unix_home_path]` paths).
   - Run the site validator script in `site/` (confirm `0` errors / `0` duplicates / `0` leaks).
   - Commit locally on `site/headliners-first` with author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. **DO NOT push!**
2. **Update Ledgers in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`:**
   - Update `cartography/PI_IDEAS_LEDGER.md` (`LPI-176` closed at 64 PRs, `LPI-177` active routing, `LPI-178` 4-combo Ping-Pong launched) and append concise SHA-256 receipts for `#253`–`#266` into `verification/AUDIT_LOG.md`.
3. **Write a `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cc_sync_headliners_253_266/RECEIPT.md`** (new headliner count, validator PASS, commit SHA on `site/headliners-first`, ledger status).
