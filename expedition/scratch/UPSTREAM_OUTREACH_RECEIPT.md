# Upstream Collaborative Outreach Receipt (`SOP-23`)

- **Worker:** `@upstream-outreach` (`shipper.md` profile)
- **Public Reference Anchor:** `https://github.com/Moissanite-Labs/transverse-interp` (`main @ 5fda40778408b06f3490d1b74bb589bca25c5b96`, `isPrivate=false`, `license=MIT`)
- **Timestamp (UTC):** `2026-12-02T19:56Z`

---

## 1. Posted Upstream Issues (Live Verified)

| Target Repo | Issue # | State | Created At (UTC) | Live Issue URL | Title | Body File & Live LF SHA-256 |
| :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| `simplex-safety/character-counts` (`main @ 6f749f30`, `isPrivate=false`, `license=null`, `has_issues=true`, prior issues/PRs `0`) | `#1` | `open` | `2026-12-02T19:56:37Z` | https://github.com/simplex-safety/character-counts/issues/1 | `Converging independent results on prefix-KV attention bypass, sparse SAE dead zones, and Gemma-4-E2B non-normality (+ small reproducibility notes)` | `$HOME/Projects/expedition/scratch/UPSTREAM_FINAL_SIMPLEX.md` (`sha256:299d340248fe966a6405a0b447f522a4a76650fe0733c9ce51b09b5d80937861`, `6,831` B) |
| `dkarkada/symmetry-stats-repgeom` (`main @ 738ce8aa`, `isPrivate=false`, `license=MIT`, `has_issues=true`, prior open issues/PRs `0`) | `#2` | `open` | `2026-12-02T19:56:47Z` | https://github.com/dkarkada/symmetry-stats-repgeom/issues/2 | `Converging empirical findings on GL(d) vs. O(d) alignment & grokking controls (+ minor script-robustness & README v3 notes)` | `$HOME/Projects/expedition/scratch/UPSTREAM_FINAL_REPGEOM.md` (`sha256:d0114798e2daff50675c1c5a0e3e39191d1638303f7ca875af65213c5a1fab34`, `5,932` B) |

*(Note: Original staged drafts `UPSTREAM_DRAFT_SIMPLEX.md` and `UPSTREAM_DRAFT_REPGEOM.md` were preserved untouched on disk; live GitHub `.body` payloads matched `UPSTREAM_FINAL_SIMPLEX.md` and `UPSTREAM_FINAL_REPGEOM.md` byte-for-byte on LF normalization.)*

---

## 2. Independent Pre-Post Audit & Tightenings Applied

1. **Repo Privacy, License & URL Verification:**
   - Confirmed via live `gh api`: `simplex-safety/character-counts` (`private=false`, `has_issues=true`, `license=null`, `0` prior issues/PRs -> **Issue-only, zero copied code or verbatim excerpts**), `dkarkada/symmetry-stats-repgeom` (`private=false`, `has_issues=true`, `license=MIT`, `0` open issues/PRs -> collaborative issue + optional PR offer, no unsolicited PR opened), and `Moissanite-Labs/transverse-interp` (`private=false`, `license=MIT`, `main @ 5fda40778408b06f3490d1b74bb589bca25c5b96`).
   - Verified HTTP `200` on every cited URL (`Moissanite-Labs/transverse-interp` root, `platos-key-base-instruct/`, `superposition-grokking/`, `real-llm-tomography/`, `theory-lean/lean/TransverseDAG/BilinearCurl.lean`, and `https://arxiv.org/abs/2602.15029v3`).
2. **Law-3 / Law-4 Scientific Integrity Tightenings (`UPSTREAM_DRAFT_SIMPLEX.md` -> `UPSTREAM_FINAL_SIMPLEX.md`):**
   - **Unsealed Arm 3C steering disclosure guardrail:** Replaced the unqualified statement *"a follow-up disclosure that gradient-free curl steering collapses once train-split anchor selection is removed"* with strictly sealed Arm 3 metrics (`EAP-IG` wins `9/9` native ablation AUC cells; `EAP`/`HVP-AtP` dominate steering `41.7–81.2%` vs. `TDT_obl` `0.0–2.1%`) plus accurate framing of the repo README's pending-audit note flagging an active nested-CV re-audit of `TDT_skew`.
   - **SAE `L0=10` PC1–3 reconstruction error precision:** Verified directly from `sae_tiling/data/gemma-2-9b-tiling-sparsity.json` across `c = 25..36`: `min max_p = 0.0035`, `max = 0.0424`, `||proj_recon - b_dec||_2` minimum `0.010` at `c = 31`, and PC1–3 mean error `4.973` (`L0=10`) vs. `2.094` (`L0=60`) across `c = 25..36` (tightened from `4.938 vs. 1.884`).
   - **Self-swap layer range precision:** Verified from `platos-key-base-instruct/REPORT.md` Table 5.1: `L0..L19` is `0.0%`, `L22..L27` recovers `43.8–59.4%`, peaking at `56.2–59.4%` in `L25..L27` (tightened from `56.2–59.4%` across `L22..L27`).
   - **Superposition FLOPs & file-location precision:** Specified the exact winning $m/d \in \{2..4\}$ configurations (`(8,24)`, `(16,32)`, `(16,64)`, `(32,64)`) for `238–274x`; added `harvest_token_nulls.py` alongside `variance_by_grouping.py` for remaining-preserving nulls; fixed `hex_periodic/models.yaml` (404) to root `models.yaml`; added 3 crisp collaborative questions.
3. **Law-3 / Law-4 Scientific Integrity Tightenings (`UPSTREAM_DRAFT_REPGEOM.md` -> `UPSTREAM_FINAL_REPGEOM.md`):**
   - **arXiv `2602.15029v3` math & v1/v3 accuracy:** Verified Appendix B.2, Proposition 1, Corollary 2, and Appendix D Theorem 5 in `https://arxiv.org/html/2602.15029v3`; updated conservation law to `\frac{d}{dt}(W^\top W - W'^\top W') = 0`, added explicit `$...$` delimiters on inline LaTeX equations for clean GitHub Markdown rendering, and removed the inaccurate implication that Theorem 5 was missing in `v1` (confirmed `Theorem 5` / `Appendix D` already existed in `2602.15029v1`).
   - **Active Arm 3D roadmap framing:** Explicitly framed Whitened/ZCA Procrustes as exploratory in-progress work noted in the repo roadmap issue with zero unsealed numbers claimed; added 2 crisp collaborative questions and `(or except Exception:)` option on `prepare_enwiki.py:51`.
4. **Hygiene & Safety Verification:**
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <path> --safety-scan`: **PASS** (`0` leaks, `0` CRLF, `0` safety findings) on both `UPSTREAM_FINAL_SIMPLEX.md` and `UPSTREAM_FINAL_REPGEOM.md`.
   - Independent regex scan confirmed `0` internal expedition/swarm IDs, `0` local host paths, `0` model/CLI/agent names, `0` secrets, and `0` copied code from `simplex-safety/character-counts`.
