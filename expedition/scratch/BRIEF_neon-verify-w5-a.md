# Pure-Neon Dual Verification & PR Staging Brief: Wave 5A (`cloud1_w5` Shifted Distinct Weighted Schur + `cloud2_w5` $K_4$-Spine Hyperbook Frustration)

You are a Pure-Neon (`gemini-4-neon-xhigh`) mathematical verifier, SOP-27 prover, and PR stager.

## Two Breakthroughs to Verify, SOP-27 Upgrade & Stage Locally (DO NOT PUSH!)

### Track 1: `cloud1_w5` — Exact Shifted Distinct Weighted Schur Thresholds $D_k(s) = (k^2 + 3k + 1)s + k + 2$
- Sources:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w5_erdos_coverings_sidon_bh/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w5_erdos_coverings_sidon_bh/PART2_PYTHON.md`
- Verify Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, `leanchecker -v` & `--fresh` PASS, axioms `⊆ [propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`).
- Run `3x R4` exact Python (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s, 0 floats, positive + negative controls).
- Quick SOP-27 peel: check $k=1$ (distinct shifted Schur $x+y=z$ on $[s,N]$!) or sharp boundary / uniqueness of avoiding coloring — upgrade cleanly in Lean if immediate!
- Stage `/tmp/pr_math0_shifted_distinct_weighted_schur` (`branch: feat/shifted-distinct-weighted-schur-thresholds`, under `studies/shifted-distinct-weighted-schur/`, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, `apros` voice, ZERO leaks, ZERO `.olean`).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud1_w5_erdos_coverings_sidon_bh/verified/{PR_BODY.md,HEADLINER_ENTRY.json,FINDINGS.md}`.

### Track 2: `cloud2_w5` — Exact Maximum Frustration of Mixed $K_4$-Spine Hyperbooks $F(K_4 \vee (mK_1 \sqcup nK_2)) = \lfloor(24 + 10m + 25n)/8\rfloor$
- Sources:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w5_signed_clique_book_general/PART1_LEAN.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w5_signed_clique_book_general/PART2_PYTHON.md`
- Verify Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, `leanchecker -v` & `--fresh` PASS, preserve ZERO axiom dependencies if achieved!, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`).
- Run `3x R4` exact Python (0 bare `assert`s, 0 floats, positive + negative controls).
- Quick SOP-27 peel: check small cases $m < 5$ or $n = 0$ (exact threshold where $F(K_4 \vee mK_1)$ deviates from $\lfloor(24+10m)/8\rfloor$, e.g., $F(K_4)=2 < 3$!) and include exact boundary table/witness!
- Stage `/tmp/pr_math0_k4_spine_hyperbook_frustration` (`branch: feat/k4-spine-hyperbook-exact-frustration`, under `studies/k4-spine-hyperbook-frustration/`, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, `apros` voice, ZERO leaks, ZERO `.olean`).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud2_w5_signed_clique_book_general/verified/{PR_BODY.md,HEADLINER_ENTRY.json,FINDINGS.md}`.

## Final Turn
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for both PR bodies. Validate both `HEADLINER_ENTRY.json` against `build_site.check_records` if present. Call `post_message` (`<=8L`, `<=1500 B`) starting with `@coordinator [done]` with exact theorem counts, axiom status, SHA-256s, staged paths/branches/commits, and `LPI174_ESCALATE: YES/NO`, then call `swarm_wait`.
