# FINDINGS — Conjecture Excavation (2026-12-26, SOP-9/18/19)

**Repos (both pushed today):** R1 `1337isnot1337/solved-conjectures` (main, 19,519 files, 473 open issues, **36 open PRs**, 4 branches, 98 merged/last-100); R2 `google-deepmind/formal-conjectures` (main, ~20MB, 3571 open issues, **≥100 open PRs**, 41 branches). R1 sibling repos: no new math sibling since 12-20; freshest are `bsd-further`, `erdos-99`.
**Activity:** R1 had a heavy 2026-12-26 Lean-formalization merge wave (Erdős solves, symmetric root counts, induced trees). R2 added KPZ-FPP, Goldfeld proposed proof, CayleyGraphHamiltonicity, DavenportConstantRank3, Pósa–Seymour, Moore-graph-57 PR, Erdős-143-false, Ufnarovski–Åhlander counterexample.
**Interpositions:** 12 bare-operator (Stage-B) runs via `portal_ingest_interpose.py`. **Only 3/12 passed Law-5 `EXACT_OPERATOR_VERIFIED` (24 verified convergences):** green42_cohn_elkies (8/8, +SiliQuant pillar), bukh_independent_distances (8/8, +Foundation-0), spherical_cap_discrepancy (8/8, spans pure-math Lean AND Bayt al-Ḥikma SOP-16). Other 9 = candidates or rejected lexical-smuggle.
**Negative (no bridge):** Laver/left-distributive/Drápal = ZERO (grep hits were "smallAverage"/"Lubetzky"/"Foreman&Laver" false-positives); Taletskii k=4 = 0 direct; EIM-1 = none; HASM = none.

**Top-5 frontier strikes (ranked):**
1. **Green42 `CohnElkiesOptimal` unsolved dimension** — R2 `FormalConjectures/GreensOpenProblems/42.lean`; d∈{1,2,8,24} solved, rest open; our SiliQuant/SphereMap exact-rational + Pick certificates; N1; kill: preempted if cert exists in math-inc/Sphere-Packing-Lean.
2. **Bukh independent-distances `1+k/6` planar bound / transfer** — R1 `results/bukh-independent-distances/`; README says these "not covered" in Lean; our independent-set+spectral edge; N1/N2; kill: re-check FORMALIZATION.md.
3. **Spherical-cap discrepancy cube-root leading term** — R1 `Def_Prove2MeErdosSphericalCapDiscrepancy.lean`; open mission; our t-designs/covering-density + Bayt al-Ḥikma; N1; kill: goal.lean already proved.
4. **Moore graph 57 `d²+1` card variant** — R2 `Wikipedia/MooreGraph.lean`, open PR #12428; our Faddeev–LeVerrier/spectral edge; N2 (existence=N0, avoid); kill: PR #12428 merges first.
5. **Erdős 934 `h_t(d)` exact-rational bound** — R2 `ErdosProblems/934.lean`; improve 253/225 or exact small h_3(d); our exact-rational tooling; N1/N2; kill: sub-case already Palomar-proved.

**Artifacts:** `CONJECTURES_EXCAVATION_REPORT.md` (full), `interpose/*.json` (12 raw), `r1_files.txt`, `r2_formal-conjectures/` (depth-1), scratchpad `excavation/*.md`. Read-only: no writes to either repo.
