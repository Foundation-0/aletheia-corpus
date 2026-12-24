# LPI-320 receipt: NeuroBench transfers, run telemetry, claim ledger (2026-12-24)
Status: all 5 deliverables done, all gates green. Nothing committed or pushed. `AGENTS.md` unchanged (23,994 B, fddce6903b5d7ff6). Engine code unchanged. No ML.
1. **Profiles:** 3-line perturbation / controls / frame-parity gate in `probe.md`, `engineer.md`, `verifier.md`.
2. **Telemetry:** `ext_worker_run.py` appends one record per finished or timed-out run after printing its receipt; planted faults never change the exit code. One real run is logged.
   `--rollup-atif` prints success, median time and cache ratio per (cli, model). It never writes the DB (40,857 B, unchanged) or affects routing.
3. **Claims:** `claim_ledger.py` (`record`, `verify`, `summary`), append-only; also `runtime_doctor.py claims` (63 ms). No ledger file exists until the first `record`.
4. **Kaizen:** `--full-verify` now runs the compiler's own full pass (46 s, 84,280 files, valid when run directly) and a failure holds the push; 5 repos added; the scanner keeps `last_compaction_utc`,
   even if it is pinned mid-scan. `weft` and `kernels` have no standard local clone, so they report PR counts only.
**Gates:** pareto selftest 28/28 + live DB 7/7; plugin 15/15 files, 190/190 tests; engine 29/29 files, 317/317 tests; each in `-I -B`, `-I -O -B`, `-I -B -W error`.
`agy plugin validate --strict` rc=0; reanchor rc=0 (1.24 s); diagnose 1.06 s; pre-turn hooks 147.6 ms (sum of 4 medians); 0 bare asserts in changed files; 0 `__pycache__`. Nous-only guard still rc=2 on openrouter.
**Read before relying on it**
- The 28 controls now test the selector on a frozen DB (corpus `536447af3` + 2 hy4.1 rows), not today's routing. The live DB gets 7 status-independent checks instead.
- C20 (hy4.1-flash first) and C26 (Codex sol/terra in panels) cannot both hold in one DB, so C20 activates the hy4.1 rows only for itself. If the Codex ban is lifted, C26 needs a new decision.
- `ctx_cliff_risk` is about one request, not the run total, which passes 300k in most long runs. Codex and Muse report only totals, so theirs is `null` above 300k.
- `expect_present` is false for files the run did not write. Success means exit 0 plus deliverables, not reviewed quality. Runs stopped by a signal are not logged.
- Ledger `VERIFIED` means the evidence exists and is unchanged, not that it proves the claim.
**Backup:** `~/.cache/aletheia-kaizen/backups/lpi320-neurobench-pass2/` (`SHA256SUMS` checks OK). **SHA-256:**
```
ab53f0f8b02a5b6e15178b6ab5f92c298e79cb61ff47d6bd585ee3e17ec7fdda profiles/probe.md  579ff6354614b3862eb9d0931539f3b2d4738734c109eb30e52b224d6ccf7574 profiles/engineer.md
c174b07c5ba11f47c1b986c39e1e60f838716f8f3a14b1a13263602957c9de37 profiles/verifier.md  a637360233bfbaff0ac68d0070191ca0bfb0ce2c58359fb559a36f560137c67e scripts/ext_worker_run.py
d7708522d0bc84e7f2c3d9aa056350785cf435de58a6e38cb822bdaa44979613 scripts/select_pareto_model.py  906a6178620446f8805da0432372ac70410b4fc109169bec63a48b2d93eea983 scripts/claim_ledger.py
ff8a83a4bf2285966896ba719a9dbef73b811a3a7c3e4ceba1329b82c91d3c8d scripts/runtime_doctor.py  21aac9c69d19db30bdcf79dc74018e8d0bbc4ea36fec7ea50c3a0156bdf2cf5f scripts/kaizen_mechanical_sync.py
2dfb4c3fedd19d5449780bed4fbddbaefbc16f668f68d747c0741ee21c5b42d5 scripts/kaizen_session_scanner.py  da8bcdbdca9ca2ac86b5d40392b33c482b22b53934facd7326421c806a45ef6f data/model_pareto_selftest_fixture.json
2c8887ae31282e185cf02d694024da97140b032de6f727180c411fbadf41bd31 tests/test_atif_telemetry.py  479f035ba8ed4bb63bfd01cdc27a24319fc9259e89eaa554b27a1cc1c0bf72af tests/test_claim_ledger.py
816f863c17b560bcaa4bc78cb59c2a4ea24e93a8369808b1a66a0ffe3c2e6971 tests/test_kaizen_sync_and_scanner.py  80f5787e6f222dcca57a12c4f32a2afe3b0432cc5897efd761e93aadc6f1936b tests/test_context_hygiene.py
54f6341a3253ddd5e4c821348547466716e1a18f53286d69bbf703bb35e3dd4c tests/test_ext_worker_pgroup.py
```
