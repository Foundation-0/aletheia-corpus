## What this adds

Packages five finite-panel studies of Qwen2.5 SwiGLU interventions: Peel 7 readout and Q inversion, gauge and whitening controls, Peel 8 interaction, Peel 9 Value27 freezes, and the four-corner analysis. Includes original probe scripts, scoped reports, receipts, recorded output hashes and reproduction prerequisites in a separate `swiglu-circuit-map` directory.

## Findings and limits

Value27 freezes increase target wins in the tested B/I panels; static top-64 localization fails. The synthetic routing comparison does not isolate a natural mediator, and the rank-60 readout observation motivates rather than establishes calibration gains. The 150 swaps per model come from 25 prompts. General circuit uniqueness, family-wide claims, training causes and quantization benefits remain open.

## Verification

All six Python files compile and contain zero AST `assert` statements. The 19 added files are scripts, Markdown and a small SHA manifest; no weights, host home paths or matching common credential patterns were found. Stored output hashes match the receipts. The W17-C analysis and Peel 9 snapshot audits were also rerun once and matched their recorded SHA-256s. The original three-run records are described in the README; model runs were not repeated for this packaging PR. The probes need earlier campaign scripts, pinned JSON inputs, checkpoints and an appropriate Python environment, none of which are included here.

## W18-A interval and W17-B ChainSearch additions

W18-A's stored E1 five-point Value27 experiment reports Base wins 63→53→46→38→30 and Instruct wins 75→70→67→58→48. All 30/30 and 48/48 endpoint-shared wins persist at sampled interior points. Instruct index 55 wins only inside and belongs to the 10 predicted candidates; neither model has an interior-only winner outside its predicted candidate set. This is a finite floating-point grid check, not a proof over every real interpolation value. E2/E3 and model-run reproduction were not performed for this packaging update. The included JSON matches the prior three-run SHA-256 `e8cb67bd5b192059ecd093394eb1e71f0b02a863f723aa18d02a2a97a3bc4e8c`.

W17-B adds an independent standard-library exact-integer ChainSearch verifier and a scoped bridge to the E1/E3 intervention-design questions. It exhausts 2,459 states to show 425 is unreachable from `[3,10,10,50,81]`, checks `[3,6,10,75,500]` reaches 425 via `500−75`, and verifies the 30,965,760 raw pre-deduplication constructions. The preserved historical output mentions a preceding `10*50` calculation, but 50 is absent from that listed live state; the corrected check uses the direct witness. All three isolated modes freshly produced SHA-256 `b08ae425d85c6c316fdfc81665627012c1fd51f229b77cb9b369f45fda0548b6`. This does not reproduce the paper's model-steering results.

The 10 changed files have zero AST asserts, home paths, common credential-pattern matches, or weight files; both added scripts compile and the staged diff passed `git diff --check`. The repository-wide hygiene test fails on two pre-existing internal-label matches in unchanged W16-A and W17-C reports; no new file triggers that test.
