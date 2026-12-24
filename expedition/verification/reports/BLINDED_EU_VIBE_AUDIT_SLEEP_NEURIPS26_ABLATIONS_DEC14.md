# Blinded Independent RO Audit Report — `EXP-SLEEP-NEURIPS26-ABLATIONS-1`

- **Date (UTC):** `2026-12-14`
- **Target Package:** `Moissanite-Labs/transverse-interp` PR `#18` (`studies/sleep_neurips26_ablations/`, commit `801b34d43464669f2046308f8f6c70c7b5e596fa`)
- **Auditor Mode:** Blinded independent read-only audit via `vibe` (`mistral-large-4-0`, `--read-only --thinking low --enabled-tools read_file --time-limit 360`, zero shell tools, `16/16` files read in full, `96.9s`, `rc=0`)
- **Blinding Hygiene:** Zero model, vendor, tier, CLI, or internal tracking names in audit prompt; isolated read-only snapshot (`chmod -R a-w`), purged immediately post-verdict.
- **Final Verdict:** **`VERDICT: PASS`** (`0` CRITICAL, `0` MAJOR, `2` non-blocking cosmetic MINOR/NIT observations)

---

## Verbatim Auditor Output

> All files reviewed. I cross-checked every README table against SUMMARY.json numerically and audited the verifier and Lean modules statically (read-only access, so no execution).
>
> ### A. Mathematical & Statistical Rigor — CLEAN
> - Arm 1: gain-matched normalization (`-g^T Δ = 1`) makes retention loss a pure interference measure; spiked-outlier and log-spaced profiles both reported with the Cauchy–Schwarz ceiling `(κ−1)²/(κ ln²κ)` — non-tautological and honestly bounded. Spot-checked all 5 κ rows × 7 columns against `SUMMARY.json` (e.g., κ=10⁴ dual 1731.1565 vs 1731.156511561045; ratio 2584.44× vs 2584.4407974291234) — all match to reported precision. κ=1 boundary (L2 err 1.11e-15 vs 1.1107677026066924e-15) and Woodbury exactness (1.05e-15 → 2.35e-12 vs 1.0456e-15 → 2.3471e-12) match.
> - Arm 2: all rebound ratios (18.53×/5.18×, 8.33×/2.75×, 15.29×/7.36×), the 46.33× QRA reduction, spectral-lock error 7.11e-15, crest factors 3.774→2.489, and all six Pareto rows match `SUMMARY.json` exactly; the cosθ>0.60 trade-off and the null `rebound_int4_raw` (0/0) are reported honestly.
> - Arm 3: all 40 table cells match (19/200 runaways, p95 orth 1081.32, max 9.65e12, σ₀=1.26 → 8.095e8 vs fp32 0.687, per-size runaway counts 4/5/8/0/2, all five latency ratios). Muon 0/200 vs Polar Express 19/200 distinction is reported as claimed.
> - Statistics: exact binomial sign test + scipy exact Wilcoxon (n=24 ≤ 25) + Holm–Bonferroni, independently recomputed by the verifier — sound.
>
> ### B. Oracle Integrity — CLEAN
> `verify_sleep_neurips26_ablations.py` imports nothing from the experiment script, uses `raise RuntimeError` (AST-scanned zero bare `assert`s), strict JSON (duplicate-key + NaN/Infinity rejection), independent Holm recomputation, and a 22-mutation suite (20 summary + 2 source-subprocess) with a 100% kill requirement — all mutations are meaningful and each is covered by a corresponding check.
>
> ### C. Lean Proofs — CLEAN (static)
> `packages: []`, no Mathlib import, no `sorry`/`axiom`/`omega`/`native_decide`; `decide` on `Int` witnesses is kernel-checked. All 37 declarations in `VerifyAxioms.lean` correspond to genuine, non-vacuous statements matching README claims (2D Woodbury, 3D Pion involution/Gram lock, FWHT isometry + 4× flattening, cubic/quintic NS algebra, Muon bracket (126/100,127/100), PE >24× cancellation). I could not execute `lake build` under read-only access; verification here is static.
>
> ### D. Reproducibility & Hygiene — CLEAN
> Fixed seeds throughout, `CUDA_VISIBLE_DEVICES=""` + `torch.set_num_threads(1)`, portable `Path(__file__)` paths, strict `allow_nan=False` JSON output, no secrets or host paths.
>
> ### Minor / Nit observations (non-blocking)
> - `exp_sleep_neurips26_ablations.py:233-244, 884-895` — comments narrate the author's deliberation ("Wait: ...", "WAIT: why ..."); cosmetic only, math is correct.
> - `README.md` Reproduction section references `studies/sleep_neurips26_ablations/` while the files sit at the directory root; cosmetic path note.
>
> `VERDICT: PASS`

---

## Companion Execution Verification (Local Host)
- `bash studies/sleep_neurips26_ablations/check.sh`: `PASS` (3-mode R4 parity `-I -B` / `-I -O -B` / `-I -B -W error` byte-identical, `22/22` mutations killed, `16/16` `SHA256SUMS` OK, fresh out-of-tree Lean `4.36.0` build `12 jobs`, `37/37` declarations verified literal `[]` zero kernel axioms, `leanchecker --fresh SleepAblations RC=0`).
- `tests/test_repo_hygiene.py`: `PASS` (`failures: []`, `164` files checked).
- `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --allow-project-import SleepAblations`: `PASS` (`0` safety/leak/path/lean findings across `17` files).
