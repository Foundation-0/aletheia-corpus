# REVIEW-ASKA-FUNI-FRAME-GROK47-R4 — Cross-Family R4 Structural/Thermal Sign-Off of `aska-physical/funi-frame`

- **Review ID:** `REVIEW-ASKA-FUNI-FRAME-GROK47-R4`
- **Timestamp:** `2026-11-25T10:18Z`
- **Reviewer Provenance:** xAI **Grok 4.7 Build Fast** (`grok-4.7-build-fast`, `--reasoning-effort medium`, via `grok 1.0.92`, `--no-subagents --disallowed-tools search_replace`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Repository & Target Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-funi-frame-physical-fix/` — branch `fix/virtual-work-roof-pcm-convection-ntu-and-cop-ta` @ `2547213b4663baef426adcd2a9b914bebb36da0e` (additive DCO commit atop `42d798e4091d9a3d4be5f134731e9c1e44dae140`; delta `4 files, +44/-4`; total vs `origin/main` `4 files, +520/-55`)
- **Post-Review Repo Hygiene:** `git status --porcelain` verified empty (`HEAD 2547213b4663baef426adcd2a9b914bebb36da0e` untouched)
- **Verdict:** **`APPROVE`** (**UNANIMOUS DUAL CROSS-FAMILY `APPROVE` COMPLETE** alongside `REVIEW-ASKA-FUNI-FRAME-GLM53.md` — ready for public Ready PR push!)

---

## Independent Verbatim Reviewer Output

**APPROVE** `aska-physical/funi-frame` at `2547213b4663baef426adcd2a9b914bebb36da0e`. The R3 camber-ordinate preference is closed. The commit is additive on parent `42d798e4091d9a3d4be5f134731e9c1e44dae140`. The working tree was clean after the runs.

### Commit

`git log --oneline -n 4`:

```
2547213 Emit prestress-only, dead-load, and net dead+prestress roof camber fields in certificate and tests
42d798e Replace 0.18 roof deflection with parabolic virtual work, add PCM convection/isothermal-NTU rate limits and state-dependent COP(T_a)
17d05bb v0.1.1: report unlocked compute in IT power; add the sorption re-cooling limit
c59e36c Answer the review of d3e3cb6: complete the declared-input lists, extend control 14, pin -O
```

`HEAD^` is `42d798e4091d9a3d4be5f134731e9c1e44dae140`. Signed-off-by Shahid Arifuddin, 2026-11-25 04:12:35 -0600.

Delta vs parent: 4 files, +44/−4 (`README.md` 2, `results/certificate.json` 3, `tests/test_physical_hardening.py` 23, `verify.py` 20). Delta vs `origin/main`: same 4 files, +520/−55.

### Camber fields

`domain_1_funicular_radiative_roof` in `results/certificate.json:27-29`:

- `delta_vault_prestress_only_mm`: `-117.19` (`w = 0`, active `P_sma`)
- `delta_vault_dead_load_only_mm`: `23.97` (`w_dead = q_dead * w_bay`, prestress `0`)
- `delta_vault_dead_plus_prestress_mm`: `-93.21`

`verify.py:222` sets `w_dead = q_dead * w_bay`. `verify.py:229-237` solves the three cases with `_solve_parabolic_tied_arch_virtual_work` (`0.0` load + `P_sma * 1e3`; `w_dead` + `0.0`; `w_dead` + `P_sma * 1e3`). `verify.py:255-257` stores `round(..., 2)`.

`README.md:16` matches the certificate verbatim: `-117.19 mm` pure prestress-only at `w = 0`, `+23.97 mm` dead-load take-up, `-93.21 mm` net dead + prestress, then `+128.18 mm` live load and `34.96 mm` service (`L/686.4`). The claimed hundredths are the 2-decimal rounding of `-117.187`, `23.973`, and `-117.187 + 23.973 = -93.214`. The solver returns already-rounded ordinates, so those third decimals were not printed again. The emitted hundredths match that rounding. `-117.19 + 23.97 = -93.22` and `-93.21 + 128.18 = 34.97` (0.01 mm from independent rounding). `23.97 + 128.18 = 152.15` matches the unprestressed ordinate exactly.

### Tests

`tests/test_physical_hardening.py:59-61` pins `-117.19`, `23.97`, `-93.21` at `places=2`. Superposition is pinned at `delta=0.015` (covers the 0.01 mm rounding residual):

- `test_physical_hardening.py:62-66` — prestress + dead == dead + prestress
- `test_physical_hardening.py:67-71` — dead + prestress + live == service `34.96`
- `test_physical_hardening.py:72-76` — dead + live == unprestressed `152.15`

`T_sma_C=25.0` is at `test_physical_hardening.py:83-86`: service deflection equals the unprestressed ordinate, prestress-only camber is `0.0`, and dead + prestress equals dead-only.

### Live receipts

Isolated system `/usr/bin/python3 -I` cannot import `sympy` (`verify.py:8`, prompt invoked system `python3` rather than venv Python). With `sympy` on `PYTHONPATH` (`-B`):

- `python3 -B verify.py` — `[PASS] funi-frame v0.1.2 (16/16 controls, PUE=1.074, WUE=0.0 L/kWh, Rack=9e-05 g_rms): OK` exit 0
- `python3 -O -B verify.py` — same 16/16, exit 0
- `python3 -B -W error verify.py` — same 16/16, exit 0
- `python3 -B -m unittest discover -s tests` — `Ran 7 tests in 35.681s` `OK` exit 0

Direct `solve_funicular_roof()` returned prestress `-117.19`, dead `23.97`, net `-93.21`, service `34.96`, unprestressed `152.15`, incremental live `128.18`. At `T_sma_C=25.0`: prestress-only `0.0`, dead + prestress `23.97`, service `152.15`. `git status --porcelain` was empty. `verify.py:596` rewrites the certificate only on drift, and it did not rewrite.
