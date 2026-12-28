# Blinded 7-Gate Audit Verdict: Observer Medium Deconvolution Real-Silicon Study

Audit type: strict independent blinded verification, CPU-only (`CUDA_VISIBLE_DEVICES=""`,
`PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`). The GPU was never touched or queried.
All gates were executed on a temporary copy under `$HOME/.cache/aletheia-snaps/g11_audit/`
(stale copy removed with `chmod -R u+w` first; snapshot deleted cleanly after finishing).
The read-only original `deliverable/` was verified untouched before and after
(`sha256sum -c SHA256SUMS` exit 0, 53/53 OK, both times).

## VERDICT: PASS

Defect counts: R1_critical = 0, R2_major = 0, R3_minor = 1.

## Gate table

| # | Gate | Result | Evidence |
|---|---|---|---|
| 1 | Integrity, size & hygiene | PASS | `sha256sum -c SHA256SUMS` exit 0, 53/53 OK, 0 missing, 0 untracked except `SHA256SUMS` itself. Zero weights (`.safetensors/.bin/.pt/.pth/.gguf`), zero ELF/`.so`, zero `.lake/`/`__pycache__`/`.pyc`/`.log`, zero `/home/` or `/Users/` paths in any file, zero em dashes (U+2014) anywhere, zero internal track/SOP/audit/LPI IDs in `README.md`/`RESULTS.md`/`src/`. Size 4,301,999 bytes = 4.10 MiB <= 10 MiB. Manifest SHA-256 `9d513320c47af88835aa6e2f3cea9c42a4b2888d419493457a304d06de9fa7a6` matches the receipt. |
| 2 | CPU replay & 3-mode determinism | PASS | `reproduce_cpu.sh` exit 0, empty stderr. All 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) exit 0 with empty stderr and byte-identical stdout; stdout also byte-identical to `results/summary.json`. stdout SHA-256 `ec6e01e38f854769360545bd5e28a5adbdc9499e9dc8a5e69c54b8d5ab289b8d` matches the receipt digest exactly. AST scan of all 13 `src/*.py`: 0 bare `assert`s, 0 shadowed nested loop/comprehension variables, all files parse clean. |
| 3 | Zero-shared-code numerical reconciliation | PASS | Fresh one-off parser (outside `deliverable/`, sharing no code with `src/`) recomputed everything from raw `results/` artifacts. Exp 1 (Dory-2.0-4B v4 rank8): per-window means, pooled NLL/fitted-NLL/KL/agreement, PPL = exp(NLL), all 7 arms match receipt full precision; local MSE raw 0.2622688 -> dark 0.2036684 -> rank8 0.1610434 (38.6% reduction vs raw); KL reduction 0.8092560%; wins [raw, fitted, KL] = [1, 1, 8]; NLL change -0.0031776963 nats; tail(21)/bulk(2027)/total decomposition recomputed from `reference-lens.json` losses matches exactly (total dKL = -0.0004245773, dLabel = +0.0036022735, dNLL = +0.0031776963, identity dNLL = dKL + dLabel holds); all paired latency/speed/Work-per-J medians match. Exp 2 (Qwen2.5-0.5B KV-Value pilot): all 8 arms match; transfer ratios pilot 1.0035719872 (Head1 1.0056264400, Head2 1.0015985966), orth 1.0122077465, scramble 1.0050206184, iso 0.9997444749 all match; KL fraction -0.0256898943, wins [14, 14, 12]. Exp 3 (seeds 11/22/33): accuracy, hard accuracy, NLL, early-exit rates for all 9 arms x 3 seeds recomputed from `pred`/`loss`/`deep`/`labels`/`hops` and match; per-hop correct counts and distinct-prediction counts match the RESULTS.md hop table; paired medians and thresholds match; `clean_hard_zero_fraction` = 1.0 on all seeds. Cross-checks of `summary.json` vs raw artifacts vs RESULTS.md display values vs receipt: ZERO numerical discrepancies (hundreds of assertions, 0 failures). |
| 4 | NVML telemetry & hardware disclaimer | PASS (1 R3_minor, see below) | Independent re-derivation from raw `*.csv.gz` samples: all 356 timed deployment windows and 27 timed warmups have effective sampling >= 99 Hz (worst 99.926723 Hz) and max interior gap <= 50 ms (worst 12.4081 ms); per-interval `sample_count`, `measured_hz`, `max_sample_gap_s` all reproduce from raw samples. Each of the 6 whole-stage traces has exactly one gap > 50 ms (53.48-70.08 ms), all within the first second (+0.024 to +0.051 s) and outside every paired interval; RESULTS.md line 173 explicitly flags this: "Whole-stage energy therefore fails the sampling check." Disclaimer ("Uncontrolled laptop. GPU board only, excluding CPU and RAM...") present verbatim in `README.md`, `RESULTS.md`, and all 6 `*.nvml.json` files (stage-level and per-run). Peak board memory 3,535.1875 MiB <= 5.8 GiB ceiling; `cleanup_bytes` = 0 (Live(B) = 0) on every teardown; exit board state 2 MiB, 0% utilization on all 6 stages. R3_minor: `README.md` states the timed-interval sampling rule and that whole-stage time includes setup/teardown, but does not itself explicitly repeat the whole-stage startup-gap invalidation that `RESULTS.md` states (README delegates measurements to RESULTS.md and makes no contrary validity claim). |
| 5 | CUDA source compile-cleanliness | PASS | `nvcc` 13.4 available. Both `src/project.cu` and `src/dispatcher.cu` compile clean with `nvcc -c -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror,-Wconversion -std=c++17` (exit 0, zero warnings; objects written to the audit `nvcc_chk/` dir, since deleted). Zero `cuGraphInstantiateWithFlags` / conditional graph nodes in either file; the depth dispatch uses host-side conditional launch of a second pre-instantiated graph, not device-side conditional nodes. |
| 6 | External writing & honest negative-result framing | PASS | `python3 -I -B .../verify_apros_gate.py README.md RESULTS.md --dupes --strict` inside the copy: PASS both files, 0 failures, 0 warnings, exit 0. `RESULTS.md` opens with "None of the three proposals met all its conditions" and marks every preregistered gate with explicit +/- signs; all three experiments are headed (FAIL). The Exp 3 premise failure is not hidden: the hop table shows hard-query accuracy at chance (1/32) with a single distinct predicted class on 3-4 hops for every arm, and README states the pointer leakage is deliberate. The whole-stage NVML startup gap is explicitly flagged in RESULTS.md. No spinning or cherry-picking detected. |
| 7 | Defect classification & clean teardown | PASS | Findings classified below. Snapshot `$HOME/.cache/aletheia-snaps/g11_audit/` removed with `chmod -R u+w` first; confirmed gone. Original `deliverable/` re-verified after teardown: `sha256sum -c SHA256SUMS` exit 0, 53/53 OK, no stray files. |

## Findings

| ID | Class | Finding |
|---|---|---|
| F1 | R3_minor | `README.md` does not itself explicitly state that each whole-stage NVML trace contained one > 50 ms startup gap that invalidates whole-stage energy claims; it states the 90-110 Hz / 50 ms timed-interval rule and notes whole-stage time includes setup through teardown, and delegates measurements to `RESULTS.md`, which does flag the invalidation explicitly (line 173). No false or misleading claim is made in README.md; this is a documentation-completeness observation only. |

Inspected and cleared (not defects): `src/verify_cpu.py` uses the generic English verb
"audit" as internal function names (`audit`, `audit_trace`); these are not internal
track/SOP/audit/LPI identifiers, and no such IDs appear in any package file. The companion
receipt (outside the package, read-only reference) contains frozen-manifest filenames with
internal project codenames; the receipt is not part of the audited package and the gate
scope (`README.md`/`RESULTS.md`/`src/`) is clean.

## Key hashes

| Item | SHA-256 |
|---|---|
| Manifest (`SHA256SUMS` file) | `9d513320c47af88835aa6e2f3cea9c42a4b2888d419493457a304d06de9fa7a6` |
| 3-mode CPU replay stdout (= `results/summary.json`) | `ec6e01e38f854769360545bd5e28a5adbdc9499e9dc8a5e69c54b8d5ab289b8d` |
| Package size | 4,301,999 bytes (4.10 MiB), 53 files covered + manifest |

## Auditor note

The package's own experimental verdict is 0/3 preregistered hypotheses passed (all three
experiments FAIL their decision gates). This audit verifies the integrity, determinism,
numerical consistency, telemetry honesty, and documentation quality of that negative
result package; it does not re-adjudicate the scientific hypotheses, which are peeled
separately in `SOP27_WHY_PEEL_GPU_STRIKE11.md`.
