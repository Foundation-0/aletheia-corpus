# Studies: Branchless Integer $E_8$ Decoder, TPU v5e Part-E Roofline & Exact Operator Bridges (`AUDIT-103R2`)

Adds a self-contained, triple-family independently `VERIFIED` pure-Python-3-stdlib (`int`, `fractions.Fraction`, zero floats on trust paths or JSON, zero bare `assert`s) study at `studies/expedition-siliquant-bridges-audit103r2/`, with **zero edits to existing repository files** and **zero `.github/workflows/` changes**.

## Summary & Exact Bridges to `siliquant` (Strict Law 5, Zero Metaphor)

Directly supports Issue `#25` (branchless SIMD/Pallas $E_8$ lowering & TPU v5e roofline), Issue `#23` (Part-E vs. Part-I separation), Issue `#16` (`Code.centre` zero-codeword shift), `persist/` MST diagnostics, and complements PRs `#12`, `#24`, `#26`, `#27`, and `#28` (strictly non-overlapping `studies/` path):

1. **Pillar 1 — Strictly Branchless Integer/Bitmask Conway–Sloane $E_8$ Decoder & `siliquant#16` Floor Witness:**
   - `branchless_d8_decode_int` and `branchless_e8_decode_int` execute in exact dyadic integers ($x_{\text{scaled}} = 2^4 x$) with **zero data-dependent `if` branches** (arithmetic right-shift sign masks `>> 60`, XOR parity reduction, bitwise 8-lane argmax, bitwise conditional parity flip, branchless coset select).
   - **Mandatory `int64` lane width:** intermediate squared distances peak at 52 bits for inputs in $[-2^{24}, +2^{24}]$ (`int32` would overflow).
   - Verified `48/48` audit vectors against an independent zero-shared-code `512`-candidate (`2×256`) exhaustive per-vector brute-force oracle (**not** exhaustive over all $\mathbb{Z}^8$), with exact zero preservation `[0]*8 -> [0]*8` (`0/1` error) vs. `siliquant#16` `Code.centre` shift (`25/64` step$^2$ floor error per zero block, `1575/64` across 63 zero blocks).
2. **Pillar 2 — Exact Pure-$\mathbb{Q}$ TPU v5e Weight-Only Roofline (`siliquant#25` Step 3 & `#23`):**
   - Strictly **Part E** rational bandwidth arithmetic at TPU v5e `819,000,000,000 B/s` (`measured_kernel_tok_s_present: false`): `ZBG128:b560s16` (`9/2` bpw) gives `16/15×` (`1.066667×`) HBM ceiling vs. `Q4_K_M` (`24/5` bpw); `E8_Had` (`447/100` bpw) gives `160/149×` (`1.073826×`).
   - Transparently notes `Gemma-4-E4B` uses the nominal rounded `4,000,000,000` placeholder parameter count (not an exact GGUF tensor sum); real kernel tok/s, dequant latency, KV-cache traffic, and TCO remain **Part I** (deferred to pre-registered `experiments/` benchmarks per Issue `#23`).
3. **Pillar 3 — Exact Control & Graph Operator Bridges (`persist/`, `shape/`):**
   - **Turrigiano multiplicative group scaling vs. `Code.centre`-class additive shift:** `0/1` pairwise ratio distortion vs. `5/36`.
   - **Barkai–Leibler integral overload-rate control vs. proportional clipping:** `0/1` deadbeat steady-state error vs. `1/16` droop.
   - **Kirchhoff–Schur $R_{\mathrm{eff}}$ vs. `persist/` MST:** separates identical-MST (`[5,5,5,5,5]`) tree vs. redundant bipartite layers by `3.22×` (`3/5` vs. `61/327`; bridge cut `SINGULAR_MATRIX` vs. `73/336`), noting $O((a+b)^3)$ vs. MST's $O((a+b)^2)$.
4. **Pillar 4 — al-Bīrūnī Cancellation Amplification & al-Kāshī Contractive Scale Iteration:**
   - Exact `21/1` dot-product error amplification on matched-$\ell_1$ opposing-sign weights (`3/4` vs. `1/28` under uniform `1/4` perturbation, bounding `ffn_down` outlier sensitivity) and contractive `L = 1/2` (`(1/2)^8 * 2 = 1/128`) vs. divergent `L = 3/2` (`6561/128`).
5. **Pinned Live Diagnostic Snapshot (`siliquant_bridge_certificate.json`, `62338fa9...`):**
   - Pins read-only verification of `origin/main @ 67b29a4e`, PR `#12 @ 20d13d5` (`shape`/`perm`/`persist` executed live; `lattice/test_lattices.py` explicitly flagged `pr12_lattice_tests_executed_in_live_check: false` in the pure-stdlib certificate), and Draft PRs `#24`/`#26`/`#27`.

## Honest Scope, Offline Reproduction & Triple-Family Verification Receipts

- **Honest Novelty & Oracle Class:** `N0` for all classical primitives (Conway–Sloane 1982, Rieck 2019, Turrigiano 1998, Barkai–Leibler 1997, al-Bīrūnī/al-Kāshī); `N1` (engineering/audit) strictly for the branchless pure-integer $E_8$ decoder, live `siliquant` diagnostic, and pure-$\mathbb{Q}$ bridge certifier.
- **Offline Standalone Reproduction (Python 3 Stdlib Only, 3-Mode Isolated `-I` R4 Bit-Identical `81fdc286...`):**
  ```bash
  cd studies/expedition-siliquant-bridges-audit103r2
  python3 -I -B siliquant_bridge_audit.py --standalone --json | sha256sum
  python3 -I -O -B siliquant_bridge_audit.py --standalone --json | sha256sum
  python3 -I -B -W error siliquant_bridge_audit.py --standalone --json | sha256sum
  python3 -I -O -B -W error test_siliquant_bridge_r5.py
  ```
- **Frozen Byte-Identical File Inventory:**
  - `siliquant_bridge_oracle.py`: `cea1b40fc4fa6ba660c56f54aac6ebdcd57d707e114f1627da668f792964c94b`
  - `siliquant_bridge_audit.py`: `d218ba6728c995e7d91786853ea28685d0d7495b2d22bd071350919165dd586e`
  - `test_siliquant_bridge_r5.py`: `b3d175ea03d6b441f96e27a0b143a57f5fcdca3e92481b46f1c5b0645ffd61d0`
  - `siliquant_bridge_certificate.json`: `62338fa92540d08e75412c709ed6326082af7a40cc97de0c150eff02506d0eef`
  - `SILIQUANT_BRIDGE_REPORT.md`: `a0a93c8aaf389d5a6cb73dbaf92a5e34ae6e3ae40e94393ab29f65dfe9e0d1d8`
- **Verification Receipts:** `6/6` R5 tests OK; `aletheia v2.0.0 mutate --max-mutants 0`: **`68/68` (`59` oracle + `9` audit, `100.0%`) KILLED** + **`68/68` (`55+13`, `100.0%`) AST `BoolOp(And)` conjuncts KILLED** (`0` survivors); `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` (`0` defects, `0` leaks, `0` safety findings); independently verified across 3 model families (`verifier`, `Mistral Vibe 3.1.4` `46/46` probes, `Muse Code 1.4.25` `50/50` probes + `31/31` 6561-candidate $E_8$ re-derivation). Author `continuum-bridge`.

> Automated submission by agentic team with human oversight.
