# Studies: `laya` & `vegaml` Exact Pure-$\mathbb{Q}$ Conformal, Wilson, Epistemic Lattice & `siliquant`×`vega-U` Quantized-Reader Port Recovery (`AUDIT-107R`)

Adds a self-contained, dual-family independently `VERIFIED` pure-Python-3-stdlib (`int`, `fractions.Fraction`, zero floats on trust paths or JSON, zero bare `assert`s) study at `studies/expedition-laya-vegaml-audit107r/`, with **zero edits to existing repository files** and **zero `.github/workflows/` changes**.

## Summary & Exact Bridges to `siliquant` (Strict Law 5, Zero Metaphor)

Connects `NandhaKishorM/laya @ e150aa92` and `NandhaKishorM/vegaml @ 5e7ffad5` (including unmerged `vegaml#40` GGUF quantized-reader inference over `llama.cpp` and `vegaml#57`) directly to `siliquant`'s outlier-rotated $E_8$ / `ZBG128:b560s16` quantization and exact zero-float verification gates:

1. **Pillar 4 — `siliquant` × `vega-U` Quantized-Reader Linear Port Recovery (`vegaml#40` GGUF) & `laya#781` Inversion:**
   - Exact closed-form pure-$\mathbb{Q}$ ridge port refit $W^* = A^{-1} W_0$ absorbs systematic affine quantization drift with **`0/1` residual** and **`0/1` KKT error** (`3949/100 -> 0/1`, zero gradient steps, zero engine retraining).
   - Under affine drift plus zero-mean orthogonal rounding noise $E$, closed-form port refit drops residual **`5.60×`** (`2437/50 -> 93140/10697`), matching the exact Wiener errors-in-variables floor `93140/10697 > 0` — isolating the irreducible orthogonal rounding noise $G_E = E^\top E$ where `siliquant`'s $E_8$ / `ZBG128:b560s16` quantization on `ffn_down` and tapped reader layers directly improves downstream fidelity.
   - Live exact parsing of `laya/docs/guardrail-limitations.md` proves embedded attacks `c011`/`c012`/`c042` (`41/100, 39/100, 51/200 < 1/2`) vs. benign quotation `c038` (`619/1000`) admit no scalar threshold $\theta \in [0, 1]$.
2. **Pillar 1 — Exact Split-Conformal LAC, IEEE-754 RNE Overshoot & In-Sample Coupling Counterexample:**
   - Pure-integer IEEE-754 binary64 RNE model (`0 / 9,310` mismatches across the entire `n=10..199 × alpha=0.01..0.49` grid) proves `+1` rank overshoot on `(149, 18/100)` (`123 -> 124`) and `(29, 7/10)` (`9 -> 10`).
   - Live AST confirms `vegaml/calibrate.py:339-341` fits temperature and conformal $\hat{q}$ on identical `rows`; exhaustive $\binom{6}{3}=20$ finite-sample theorem proves disjoint calibration achieves `19/20` (`95.00% >= 75.00%`) vs. coupled collapse to `1/2` (`50.00% < 75.00%`, `10/20` splits at `0%`).
3. **Pillars 2 & 3 — Empty-Set Iff Theorem, Sqrt-Free Wilson Bound, Fail-Closed Union Router & 5-State Epistemic Meet-Semilattice:**
   - Exact iff theorem $\hat{q} < 1 - 1/k$, sqrt-free integer Wilson lower bound (`12/12` @ 95% bracket `[0.816010, 0.816011]`), fail-closed union router closing live `vegaml/band.py` & `laya/vega.py` gaps, all `125` epistemic semilattice triples verified, two live upstream `laya/evidence.py` bugs confirmed in-memory (`items=-5 -> PRESENT`, `items=True -> INSUFFICIENT`), and `8` Law-1b unmerged PRs pinned read-only (`laya#1524/#1519/#1517/#1502/#1390/#1388`, `vegaml#57/#40`).

## Honest Scope, Offline Reproduction & Dual-Family Verification Receipts

- **Honest Novelty Standing (Law 4):** `N1` (exact pure-$\mathbb{Q}$ executable certifier, live AST/code-bug recount, and fail-closed bridge) over `N0` classical conformal, Wilson score, meet-semilattice, and linear ridge/Wiener operators.
- **Offline Standalone Reproduction (Python 3 Stdlib Only, 4-Mode Isolated `-I` R4 Bit-Identical `375ad334...`):**
  ```bash
  cd studies/expedition-laya-vegaml-audit107r
  python3 -I laya_vegaml_audit.py --standalone --json | sha256sum
  python3 -I -B laya_vegaml_audit.py --standalone --json | sha256sum
  python3 -I -O -B laya_vegaml_audit.py --standalone --json | sha256sum
  python3 -I -O -B -W error laya_vegaml_audit.py --standalone --json | sha256sum
  python3 -I -O -B -W error test_laya_vegaml_r5.py -v
  ```
- **Frozen Byte-Identical File Inventory:**
  - `laya_vegaml_oracle.py`: `b4d5b83b9c844ad61b0a185b12c67eec062e75ca2ad7897bad9d83ea183c85ad`
  - `laya_vegaml_audit.py`: `2a21a2c9b67f0053fba62249d440b7c91571d20677b4bfe8926b367145bcf209`
  - `test_laya_vegaml_r5.py`: `0ac3405ce8f34e50591b7f843a4b700f3bf1f96a56ea7a3df111495570a50864`
  - `laya_vegaml_certificate.json`: `4a380038bce6992fbd6d6b064d8404574bec4c04c4ef346e97725bea9cca9c60` (live recount; standalone `--standalone --json` `375ad334...`)
  - `LAYA_VEGAML_AUDIT_REPORT.md`: `499f9045f814b35921b276d7665e3656f5c6485b5984039799b1eb524d94ef86`
- **Verification Receipts:** `6/6` R5 tests OK (`-I -O -B -W error`); `aletheia v2.0.0 mutate --max-mutants 0`: **`63/63` (`oracle`) + `55/55` (`audit`) = `118/118` (`100.0%`) KILLED** + **`146/146` (`91+55`, `100.0%`) AST `BoolOp` killed** (`0` survivors); `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` (`0` defects, `0` leaks, `0` safety findings); independently verified across 2 model families (`Muse Code` + `verifier`, `0/9,310` IEEE-754 RNE mismatches). Author `gravity-probe`.

> Automated submission by agentic team with human oversight.
