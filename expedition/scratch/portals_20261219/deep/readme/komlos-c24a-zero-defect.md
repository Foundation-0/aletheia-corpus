# Zero-Defect All-Dimension Weighted Cosine-Gaussian Dominance for the Komlos Discrepancy Constant (C_24 <= 6.83832322)

Standalone paper and zero-float integer-interval certification bundle for Paper 104:

- **Sharp certified upper bound:** `C_24 <= 341916161/50000000 = 6.83832322` (unconditional for all dimensions `d >= 1` and all `n >= 1`).
- **Clean 6-decimal certificate:** `C_24 <= 1709581/250000 = 6.838324`.
- **Fiber weight parameter:** `a = 1231/40000 = 0.030775` on `(-3, 3)`.
- **Improvement over prior live best (`6.83885*`, Eriksson 2026):** `-52678/100000000 = -0.00052678`, matching the exact `d -> infinity` truncated-Gaussian variational limit `C_Gauss* = 6.83832321064...` within `+9.36e-9`.

## Contents

- `main.tex` -- LaTeX source of the manuscript.
- `main.pdf` -- Compiled PDF of the manuscript.
- `anc/certify_paper104.py` -- Standalone pure-Python 3 stdlib zero-float integer-interval verifier (`scale S = 10^45`, zero external data files, 0 AST float violations, 2/2 historical calibrations, 6/6 planted-error negative controls).
- `anc/README.txt` -- Ancillary verification notes.

## Verification

```bash
python3 -W error anc/certify_paper104.py
shasum -a 256 anc/certify_paper104.py
```

Expected SHA-256 of `anc/certify_paper104.py`:
`75dacc950181ae9f4eceb1ce75bb7020561240ae1b104d6f29c3da1637355808`

Observed runtime on Apple Silicon: ~7.4 s wall time, ~18.2 MB peak RSS.
