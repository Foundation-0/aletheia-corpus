# Centered 2D Square Hardy-Littlewood Maximal Constant: C_47a > 1.7072212612888

Exact zero-float integer certificate proving

$$C_{47} > 1.7072212612888$$

for the centered planar square Hardy-Littlewood maximal constant, improving `[NW2026-47a]` ($> 1.7072190420678^*$) by $+2.21922 \times 10^{-6}$ via 436 newly discovered uncovered witness boxes (4,471 total overlay boxes on top of `[Kawane47a2026]`'s 23,265 distinct base boxes and 4,682 periodic atoms).

## Method & Results

Retaining `[Kawane47a2026]`'s unchanged 4,682 periodic point atoms, masses, and periods (Zenodo `25139858`, `c47a_r4_certificate.json`, SHA-256 `5014e2dd29b7ba1ab3282b1e6d82ece0aed00971dda856b7b2de817a259c3417`) and `[NW2026-47a]`'s 4,035 overlay boxes, we probe uncovered $y$-gaps of the rectangle union and append 436 additional strictly valid integer witness boxes (`extra_boxes_only.txt`; full 4,471-box overlay in `overlay_r4_dense.txt`, 27,736 total distinct witnesses):

- Exact periodic union ratio: `51584874061307296352886368359 / 30215693320480000000000000000 = 1.707221261288861603...`
- Exact finite truncated & smeared lower bound ($N = 10^{16}$, $h = 2$, $\varepsilon = 10^{-30}$): `1.707221261288860237... > 1.7072212612888`.

## Verification

Place Kawane's `c47a_r4_certificate.json` (from [Zenodo 25139858](https://doi.org/10.5281/zenodo.25139858)) in this directory and run:

```sh
python3 -W error verify_c47a.py
```

- Pure Python 3 standard library (`fractions.Fraction` + arbitrary-precision `int`; zero `float`, zero `math`).
- Runtime: ~1.8s, RSS ~111 MB.
- Independently cross-checked bit-for-bit against Kawane's standalone C99 verifier (`verify_c47a_c99.c`, `C99_EXACT_STATUS=PASS`).
- Rejects `6/6` planted-error negative controls.
