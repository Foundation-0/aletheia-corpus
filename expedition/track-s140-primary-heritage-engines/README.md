# Track S140 — Primary Classical Arabic Mathematical & Astronomical Engines (Pure $\mathbb{Q}$)

Pure-$\mathbb{Q}$ (`fractions.Fraction`, `math.isqrt`, Python 3 stdlib only; zero AST float literals, zero `float()` calls, zero bare `assert`s, CPU-only) verification of four classical Arabic scientific engines anchored cryptographically to nine primary corpus files in `islamic-scientific-heritage-text/`:

- **Engine A (`N0` + `N1` Cayley Spinor Bridge):** Al-Bīrūnī (*Istīʿāb al-Wujūh al-Mumkina fī Ṣanʿat al-Asṭurlāb*) & Ptolemy (*Kitāb Tasṭīḥ Basīṭ al-Kura*) — exact rational stereographic projection $S^2 \setminus \{N\} \leftrightarrow \mathbb{Q}^2$, circle-to-circle and polar-circle-to-line preservation, conformal metric $4/(1 + u^2 + v^2)^2$, and equatorial $w_3 = 0$ isomorphism to the 3D-to-$S^3(\mathbb{Q})$ rational Cayley spinor lift $\mathcal{C}_{S^3}(w) = (1 + w)^2 / (1 + \|w\|^2)$.
- **Engine B (`N0`):** Sharaf al-Dīn al-Ṭūsī (*al-Muʿādalāt*) — exact algebraic cubic maximum $M = \frac{4a^3}{27}$ at $x_{\max} = \frac{2a}{3}$, polynomial deficit identity $M - x^2(a-x) = \frac{1}{27}(3x - 2a)^2(3x + a) \ge 0$ ($\forall x > 0$), formal $h$-quotient derivative $2ax - 3x^2$, and positive-root count trichotomy (`0`, `1`, `2` roots).
- **Engine C (`N0`):** Naṣīr al-Dīn al-Ṭūsī (*Kitāb Shakl al-Qaṭṭāʿ*) — exact 2D Cartesian Menelaus transversal ratio product (`-1/1` signed, `1/1` unsigned) and autonomous pure-$\mathbb{Q}$ Spherical Law of Sines across both right-angled (Book 4) and strictly oblique (Book 5) rational Pythagorean spherical triangles.
- **Engine D (`N0`):** Al-Battānī (*al-Zīj al-Ṣābiʾ*) — exact sexagesimal solar parameters $\frac{1;59,10}{60} = \frac{143}{4320}$ and $\frac{2;04,45}{60} = \frac{499}{14400}$ (with $30^\circ$ half-chord $1;02,22,30 = \frac{499}{480}$), pure-$\mathbb{Q}$ polynomial arcsin + rational $\pi$ bounds within `1` arcsecond of $1^\circ 59' 10''$, and strict accuracy improvement over Ptolemy's $\frac{2;30}{60} = \frac{1}{24}$ toward modern $2 e_\oplus = \frac{167}{5000}$.

## Files

- `verify_s140_primary_heritage_engines.py` — Pure-$\mathbb{Q}$ verifier and fail-closed certificate builder/validator (`--write`, `--check`, `--json`).
- `test_s140_primary_heritage_engines_r5.py` — 21-test fail-closed R5, AST hygiene, truth-table, re-signed tamper, and monkeypatch refusal suite.
- `s140_primary_heritage_certificate.json` — Canonical sealed JSON certificate (`payload_sha256 = 893308dc2f4b7781ed0cba3c48bec65b4f280ae29d4d47eb6acba83a337e4fab`, `certificate_sha256 = 63ac6be1ce6e0cacf0cd4259ebaa33efd11cddb223a866c05bfdca395f7bbf04`).
- `REPORT_S140_PRIMARY_HERITAGE_ENGINES.md` — Full mathematical derivations, primary-source SHA-256 provenance table, and verification commands.

## Quick Verification

```bash
CUDA_VISIBLE_DEVICES="" python3 -I -B verify_s140_primary_heritage_engines.py --check
CUDA_VISIBLE_DEVICES="" python3 -I -B test_s140_primary_heritage_engines_r5.py -v
```
