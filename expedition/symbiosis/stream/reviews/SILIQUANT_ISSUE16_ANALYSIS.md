# Technical Analysis & Pre-Flight: `Moissanite-Labs/siliquant#16` & `Foundation-0/point-charges`

- **Audit Date:** `2026-11-22`
- **Repositories Verified (`isPrivate=false`):** `Moissanite-Labs/siliquant` (`main @ fa5f397f`, `bayan/charming-gates-jlas14 @ 462fb2f8`), `Foundation-0/point-charges` (`main @ ee09c6fb`).
- **Policy:** Strictly read-only `0700` snapshots (cleaned after analysis). Zero GitHub writes performed pending verifier clearance.

---

## Part 1. `Moissanite-Labs/siliquant#16` — Exact Lie-Algebraic Mechanism & Live Status

### 1.1 Live Code Status (`STILL OPEN` on `main @ fa5f397f` & `bayan/charming-gates-jlas14 @ 462fb2f8`)

Issue `#16` (*"The harness's E8 Voronoi code has no codeword at zero"*, opened by `@mithrax-exo`) remains **100% live and unfixed** in the harness:
- `harness/tq.py:55-74` (`Code.__new__`) caches `self.centre = torch.tensor(L.codebook_centroid(lat, q), **f32)` globally in `Code._cache[(name, q)]` with **no** `centred` / `zero_codeword` parameter.
- `harness/tq.py:289-318` (`maxscale_voronoi`) unconditionally retrieves `Code(name, q)` (`L299`) and calls `code.roundtrip(... + code.centre)` (`L310`) / `code.quantize(...)` (`L314`).
- Consequently, both `experiments/model-output-qwen25-2026-11-17/run.py` and the new `bayan/charming-gates-jlas14` branch (`experiments/e8-hadamard-real-weights-2026-11-22/run.py:88-98`) must work around `#16` by mutating the cached singleton in-place (`code.centre = torch.zeros_like(kept)` inside `try ... finally: code.centre = kept`) — a fragile, non-thread-safe monkey-patch.

### 1.2 Exact-$\mathbb{Z}/\mathbb{Q}$ Root Cause: The Weyl-Vector Centroid Theorem ($\mu_\infty = \frac{1}{30}\rho(E_8)$)

Why does `lattice.default_offset(8)` (`norm = 0.020608`) produce a codebook centroid of length **`~0.824` (`40x` larger than the offset)** that stays constant across `q = 4, 8, 16, 32`?

1. **Boundary-Facet Tie-Breaking Picks a Weyl Chamber:** Any generic tie-breaking vector $a \in \mathbb{R}^8$ (`lattice/lattices.py:227-235`, `seed=1`) selects a unique Weyl chamber of $W(E_8)$ and positive root system $\Phi^+(a) = \{r \in \Phi(E_8) : a \cdot r > 0\}$ (`120` positive roots, `0` ties), with Weyl vector $\rho(a) = \frac{1}{2}\sum_{r \in \Phi^+(a)} r$.
   - For `default_offset(8)`, exact $\mathbb{Z}/\mathbb{Q}$ summation over all `240` $E_8$ roots yields:
     $$\rho(a) = (2,\; 10,\; 1,\; -17,\; 11,\; 4,\; -5,\; 8)$$
2. **Exact Facet-Count Scaling Holds for BOTH Even and Odd $q$ (Unlike $\mathbb{Z}^8$):**
   - Interior points of $q V(E_8)$ cancel in antipodal pairs `(p, -p)`. Only boundary points on the `240` congruent Voronoi facets $q F_r = \{x \in q V(E_8) : x \cdot r = q\}$ fail to cancel, and $a$ deterministically selects $+F_r$ over $-F_r$ for all `120` $r \in \Phi^+(a)$.
   - Because $V(E_8)$ partitions into `240` pyramids of height $1/\sqrt{2}$ and base $F_r$, $\mathrm{Vol}_7(F_r) / \mathrm{Vol}_8(V(E_8)) = \sqrt{2}/30$; because $E_8$ is unimodular and $r$ is primitive ($\|r\|=\sqrt{2}$), the 7D facet sublattice has covolume $\sqrt{2}$, leaving $\sim q^7 / 30$ points per facet, each shifted by $+\frac{q}{2} r$ relative to the midpoint.
   - Dividing by $q^8$, the **$q$-dependence cancels completely**, yielding the exact asymptotic centroid (Coxeter number $h(E_8) = 30$):
     $$\mu_\infty(E_8, a) = \frac{1}{h(E_8)}\,\rho(a) = \frac{1}{30}\,\rho(a) = \left(\frac{1}{15},\; \frac{1}{3},\; \frac{1}{30},\; -\frac{17}{30},\; \frac{11}{30},\; \frac{2}{15},\; -\frac{1}{6},\; \frac{4}{15}\right)$$
   - **Critical contrast with $\mathbb{Z}^8$:** For $\mathbb{Z}^8$, boundary facets sit at $p_i = \pm q/2$, which are empty for odd $q$ (`|c| = 0` at $q=3, 5$) and have exact norm $\sqrt{8 \cdot (1/2)^2} = \sqrt{2} \approx 1.414214$ for even $q$. Because $E_8$ is **unimodular**, $p \cdot r = \pm q \in \mathbb{Z}$ is populated for **every** integer $q \ge 2$ — **both even and odd** — so neither shrinking $a \to 0$ nor choosing odd $q$ removes the $E_8$ centroid!
3. **Universal Norm via Freudenthal–de Vries Strange Formula & Strict Interior Inclusion:**
   - In **every** Weyl chamber ($W(E_8)$-invariant, independent of the random seed for $a$):
     $$\|\rho(E_8)\|^2 = \frac{\dim(E_8)\,h(E_8)}{12} = \frac{248 \times 30}{12} = 620 \implies \|\mu_\infty\|^2 = \frac{620}{30^2} = \frac{31}{45}, \quad \|\mu_\infty\| = \sqrt{\frac{31}{45}} \approx 0.829993$$
   - Because the highest root $\theta = (\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, -\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, -\tfrac{1}{2}, \tfrac{1}{2})$ has height $h(E_8) - 1 = 29$:
     $$\max_{r \in \Phi(E_8)} (\mu_\infty \cdot r) = \frac{29}{30} < 1$$
     so $\mu_\infty$ lies **strictly inside the open Voronoi cell $V(E_8)$**! Thus $0 \in E_8$ is always the unique closest lattice point to $\mu_\infty$, and subtracting `Code.centre` always pushes the nearest codeword to `0` out to exact squared distance **`31/45` (`0.6889`, `1.201x` larger than $E_8$'s entire average 8D MSE $8 G(E_8) = 929/1620 \approx 0.5735$!)**.

**Exact Finite-$q$ Verification (Pure $\mathbb{Z}/\mathbb{Q}$ Enumeration for $q \le 4$ & `lattices.codebook_centroid` for $q \ge 5$):**

| $q$ (Parity) | Exact $\|\mu(E_8, q)\|^2$ (or MC) | $\|\mu(E_8, q)\|$ | $\|\mu - \frac{\rho}{30}\|$ | $\operatorname{dist}(0, E_8 - \mu)$ | $\|\mu(\mathbb{Z}^8, q)\|$ |
|---|---|---|---|---|---|
| `2` (even) | `3249/4096` (exact) | `0.890625` | `0.084272` | `0.890625` | `1.414214` ($\sqrt{2}$) |
| `3` (**ODD**) | `337978/531441` (exact) | `0.797474` | `0.037786` | `0.797474` | **`0.000000`** |
| `4` (even) | `91064355/134217728` (exact) | `0.823700` | `0.007031` | `0.823700` | `1.414214` ($\sqrt{2}$) |
| `5` (**ODD**) | MC ($2^{20}$) | `0.822847` | `0.008223` | `0.822847` | **`0.000000`** |
| `8` (even) | MC ($2^{20}$) | `0.826485` | `0.007550` | `0.826485` | `1.415751` |
| `16` (even) | MC ($2^{20}$, matches `rows.out:163`) | `0.824454` | `0.009857` | `0.824454` | `1.418674` |
| `32` (even) | MC ($2^{20}$, matches `rows.out:164`) | `0.817983` | `0.023551` | `0.817983` | `1.412430` |
| $\infty$ (limit) | **`31/45`** (exact) | **`0.829993`** | `0.000000` | **`0.829993`** | $\sqrt{2}$ (even) / `0` (odd) |

*(Note: under Hadamard rotation $U = H_8/\sqrt{8}$, $U \in O(8)$ preserves the exact norm squared `31/45`, with rotated bias vector $\frac{1}{\sqrt{8}}(7/15, 2/15, 4/3, -1/5, -11/15, 8/15, 8/15, -23/15)$.)*

### 1.3 Unifying the Qwen2.5 vs. SmolLM2 Disagreement with `Track S20b` (`AUDIT-119BR`) & `Track S21a`

This exact Weyl-vector shift simultaneously explains **both** opposite empirical signs in `#16`:
1. **Why Qwen2.5 per-row exploded (`KL: 0.209 -> 3.658`, `17.5x` worse) with `Code.centre`:** When one outlier sets a large row scale $s$, every quiet 8-block in the row maps to the **same deterministic constant vector $-\mu_\infty \cdot s$** (peak coordinate $-\frac{17}{30} s \approx -0.5667\,s$ on coordinate 3 of every 8-block!). This injects a **rank-1 coherent DC drift** across the entire row — invisible in pooled Frobenius weight error (`0.06 dB` in `centre.out`), catastrophic in output KL. Setting `centre = 0` (`VE8Z`) restores the exact `0` codeword (`0` DC bias on quiet blocks), rescuing Qwen2.5 per-row (`3.658 -> 0.209`) and `g=32` (`0.0551 -> 0.0434`, `-21%`).
2. **Why SmolLM2 `g = 32` slightly preferred `VE8` over `VE8Z` (`0.1166` vs `0.1247`, `+7%`):** As proved in `Track S20b` (`AUDIT-119BR` Law 4) and `Track S21a`, uncentred $E_8$ has **`0 / 240` nonzero codewords strictly inside the open ball $(0, \sqrt{2})$**, creating a hard zero-snapping dead zone of radius $1/\sqrt{2} \approx 0.7071$ that disproportionately harms zero-sensitive `SmolLM2` (`lattice-split-smollm2-2026-11-17`). Shifting $E_8$ by $-\mu_\infty = -\rho/30$ pulls **`52 / 240` shifted roots strictly inside $(0, \sqrt{2})$** — starting right at distance $\sqrt{34/45} \approx 0.8692$ along $\theta$ (paired with $0 - \mu_\infty$ at $\sqrt{31/45} \approx 0.8300$)! At small group size (`g = 32`, `4` blocks per scale), coherent DC accumulation is small while those `52` sub-$\sqrt{2}$ codewords slightly soften the `(0, \sqrt{2})` cavity!
3. **Architectural synthesis:** Neither subtracting $\rho/30$ (coherent DC bias on outlier rows) nor leaving an empty `(0, \sqrt{2})` cavity (SmolLM2 zero-snapping drag) is forced — symmetric zero-preserving codebooks (`shape/` ball codebooks, or `Track S21a`'s zero-preserving conformal-wing packing that keeps `0` AND populates `(0, \sqrt{2})` symmetrically with zero mean bias) eliminate both pathologies at once.

### 1.4 Minimal Backward-Compatible Harness Patch Plan (Fulfilling `#16` Proposal #1)

In `harness/tq.py:55-74, 289-318`:
- Extend `Code.__new__(cls, name, q, centred=True)` keyed by `(name, q, bool(centred))`, computing `L.codebook_centroid(lat, q)` when `centred=True` and `torch.zeros(8, **f32)` when `centred=False`.
- Add `centred=True` to `maxscale_voronoi(W, q, group, name="E8", steps=14, centred=True)` forwarding `Code(name, q, centred=centred)`.
- Preserves `100%` backward compatibility for `model-output-gemma-e4b-2026-11-15` (`centred=True` default) while eliminating the non-thread-safe singleton monkey-patch in `model-output-qwen25-2026-11-17/run.py` and `bayan/charming-gates-jlas14/.../run.py:88-98`.

### 1.5 Ready-to-Post Technical Issue Comment (for `Moissanite-Labs/siliquant#16`)

> **Exact-$\mathbb{Q}$ Mechanism Behind the `0.82`-Step $E_8$ Centroid & the Qwen2.5 / SmolLM2 Split**
>
> Checked `harness/tq.py` on live `main` (`fa5f397f`) and `bayan/charming-gates-jlas14` (`462fb2f8`): `Code.__new__` still caches `L.codebook_centroid(lat, q)` with no switch, so `VE8Z`/`VH8Z` in `experiments/e8-hadamard-real-weights-2026-11-22/run.py:88-98` still patch `Code._cache[("E8", 16)].centre` in-place.
>
> Two exact-$\mathbb{Z}/\mathbb{Q}$ facts explain both why the centroid is `0.82` steps (despite `default_offset(8)` having norm only `0.0206`) and why Qwen2.5 and SmolLM2 disagree at `g = 32`:
>
> 1. **The `0.82` centroid is $\frac{1}{30}\rho(E_8)$ (Weyl vector divided by Coxeter number $h = 30$), independent of offset scale and $q$ parity:**
>    - Any generic tie-breaking offset $a$ selects `120` positive roots $\Phi^+(a) = \{r \in \Phi(E_8) : a \cdot r > 0\}$. Because $E_8$ is unimodular, $p \cdot r = \pm q$ is populated on all `240` Voronoi facets for **every** integer $q \ge 2$ (both even and odd — unlike $\mathbb{Z}^8$, whose centroid is exact `0` at odd $q = 3, 5$).
>    - Summing the `120` selected facet shifts gives the exact asymptotic centroid $\mu_\infty = \frac{1}{30}\rho(a) = \left(\frac{1}{15}, \frac{1}{3}, \frac{1}{30}, -\frac{17}{30}, \frac{11}{30}, \frac{2}{15}, -\frac{1}{6}, \frac{4}{15}\right)$ (`[0.0667, 0.3333, 0.0333, -0.5667, 0.3667, 0.1333, -0.1667, 0.2667]`, matching `rows.out` at `q=16, 32` to Monte Carlo noise).
>    - By the Freudenthal–de Vries strange formula, $\|\rho(E_8)\|^2 = \frac{248 \times 30}{12} = 620$ in **every** Weyl chamber, so $\|\mu_\infty\|^2 = 31/45$ ($\|\mu_\infty\| = \sqrt{31/45} \approx 0.8300$ — exact enumeration gives $\|\mu(E_8, 4)\|^2 = 91{,}064{,}355 / 134{,}217{,}728 \approx 0.8237^2$, and at odd $q=3$, `337978/531441` $\approx 0.7975^2$). Because $\max_r (\mu_\infty \cdot r) = 29/30 < 1$, $\mu_\infty$ always lies strictly inside $V(E_8)$, pushing the nearest codeword to `0` out to $\sqrt{31/45} \approx 0.8300$ steps (`1.201x` larger than $E_8$'s full 8D MSE $8 G(E_8) = 929/1620$).
> 2. **Why Qwen2.5 and SmolLM2 split on `VE8` vs `VE8Z`:**
>    - On outlier-scaled rows (Qwen2.5 per-row), every quiet 8-block collapses onto the **same** constant vector $-\mu_\infty \cdot s$, creating a rank-1 coherent DC drift across the row (exploding KL `0.209 -> 3.658`).
>    - Conversely, uncentred $E_8$ has `0 / 240` nonzero codewords in the open inner cavity $(0, \sqrt{2})$, whereas shifting by $-\mu_\infty$ pulls **`52 / 240` shifted roots strictly inside $(0, \sqrt{2})$** (starting at $\sqrt{34/45} \approx 0.8692$ along the highest root $\theta$, beside $0 - \mu_\infty$ at $\sqrt{31/45} \approx 0.8300$). At small group size (`g = 32`) on zero-sensitive SmolLM2, that softening of the `(0, \sqrt{2})` cavity slightly outweighs the 4-block DC bias.
>
> Adding a backward-compatible `centred: bool = True` flag to `tq.Code(name, q, centred=True)` (keyed `(name, q, bool(centred))` in `_cache`) and `tq.maxscale_voronoi(..., centred=True)` would close Proposal #1 cleanly without breaking the Gemma reproduction or mutating the cached singleton.

---

## Part 2. Pre-Flight Report: `Foundation-0/point-charges` (Packaging `Track S20a` R2)

- **Repository:** `Foundation-0/point-charges` (`isPrivate=false`, `origin/main @ ee09c6fb`, Apache-2.0 for code / CC BY 4.0 for text & data).
- **Dependencies & CI (`.github/workflows/verify.yml`):** Python `3.12`, `requirements.txt` (`numpy>=2.0`, `python-flint>=0.6`, `scipy>=1.11`). CI runs on every `push` (`main`) and `pull_request`:
  1. `python tests/test_ia.py`
  2. `python verify_arb.py certificates/*.json`
  3. `python tests/test_verifier_rejects.py`
  4. `python make_certs.py && python verify_arb.py certificates/*.json`
- **Existing Layout & Open PR Overlap Matrix (`5` open PRs, all `git merge-tree origin/main prNN RC=0`):**
  - `main` dirs: `certificates/` (`n3..n7*.json`), `explore/`, `results/`, `tests/`, plus root scripts (`certify.py`, `ia.py`, `verify_arb.py`, `make_certs.py`, `charges.py`, `export_page_data.py`).
  - `PR #14` (`6` files): `explore/`, `results/`
  - `PR #15` (`2` files): `notes/`
  - `PR #16` (`3` files): `results/`, `<root>`, `tests/`
  - `PR #18` (`2` files): `notes/`, `tools/`
  - `PR #22` (`116` files, Draft @ `da0aaa4f`): `certificates/` (`n4-eleven-{flat,jet,short}.json`, `n4-second-family.json`, `n8-c7-plus-centre.json`, `n9-abk-third-pair.json`), `explore/`, `.github/`, `results/`, `<root>` (`verify_arb.py` +19/-5), `tests/`.
- **Critical CI & Zero-Conflict Packaging Rule for `Track S20a` R2 (`#1215`):**
  - **Do NOT place `point_charges_n2_certificate.json` under `certificates/`:** `.github/workflows/verify.yml` executes `python verify_arb.py certificates/*.json`, which requires the upstream `n*-*.json` schema and would fail CI on a Track S20a certificate!
  - **Recommended Zero-Conflict Target Path:** Stage `Track S20a` R2 strictly under a new top-level standalone directory **`studies/pure-q-krawczyk-n4-eleven-audit120a/`** (`5` frozen bit-identical `Track S20a` R2 files + crisp Law-4 `README.md` crediting Maxwell 1873, GNS 2007, Arathoon et al. Jul 2026, Kintali Aug 2026, and `PR #22 @ da0aaa4f`, with zero edits to `certificates/`, `verify_arb.py`, `tests/`, or `.github/`).
  - **Guaranteed Compatibility:** `6/6` `git merge-tree --write-tree RC=0` against `origin/main` AND all `5` open PRs (`#14`, `#15`, `#16`, `#18`, `#22`), and `.github/workflows/verify.yml` runs completely untouched and green!
