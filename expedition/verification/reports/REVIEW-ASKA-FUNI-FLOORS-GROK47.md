# REVIEW-ASKA-FUNI-FLOORS-GROK47 — Independent Cross-Family Structural/ACI Engineering PR Review of `aska-physical/funi-floors` (`grok-4.7`)

- **Date:** 2026-11-25T09:16Z
- **Reviewer:** xAI **Grok 4.7** (`grok-4.7` via `grok 1.0.92`, `--reasoning-effort medium --no-subagents`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `git status` clean)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-funi-floors-physical-fix/` (`HEAD d01fcbc78dbc032e1d900a8afa49f6cda5c684cb`, `5 files, +324/-24`)
- **Verdict:** **`REQUEST_CHANGES`** — Live `23/23` tests OK + `verify.py` `13/13 controls PASS`; **CFRP shear fix (`verify.py:182-190`, `238.49 kN > 185.60 kN`) & interior punching algebra (`J_c`, `gamma_v`, `b_0`, `d`) ACCEPTED**, and the flush-collar failure under patterned load is real — **3 physical/code defects block approval:**
  1. **Half-bay kern PASS uses wrong section depth (`verify.py:166`, `README.md:18`, `test_physical_hardening.py:88-96`):** Uses `kern_cassette_mm = 380/6 = 63.33 mm` (column-corner sandwich depth) at $L/4$ instead of the actual rib/crown depth (`h_crown_rib_mm = 115 mm` $\implies k = 19.2$ mm; flat-soffit ~95 mm $\implies 15.8$ mm), where $e = 49.88$ mm is **OUTSIDE** the kern! Also mixes three-hinged $M = wL^2/64$ with prestressed $H = 1141.77$ kN.
  2. **ACI 318-19 unbalanced moment magnitude & citation (`verify.py:426-428`, `README.md:23`):** Cites non-existent ACI 318-19 `§8.10.7.2` (was 318-14 DDM) and uses $L^3$ (`612.36 kN·m`, `110.80%`) instead of **ACI 318-19 §8.4.2.3.2** using clear span $\ell_n = 8.5$ m ($M_{sc} = 0.07[(q_{Du}+0.5 q_{Lu})\ell_2 \ell_n^2 - q'_{Du}\ell'_2(\ell'_n)^2] = \mathbf{546.21\text{ kN·m}}$, $v_u \approx 2.648\text{ MPa}$, **107.5%** — flush collar still fails, but code formula & citations `§8.4.2.3.2` / `§8.4.4.2.3` must be exact!).
  3. **Symbolic theorem recording (`verify.py:69, :75-80`):** Certificate dict records only 5 keys (dropping the 45° projection check), and `:69` writes `sqrt(b1/b1)` so `b2` never enters the SymPy guard.

---

I'll review the five-file diff against `origin/main` read-only, then check the ACI formulas and run the tests without writing anything.

The diff changes shear, punching, and kern checks. Next I’ll read those formulas and the certificate numbers, then run the tests.

**REQUEST_CHANGES.** The ACI 440 shear fix and the interior-column punching algebra are sound, and the patterned-collar failure is real. The certified half-bay kern **PASS** uses the wrong section depth, and the certificate does not actually record six SymPy theorems.

Read-only checks: `unittest` on `tests/test_physical_hardening.py`, `tests/test_nan_and_zoneb_hardening.py`, and `tests/test_verify_O_safety.py` — 23 tests, OK. `python -B verify.py` printed `[PASS] … (13/13 controls)`. `git status --porcelain` was empty before and after. `verify.py` writes only with `--write`.

### CFRP shear — accept
`verify.py:182-190` and `verify.py:52-56`. Splitting the old untyped `65.0` into `b_rib_mm = 65` (concrete web width) and `Ad_diag_mm2 = 65` mm²/leg is dimensionally right. One X-panel, two legs:

\[
2 A_d f_{fe}\sin 45° = \sqrt{2}\, A_d f_{fe}
\]

Units: \(E_f\varepsilon\) in N/mm² × mm² × 10⁻³ = kN. ACI 440.2R-17 §11.4.1.2 cap `eps_fe_eff = min(0.004, eps_fe_cfrp)` is the right limit (old 0.0065 was the effective strain with no cap).

\[
\phi V_c = 22.50\ \text{kN},\quad \phi V_f = 215.99\ \text{kN},\quad \phi V_n = 238.49\ \text{kN} > 185.60\ \text{kN}
\]

That matches `README.md:15` and the certificate. `ψ_f` is not required for this internal truss free-body; the comment cites only the strain cap.

### Punching — algebra accepts; moment magnitude and citation do not
`verify.py:281-310`. For the square 500 mm column, \(d = 335\) mm:

| Quantity | Code | Check |
|---|---|---|
| \(b_1=b_2=c+d\) | 835 mm | ACI critical section at \(d/2\) |
| \(b_0=2(b_1+b_2)\) | 3340 mm | matches README |
| \(\gamma_v=1-1/(1+\tfrac{2}{3}\sqrt{b_1/b_2})\) | 0.40 | square identity \(\gamma_v=2/5\) |
| \(c_{AB}=b_1/2\) | 417.5 mm | interior centroid |
| \(J_c=db_1^3/6+b_1 d^3/6+db_2 b_1^2/2\) | \(1.352528651042\times 10^{11}\) mm⁴ | ACI R8.4.4.2.3 |
| \(v_u=V_u/(b_0 d)+\gamma_v\|M_u\|c/J_c\) | 1.9734 + 0.7561 = **2.7295 MPa** | kN·m × 10⁶ = N·mm |
| \(\phi v_n\) | 2.4635 MPa | 2208.02 / 2756.40 = 0.8011 when \(M_u=0\) |
| Utilization | **110.80%**, `active_collar_passes=False` | peak-face sign is the addition |

`J_c`, \(c\), \(b_0\), \(d\), \(\gamma_v\), and the published 2.7295 MPa are internally consistent.

The moment that produces 0.7561 MPa is not the ACI expression. `verify.py:426-428`, `tests/test_physical_hardening.py:109`, and `README.md:23` use

\[
M_u=0.07\,(0.5\cdot 1.6\cdot q_L)\,L^3=612.36\ \text{kN·m}
\]

and call it ACI 318-19 §8.10.7.2. In 318-19 that article does not exist (it is the 318-14 Direct Design Method section). The surviving provision is **§8.4.2.3.2**:

\[
M_{sc}=0.07\bigl[(q_{Du}+0.5 q_{Lu})\ell_2\ell_n^2-q'_{Du}\ell'_2(\ell'_n)^2\bigr]
\]

With a 500 mm column, \(\ell_n=8.5\) m and \(\ell_2=9\) m, patterned live gives **546.21 kN·m**, \(v_u\approx 2.648\) MPa, utilization **≈107.5%**. The flush collar still fails, so the negative finding stands, but **612.36 kN·m and 110.80% are not the code values**. The eccentricity equation itself belongs to **§8.4.4.2.3**, not §22.6.4 (critical section) or §22.6.5.2 (\(v_c\)).

`verify.py:69` proves \(\gamma_v(b_1=b_2)=2/5\) with `sqrt(b1/b1)`, so `b2` never enters the SymPy guard.

### Half-bay kern — reject the PASS
`verify.py:59-66` is a correct three-hinged identity. For live load on \([0,L/2]\): \(R_A=3wL/8\), \(M_{beam}(L/4)=wL^2/16\), \(H=wL^2/(16f)\), \(z(L/4)=3f/4\), so \(M(L/4)=wL^2/64\).

\[
M=15\cdot 3\cdot 9^2/64=56.953\ \text{kN·m}
\]

matches the certificate. \(e=M/H_{pattern}=49.88\) mm. The 55 mm shell kern \(t/6=9.17\) mm is outside that resultant, so the shell **FAIL** is fair.

The cassette **PASS** is not. `verify.py:166` sets `kern_cassette_mm = h_total_mm/6` = **63.33 mm** from the **380 mm** column-corner sandwich. The section actually used for crown stress is the rib, `h_crown_rib_mm=115` (`verify.py:141`, `verify.py:176-177`). A rectangular kern on that rib is \(115/6=19.2\) mm. Flat-soffit crown depth implied by a 285 mm rise inside a 380 mm depth is about **95 mm** (\(k\approx 15.8\) mm). At \(L/4\), where this moment is calculated, \(e=49.88\) mm is outside both. `README.md:18` and `tests/test_physical_hardening.py:88-96` lock in the 380/6 pass. That check needs the local rib (or \(I/(A\bar{y})\) of the real section), with \(M=M_{beam}-H_{compatible}z\) using the same \(H\) that produced \(e\). Prestress already moves \(H\) off the three-hinged value (`H_arch_halfbay_pattern_kN=1141.77`) while \(M\) stays at the three-hinged residual.

### Theorems, controls, README
Six `require`s run in `verify_symbolic_theorems`, including the 45° projection (`verify.py:52-56`). The certificate dict (`verify.py:75-80`) stores **five** keys and drops that projection.
