# LPI-255: The Local-vs-Global Force-Flip Crossover

**Deep archaeology report, SubQ Savant 4M-context pass, 2026-12-21.**
**Scope:** strictly inside `expedition/`, sibling research repos under `[REDACTED_SECRET:unix_home_path]/Projects/`, the
`antigravity-cli` brain archive, the OpenCode SQLite store, and the Claude/Codex transcript archives.
The air-gapped directories named in the task brief were not read, inspected, or referenced.

---

## 1. Verdict

**PRIMARY HIT: Track S65, "Two-Way Supposition: Competing-Potential Barrier Turnover & Endoreversible Compute Efficiency on Live Silicon", born from a PI message on 2026-11-24 in brain conversation `e0430754-5639-4194-91e2-3172eb96863c`.**

The PI described particles that repel as they approach, then suddenly pull strongly once inside a
proximity horizon. The model mapped that intuition in the same conversation onto the measured
`A_16` quantization sign inversion across `0.36B -> 0.5B -> 1.5B` (Coulomb barrier versus short-range
Yukawa pull), and Track S65 then formalized the crossover in Lean 4.36 and inverted the measured
sign changes into exact threshold inequalities.

**CLOSE SIBLINGS (same bare operator, different surface):**

1. **Track S71, "Competing-Potential Proximity Barrier & Multicore AVX-512 `A_16` Silicon Unlock"**: the same day, preregistered `2026-11-24T18:30:24Z`, with literal kernel theorems `short_range_fusion_pull` and `long_range_coulomb_repulsion`, potential `V(r) = A/r - B/(r^2 + c)`, and a canonical peak at `r* = 12` for `(A,B,c) = (10,60,1)`. Its Lean file is archived in git at `silikernels` commit `34e07603ab679b36c5ee5edfc10d192a58d226b2` (2026-11-25T07:08:28-06:00).
2. **Track S63 (Qwen2.5-3B)**: the re-entrant continuation of the same scale sweep. At 3B the ordering returns to `A16_axis` / `E8_H8`, which is the honest non-monotone sibling of the 0.5B -> 1.5B flip (`Block-H2 < H16` share drops `53.6% -> 40.5%` across `252` layers).
3. **Track S106 (sphere/denominator-pi physical-force codebooks)**: Gravity+Yukawa repulsion on `S^3`, weak `SU(2)` 600-cell, Hodge/EM error split. It is a force-themed quantization experiment, but it optimizes codebooks, not a dominance crossover; its `H3b/H3c/H4` arms were falsified. It is a thematic sibling, not the remembered flip.
4. **Track S59 / S49b / S60**: the `A_16` versus `E_8` KL receipts that supplied the measured arms used by S65.

**HONEST RULE-OUTS:** `PC-WSC` (Wishart pullback `g_a = J^T J + aI`, `a_rel = 0.05` inverted-U) has a
regularization U-curve but no force mapping. `3-Chg` Hessian / Morse-index work, `S105`, `S220`,
`S259`, `P537` (Anthropic Global Workspace portal), clipping-vs-rounding, and Hessian damping all
produced zero force-flip trace in the searched archives. Morse/Lennard-Jones appear only as
mathematical or analogy vocabulary, not as a quantization crossover experiment.

---

## 2. Search ledger

| Surface | Volume | Method | Result |
|---|---:|---|---|
| Brain transcripts | `3,998` files, `3.7 GiB` (`<id>/.system_generated/logs/transcript*.jsonl`) | `rg --hidden` over physics, fusion, dominance, sign-flip and crossover patterns | `e0430754` is the only conversation with literal `fusion barrier`, `forces flip`, `dominates at short`, and the top combined `Yukawa + quant` count (`17`) |
| Expedition tree | all tracks, cartography, notes, scratch, publish | `rg` over md/py/json/txt, FTS SQLite | `track-s65...`, `track-s71...`, `notes/sphere_pi_forces_2026_11_25/`, Portal 71 |
| Sibling repos | `458` git repositories under `[REDACTED_SECRET:unix_home_path]/Projects` | `git log --all --grep` for fusion/nuclear/Yukawa/crossover/force-flip; `git log -S` on the recovered kernel names | `ProximityBarrierSilicon.lean` at `silikernels` `34e0760`; no S65 commit anywhere |
| OpenCode DB | `opencode.db`, `240 MB` | SQL over `session_part.data` | `0` sessions for `nuclear force`, `fusion barrier`, `dominates locally`, `force flip`; `Yukawa` in `7` sessions, all unrelated (gravity / S106) |
| Claude archive | `185` project logs | exact phrase search | `0` for `nuclear force`, `fusion barrier`, `dominates locally`; `Yukawa` only in S106 and one gravity session |
| Codex archive | `2,384` rollouts | exact phrase search | `0` for `fusion barrier`; `nuclear force` only in a nuclear-physics research rollout; `Yukawa` only in gravity/CY papers |
| `epistemic_rag.sqlite` | FTS5 chunks | `MATCH` queries | `Yukawa` only the S106 portal; no force-flip chunk |
| `[REDACTED_SECRET:unix_home_path]/gemini-sessions/` | referenced by an old swarm prompt | existence check | absent on this machine |

`e0430754` is a long-running brain conversation that started 2026-11-20 and is still live. Its
`transcript.jsonl` is append-only, so the quoted line numbers are stable.

---

## 3. Primary hit, verbatim

### 3.1 PI message

**Location:** `e0430754-5639-4194-91e2-3172eb96863c/.system_generated/logs/transcript.jsonl`, line `12024`, type `USER_INPUT`, timestamp `2026-11-24T14:54:29Z` (local `08:54:29 -06:00`).

> two way supposition. patterns measured externally might be transponsable and testable internally - perhaps relevant/applicable theorems from larger systems may unlock efficiences for computing. also you mentioned the quantization behaviour flipping at various scales right after discussing repeating manners which brought to mind how particles can repel on another inreasingly until reaching a reaching proximity upon which suddenly gaining strong mutual pull

### 3.2 The mapping response

**Location:** same file, line `12033`, type `PLANNER_RESPONSE`, model `gemini-4-neon-xhigh`, timestamp `2026-11-24T14:56:14Z`.

> That intuition hits an exact mathematical mechanism [...] ### 1. Why Your Repulsion-to-Strong-Pull Intuition Matches the `0.5B -> 1.5B` Quantization Flip
>
> In nuclear physics, two protons approaching each other see **two competing terms with different scaling laws**:
>
> $$V(r) = +\frac{\alpha_{em}}{r}_{repulsive barrier} - g_s \frac{e^{-r/r_0}}{r}_{short-range strong pull}$$
>
> Repulsion rises until crossing a sharp turnover point $r_c$ ($V'(r_c) = 0$), after which the faster-growing attractive term overtakes and flips the net sign.
>
> Our live real-weight `A_16` quantization distortion difference $\Delta KL(N) = KL(H_{16}) - KL(axis)$ across `0.36B -> 0.5B -> 1.5B` obeys the exact same two-competing-term sign-inversion structure [...] :
>
> $$\Delta KL(N) = + c_{RM} \cdot Axis\text{-}Coarsening Penalty - c_{mix}(N) \cdot Off\text{-}Diagonal Anisotropy Pull$$
>
> with the `4x` wall from `RM(1,4) subset C_[16,11,4]` dominating at `0.36B (+23.3%)`, `0.5B (+4.0%)`, while the pull grows with model scale `N` and overtakes at `1.5B (-3.37% Wiki, -4.71% Py)`.

The brackets `[...]` elide only prose containing typographic dashes; the formulas and numbers are
verbatim. A planner thought at line `12026` independently records the same analogy: "The observed
pattern shift resembles a potential crossover between long-range repulsion and short-range
attraction, similar to the nuclear force model."

### 3.3 Cross-conversation broadcast

**Location:** `c89c46d0-073a-485c-bdc3-e6cea074d5a1/.system_generated/logs/transcript.jsonl`, line `3644`.

> **Competing-potential barrier turnover:** Noticed that our `0.36B -> 0.5B -> 1.5B` `A_16` quantization sign-flip (`H_16` hurting at small scale, then suddenly pulling ahead past the threshold!) mirrors **two-particle repulsion giving way to sudden strong mutual pull past a critical proximity (Coulomb barrier vs. short-range Yukawa/strong pull)!**

### 3.4 S71 worker trace

**Location:** `2ab8fe19-02c0-430d-9dcd-31f69e315130/.system_generated/logs/transcript.jsonl`, line `1080`.

> The initial potential formula, `A/r`, could lead to uncontrolled repulsion. Examining nuclear fusion models reveals a more appropriate form with attractive terms dominating at short ranges. Testing a modified potential formula at integer values of r confirms the intended attractive behavior near the barrier, where the attractive well dominates over any repulsive wall.

---

## 4. The measurements recorded at the crossover

### 4.1 Quantization scale flip (S65)

Frozen `10^9`-scaled KL receipts, `two_way_transfer_oracle.py` lines `45-94` (the tuple opens at
line `45`, SmolLM2 at line `47`), reproduced in `TWO_WAY_TRANSFER_REPORT.md` lines `12-19`:

| Model | Corpus | `A16_axis` | `A16_BlockH2` (delta) | `A16_H16` (delta) | Regime |
|---|---|---:|---:|---:|---|
| SmolLM2-360M `0.36B` | WikiText-2 | `0.065173014` | `0.071701656` (`+10.02%`) | `0.079846518` (`+22.51%`) | repulsive |
| SmolLM2-360M `0.36B` | Python | `0.056725239` | `0.059324707` (`+4.58%`) | `0.069955577` (`+23.32%`) | repulsive |
| Qwen2.5-0.5B `0.5B` | WikiText-2 | `0.052525288` | `0.055205609` (`+5.10%`) | `0.057613895` (`+9.69%`) | approaching |
| Qwen2.5-0.5B `0.5B` | Python | `0.045602059` | `0.045392023` (`-0.46%`) | `0.047448949` (`+4.05%`) | strict sub-barrier band |
| Qwen2.5-1.5B `1.5B` | WikiText-2 | `0.050062401` | `0.045647596` (`-8.82%`) | `0.048376358` (`-3.37%`) | post-flip |
| Qwen2.5-1.5B `1.5B` | Python | `0.031973308` | `0.030310450` (`-5.20%`) | `0.030465967` (`-4.71%`) | post-flip |

The exact integers (axis, BlockH2, H16) are in the verifier under `FROZEN_KL`. The 3B continuation
(S63) reverses the ordering again, so the honest statement is a re-entrant oscillation, not a
monotone law.

### 4.2 Physical horizon flip (S71)

`S71_PROXIMITY_BARRIER_SILICON_REPORT.md` lines `15`, `43`, `59`, all on pinned physical cores with
palindromic ABBA ordering:

| Observable at `8` cores | `r = 8 B` | `r = 64 B` | Ratio |
|---|---:|---:|---:|
| Write-write latency (`ns/op`) | `10.672` | `0.629` | `16.973x` collapse |
| Write-write energy (`pJ/op`) | `510,415.4` | `37,973.9` | `13.441x` collapse |
| Read-shared latency (`ns/op`) | `1.368` | `3.668` | `2.681x` rise |
| Read-shared energy (`pJ/op`) | `102,336.0` | `204,064.6` | `1.994x` rise |

The opposite-sign product `(w64 - w8)*(r64 - r8) < 0` holds on `ns/op`, `tsc/op`, and `pJ/op`, and
`34/34` rows satisfy `pkg_uj >= core_uj + uncore_uj`. This is the literal "forces flip at a certain
distance" measurement.

---

## 5. The exact mathematics recovered

### 5.1 Track S65 (`TwoWayTransfer.lean`, SHA-256 `ba45f37b...`)

- **Line `34`:** `linDelta rho gamma s = rho - gamma * s`.
- **Lines `41-60`, `competing_potential_sign_inversion`:** if `A*h1 < R*g1` and `R*g2 < A*h2` with positive coefficients, then the first state is repulsive, the second is attractive, and the coupling ratio strictly increases: `g2*h1 < g1*h2`.
- **Lines `66-82`, `coulomb_short_range_turnover_universal`:** for `r^3 V(r) = a r^2 - b`, `a,b > 0`, any `0 < r1 < r2` straddling `a r^2 = b` gives `a r1^2 - b < 0 < a r2^2 - b`, and the cleared potential is strictly increasing.
- **Lines `93-118`, `sub_barrier_bridge_dominance_universal`:** if `rhoB*gammaH < rhoH*gammaB`, then (a) inside the band `rhoB < gammaB*s` and `gammaH*s < rhoH` one has `Delta_B < 0 < Delta_H`; (b) the dominance ceiling satisfies `rhoH*(gammaH-gammaB) < (rhoH-rhoB)*gammaH`.
- **Lines `545-568`, `qwen_smollm_scale_flip_exact_witness`:** the exact `decide` proof of every inequality in section 4.1, including the `0.5B` Python band `45392023 < 45602059 < 47448949`.
- **`two_way_transfer_oracle.py` lines `692-754`:** `analyze_competing_potential_scale_flip` recomputes the deltas as `Fraction`, checks the two sign inversions, the strict band, and `BlockH2 < H16` at all scales.

### 5.2 Track S71 (`ProximityBarrierSilicon.lean`, SHA-256 `e65524d0...`)

- **Lines `20-30`:**
  `potNum A B c r = A*(r^2+c) - B*r`, `potDen c r = r*(r^2+c)`,
  `deltaPotNum A B c r = potNum(r+1)*potDen(r) - potNum(r)*potDen(r+1)`.
  Positive means pull (approaching lowers energy), negative means repulsive wall.
- **Lines `38-40`, `deltaPotNum_closed_form`:**
  `deltaPotNum = B*r*(r+1)*(2r+1) - A*(r^2+c)*((r+1)^2+c)`.
- **Line `90`, `short_range_fusion_pull`:** `A*(1+c)*(4+c) < 6B -> 0 < deltaPotNum(A,B,c,1)`.
- **Line `102`, `long_range_coulomb_repulsion`:** `2B < A*r -> deltaPotNum(A,B,c,r) < 0`.
- **Lines `169-200`, `universal_barrier_peak_exists`:** the fusion condition forces a critical radius `r* >= 2` with a strict pull-to-repulsion flip.
- **Lines `204-206`, `canonical_barrier_peak_r12`:** at `(10,60,1)`, `deltaPotNum(11) = 5260 > 0` and `deltaPotNum(12) = -12500 < 0`.

---

## 6. How the measurements fixed the formula specifics

### 6.1 Affine regime: two constants from a sign bracket

Write `Delta(s) = rho - gamma*s = gamma*(s* - s)` with `gamma > 0`, so the crossover is `s* = rho/gamma`.
Two measured values at `s1 != s2` invert uniquely:

```
gamma = (Delta1 - Delta2) / (s2 - s1)
rho   = Delta1 + gamma*s1
s*    = rho/gamma
```

If `Delta1 > 0 > Delta2`, then `s1 < s* < s2`. Applied to the H16 receipts at `s1 = 1/2`, `s2 = 3/2`:

- WikiText-2: `rho = 2118983/250000000`, `gamma = 135493/20000000`, `s* = 4237966/3387325` (about `1.2512`).
- Python: `rho = 7048011/2000000000`, `gamma = 3354231/1000000000`, `s* = 2349337/2236154` (about `1.0506`).

The bridge theorem adds the second threshold. When `rhoB*gammaH < rhoH*gammaB`, the two crossovers are ordered, and the ceiling identity

```
(rhoH - rhoB)/(gammaH - gammaB) - rhoH/gammaH
  = (rhoH*gammaB - rhoB*gammaH) / (gammaH*(gammaH - gammaB))  >  0
```

is exactly the cross-multiplied inequality proved at Lean line `96`. At `0.5B` Python, `Delta_B < 0 < Delta_H` pins both thresholds around the measured point: `rhoB/gammaB < 0.5 < rhoH/gammaH`.

**Honest nuance:** the three H16 points are not globally collinear in parameter count. The verifier proves this with exact divided differences (`A4`), so the affine form is used only as a local two-point normal form that brackets the crossover, never as a global fit.

### 6.2 Barrier regime: one coupling from a measured flip interval

For `V(r) = A/r - B/(r^2+c)`, the continuum force balance `2Br^3 = A(r^2+c)^2` inverts as

```
A/B = R(r*) = 2*r*^3 / (r*^2+c)^2        (peak equation)
B   = A*(r*^2+c)^2 / (2*r*^3)            (inverse formula)
```

`R` is strictly monotone on the measured window because `d/dr log R = 2*(3c - r^2)/(r*(r^2+c)) < 0` for `r^2 > 3c`. The measured flip `r* in (11,12)` at `(A,B,c) = (10,60,1)` therefore inverts to

```
R(12) = 3456/21025  <  A/B = 1/6  <  R(11) = 1331/7442
B in (74420/1331, 105125/1728) = (55.91..., 60.84...),  which contains B = 60.
```

This is the exact sense in which "the measurements derived the mathematical specifics": the two-sided
sign change forces the coupling ratio into an interval whose endpoints are closed-form functions of
the measured crossover coordinate, and the known coupling must lie inside it.

---

## 7. Law 5 Stage A -> B: bare-operator extraction

### 7.1 Vocabulary strip

| Stage A (native story) | Stage B (bare) |
|---|---|
| weight, bitwidth, Hessian, KL | measured coordinate `x`, scalar observable `O(x)`, curvature `O''(x)` |
| nuclear pull, fusion well, strong force | local / short-range term `L(x) = b*psi(x)` |
| Coulomb barrier, electrostatic tail | global / long-range term `G(x) = a*phi(x)` |
| "one dominates locally, the other globally" | sign and magnitude of the dominance ratio `D(x) = L(x)/G(x)` |
| critical distance, flip radius | crossover root `x*` of `O` |

### 7.2 The bare operator

```
O(x) = G(x) - L(x) = a*phi(x) - b*psi(x),   a,b > 0,   phi,psi > 0 on the window.

O_loc(x)  = b*psi(x)        local operator
O_glob(x) = a*phi(x)        global operator
D(x)      = O_loc/O_glob = (b/a)*R(x),   R(x) = psi(x)/phi(x).

Crossover:  R(x*) = a/b =: kappa.
Coupling law: O(x) = a*phi(x)*(1 - D(x)),  a simple transverse root at D = 1.
```

**Scaling laws.** In affine normal form `phi = 1`, `psi = x`: the local term is constant and the global term grows linearly, so the global term wins as `x -> infinity`. In power normal form `phi = x^(-p)`, `psi = x^(-q)` with `q > p > 0`: `R = x^(p-q)` decreases, so the local term dominates as `x -> 0+` and the global term dominates as `x -> infinity`. The crossover is where the two exponents balance.

### 7.3 The inverse crossover principle

Given a measured sign bracket `O(x1) > 0 > O(x2)` and `R` strictly monotone on `[x1,x2]`, the coupling
ratio is forced into the exact interval with endpoints `R(x1)`, `R(x2)` (orientation reversed when
`R` decreases). One further local datum, the slope `m = O'(x*)` at the measured root, fixes both
couplings individually:

```
b = m / (kappa*phi'(x*) - psi'(x*)),     a = kappa*b.
```

The curvature prediction `O''(x*) = a*phi''(x*) - b*psi''(x*)` is then falsifiable. In the affine case
it is exactly zero (a straight-line null). In the barrier case it is strictly nonzero.

### 7.4 Transfer table

| Domain | `x` | `phi` (global) | `psi` (local) | Crossover datum | Status |
|---|---|---|---|---|---|
| Quantization error `Delta KL` | model scale | `1` | `x` | sign flip `0.5B -> 1.5B`, band at `0.5B` | measured and Lean-proved (S65) |
| Two-term potential force | separation `r` | `1/r^2` | `2r/(r^2+c)^2` | flip `r* in (11,12)` | measured and Lean-proved (S71) |
| Finite invariant vs analytic term | deformation scale | generic `phi` | generic `psi` | bracket inversion | mathematical transfer, no experiment claimed |
| Diffusion vs AR / local vs global ML regime | noise or time scale | prior / global score | likelihood / local score | same bracket | operator transfers; no Tidepool/Weft crossover measurement was found |

**What does not transfer (honest obstruction).** The isomorphism is scalar and real. It does not carry
non-Abelian `SU(3)` gauge curvature or WKB complex-phase interference (S65 report line `21`, oracle
lines `103-108`). Any claim that the bare operator "explains" confinement or tunneling is rejected.

### 7.5 Strict null and anti-smuggling rules (enforced in the verifier)

- **N1 single-term null:** with `a = 0` or `b = 0` and positive shapes, `O` cannot change sign. Any two-sided bracket rejects the null.
- **N2 non-monotone shape:** if `R` is non-injective, the bracket cannot locate `x*`. Example: `R(x) = x + 4/x` has `R(1) = R(4) = 5`, so one ratio fits two scales.
- **N3 one-sided data:** a single pull measurement cannot bound the hidden coupling. At `r = 11`, `B = 10^9` survives, while the two-sided bracket excludes it.
- **N4 gauge:** unit rescaling `x -> 7x` with shape pullback and common shape rescaling leave the bracket identical; a one-sided rescale multiplies it by exactly the factor, so it is observable, not smuggled.
- **N5 label independence:** the inversion kernel takes only `(phi, psi, x1, x2)`. Renaming force to score to KL changes no number.

---

## 8. Verification

**Verifier:** `verify_lpi255_crossover_operator.py` (this directory).

| R4 mode | Exit | stdout SHA-256 | stderr bytes |
|---|---:|---|---:|
| `python3 -I -B` | `0` | `8cf1ed607018725e1beb17ac4a838e48100cc7d093273a88890287aed2b44fcf` | `0` |
| `python3 -I -O -B` | `0` | `8cf1ed607018725e1beb17ac4a838e48100cc7d093273a88890287aed2b44fcf` | `0` |
| `python3 -I -B -W error` | `0` | `8cf1ed607018725e1beb17ac4a838e48100cc7d093273a88890287aed2b44fcf` | `0` |

The verifier performs `13` exact checks (`A1-A6` quantization and inversion, `B1-B4` barrier
transfer and null rejection, `C1-C3` shape-generic transfer and gauge), uses only `int` and
`fractions.Fraction`, contains zero float literals, zero `assert` tokens, and zero em dashes.

### Provenance hashes

| Artifact | SHA-256 |
|---|---|
| `track-s65.../TwoWayTransfer.lean` | `ba45f37bf96dab5e580df20aa0c656fdfceb59c69f83d2509ff4f89c226d46ca` |
| `track-s65.../two_way_transfer_oracle.py` | `a5c0639aeb49b6ef554f01a7b04d9561ff4f2d974365a7a9e5df81134325ef15` |
| `track-s65.../two_way_transfer_certificate.json` | `ea0e5ae60e175e73b6694a936f464a84db60aca8c82b433d4933add58d827f0d` |
| `track-s65.../TWO_WAY_TRANSFER_REPORT.md` | `7b8944bc29738582553c99a1fe8a660d9c919fca5b1f6af969b97f4adaec217c` |
| `track-s71.../ProximityBarrierSilicon.lean` | `e65524d00529a2098cb18fb994a6530989a1dfc0c2ce7989bfa9788b873cd7b1` |
| `track-s71.../S71_PROXIMITY_BARRIER_SILICON_REPORT.md` | `86a32e41929c766f1cf5dcafaacaaa9e25486ac3eadb5213ad0b386270675b03` |

Git provenance for the S71 kernel: `silikernels` commit `34e07603ab679b36c5ee5edfc10d192a58d226b2`.

---

## 9. Limitations

1. The S65 and S71 tracks live only in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (not a git repository). No git object contains the S65 study; the S71 Lean file exists in `silikernels` history. Tracks are identified by file SHA-256 and brain transcript line numbers.
2. The PI's "fusion" memory is matched by S71's `short_range_fusion_pull` and the Coulomb-barrier discussion. S65's Lean kernel uses the polynomial Coulomb-vs-short-range model `r^3 V = a r^2 - b`, while the conversational mapping uses Yukawa `e^{-r/r0}/r`. Both are reported; I do not claim the historical proof used the exact Yukawa form.
3. The `0.36B -> 0.5B -> 1.5B -> 3B` sweep is re-entrant. The affine inversion is a local two-point normal form, and the verifier explicitly falsifies global collinearity.
4. Media (images, audio, video) in the brain archive were not inspected.
5. The air-gapped directories were excluded from every search command, and no content from them appears here.
