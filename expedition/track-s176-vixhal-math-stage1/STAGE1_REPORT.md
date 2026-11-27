# Track S176 (`EXP-Q52a/b`) — Stage-1 Pure-Z/Q & Pure-`Init` Lean 4.36.0 Probe Report

- **Track ID:** `TRACK-S176`
- **Preregistration ID:** `PREREG-W22-VIXHAL-MATH` (SHA-256: `0dc7f99a14713f2515de9738b2b5ad5035c7b3631fa2e690fe834fbb40204e88`)
- **Verdict SHA-256:** `db47ef078d140deb8bb5710a3091e48929a667b0ca3e26cda03edf7d4cfb5a6c`
- **Compute Mode:** CPU-only (`0` floats, `0` bare `assert`s, `WEIGHTS=0`, `0` C extensions, `0` shared upstream code)
- **Portal 200 (`local-hopf-problem`) Dossier SHA-256:** `75e6553cb63eec1e3436e6d9752e30ac3f9bea454f87761b2a8ac7af19771af7`
- **Portal 201 (`hepp-martin-conflict`) Dossier SHA-256:** `401a16879c01217886e8afe15ef5bffc3d7d258c7fd46ba44fc062409ddd1821`

## Verdict Summary

| Experiment Arm | Verdict | Scope |
|---|---|---|
| `EXP-Q52a` (`local-hopf-problem`) | **`PROMOTE_TO_STAGE2`** | Pure-Z/Q closed-form Q(sqrt(15)) centered-Taylor Prop. 5.2 certificate + Prop. 5.1 exact prerequisites + strict sharpening (kappa_2 3/10 -> 589/1000 at T0=1/100; kappa_2=3/10 extended to T0=1/80; 80 leaf boxes / 159 total tree evals vs upstream 34,150 arb boxes); full-8D-N explicit (t*, s*) witness held as CS-06 obstruction. |
| `EXP-Q52b` (`hepp-martin-conflict` Z/Q Oracle + S161 Bridge + Core Lean) | **`PROMOTE_TO_STAGE2`** | Pure-Z/Q flat-DP exact Hepp (Pair 3 H(Ga\0)=H(Gb\0)=5237427787193/1944 directly over Z), Pair 1-3 Martin/trees/c2^(2,3)/cyclic-6-edge-connectivity, Track S161 Z_M(t) & hyperplane z_1 separation (7-loop co-Hepp pairs & 13-loop Pair 3), and <60s pure-Init 0-native_decide representative core kernel theorems PASS; full 13-loop 0-native_decide Lean kernel replay in <60s graded KILL_FALSIFIED. |
| `EXP-Q52b` Sub-Probe: 13-Loop `0`-`native_decide` Full Kernel Replay `< 60 s` | **`KILL_FALSIFIED`** | Pure-Init 0-native_decide kernel reduction scales linearly in evaluated terms inside Lean's WHNF kernel. A 256-mask chunk compiles cleanly in <60s, but full 13-loop Hepp replay spans 2^26 subsets (262144x the 256-mask chunk) or 1235990/1223656 non-isomorphic flats (~19312.34x K4's 64-subset lattice), strictly violating the <60s compile cap under 0-native_decide kernel reduction. |
| `EXP-Q52a` Sub-Target: Full 8D `N` Constructive `(t*, s*)` | **`OBSTRUCTION_IDENTIFIED` (`CS-06`)** | Closed-form Q(sqrt(15))(t,u) arithmetic proves Prop. 5.2 on [0, T0]x[-1,1] with 0 floats and 0 arb, and Prop. 5.1 prerequisites are exact over Z/Q. However, closing an explicit numerical pair (t*, s*) over all of N = G_2(T(S^2 x S^2)) from quadratic_coefficients.json alone is blocked by two non-constructive steps in PROOF.md:277-296: (1) h^(3) = 2*h*chi_t*g_t solves the implicit PDE Delta_Sigma chi_t = V^(3) - mu_t on Sigma extended by an unspecified smooth tubular cutoff, and (2) s_0(t) relies on a pure compactness argument without explicit C^4 constants. |

---

## 1. `EXP-Q52a` — Exact Pure-`Z/Q` Local-Hopf Witness (`local-hopf-problem`)

1. **Main-Branch `TAIL[0]` Bug vs PR `#1` Exact `Q(sqrt(15))` Audit:** Main `ratio = k*(81/82)^2` (`ub = 4.069019782176e-73`) strictly underestimates even the `n=81..100` partial sum (`lb = 4.069043932280e-73`), whereas PR `#1`'s `ratio = k` (`lb = 4.083371517263e-73`) soundly bounds the full infinite tail. R5 refusal triggered on `main_buggy` (`True`).
2. **Exact Closed-Form `Q(sqrt(15))(t, u)` Collapse:** Substituting `k = 4 - sqrt(15)` reduces the infinite series `u*f_bb'(u) + (u^2-1)*f_bb''(u)` to `sum_(n=1..6) n^2 H_n T_n(u) + (42025/36)*sqrt(15) - 210125/(12*(4-u))`, matching the 80-term Chebyshev series at all 5 test points `u in {-1, -3/10, 0, 7/10, 1}` with `max_abs_err <= 0.2679100134e-68` (`< 10^-65`), and satisfying `Fx(t, -u) == Fy(t, u)` algebraically across every bivariate coefficient.
3. **Zero-Float Centered-Taylor Proposition 5.2 Certificates:** Baseline `(T0=1/100, kappa=3/10)` closes in **`80`** certified leaf boxes (`159` total tree evals) vs upstream `34,150` `arb` boxes (**`426.87x`** fewer leaf boxes) and sharpens `kappa_2` to **`589/1000`** at `T0=1/100` and extends `kappa_2=3/10` to **`T0=1/80`**:

| `T0` | `kappa_2` | Certified | Leaf Boxes (Tree Evals) | Certified Lower Bound `min G` |
|---|---|---|---|---|
| `1/100` | `3/10` (`~0.3000`) | `True` | `80` (`159` evals) | `0.3333019218` |
| `1/100` | `29/50` (`~0.5800`) | `True` | `142` (`283` evals) | `0.5804989392` |
| `1/100` | `589/1000` (`~0.5890`) | `True` | `216` (`431` evals) | `0.5890106985` |
| `1/80` | `3/10` (`~0.3000`) | `True` | `96` (`191` evals) | `0.3131636902` |
| `1/70` | `1/5` (`~0.2000`) | `True` | `110` (`219` evals) | `0.2006216860` |
| `1/60` | `1/50` (`~0.0200`) | `True` | `124` (`247` evals) | `0.0218859849` |

4. **R5 Must-Fail Controls:** `T0=1/58, kappa=0` rejected with counterexample `(t=1/58, u=1, G_ub=-0.0279625064)`; `T0=1/100, kappa=3/5` rejected with witness `(t=127/12800, u=-19/64, G_ub=0.5959101152)`.
5. **Prop. 5.1 Pure-`Z/Q` Prerequisites:** `165 x 715` frame matrix exact rank = **`165`** mod `1073741789` (R5 164-row rank = `164`); 4D 2-jet tilt Hessian Sylvester `LDL^T` inertia = `[4, 0, 0]` across all `5` sampled `(t, r)` pairs (perturbed inertia = `[3, 1, 0]`); exact rational Sturm chain degree-`7` polynomial `(4-u)*(F_0_lower(u)-1)` has **`0`** roots in `[-1, 1]` with positive endpoints.

---

## 2. `EXP-Q52b` — Exact Pure-`Z/Q` Flat-Flag Oracle, `Track S161` Bridge & Pure-`Init` Lean `4.36.0` Probe

1. **Exact Arbitrary-Precision `Z` Hepp Bound on Pair 3 (`Ga\0` vs `Gb\0`):** Grouping `2^26` edge subsets into `(flat F, cardinality k)` states reduces Pair 3 to `(1235990, 1223656)` flats and `(2103112, 2086958)` `(F, k)` states, computing exact `493`-bit `D^25 * H` directly over `Z` (`0` C, `0` CRT required for equality) with reduced rational value **`5237427787193/1944`** (`~2694150096.2926954732`), also matching across all 22 CRT primes (`prod bits=660` > `bound bits=550`).
2. **All Pair 1-3 Martin, Trees, `c2^(2,3)` & Cyclic 6-Edge-Connectivity Checks:**

| Pair | `M(G)` (= `trees(v=0)`) | `M(G^[2])` | `c2^(2,3)` | Structure |
|---|---|---|---|---|
| Pair 1 | `79588` vs `79588` | `348839598217834266624` vs `348843461127526416384` | `(0,0)` vs `(0,0)` | `cut >= 6` (16368 splits) |
| Pair 2 | `73720` vs `73720` | `284715817343259770880` vs `284712506277809356800` | `(0,2)` vs `(0,2)` | `cut >= 6` (16368 splits) |
| Pair 3 | `71544` vs `71604` | `268222963836147204096` vs `268261011285444919296` | `(0,1)` vs `(0,0)` | `cut >= 6` (16368 splits) |

3. **`Track S161` EPW `Z_M(t)` & Hyperplane `z_1` Bridge:** Full EPW recurrence verifies `[t^1]Z_M(t) == W_{rk-1}(M)`, separates both 7-loop co-Hepp pairs cleanly, and separates 13-loop Pair 3 by flat counts (`1235990` vs `1223656`) and `z_1 = W_{12}` (**`2030`** vs **`1997`**; `p_1 = 2004` vs `1971`):

| Graph | Exact `H` | Total Flats | `z_1 = W_{r-1}` | `P_M(t)` |
|---|---|---|---|---|
| `K4_3loop` | `84` | `15` | `7` | `[1, 1]` |
| `7loop_pair1_a` | `110864` | `1220` | `72` | `[1, 58, 249, 60]` |
| `7loop_pair1_b` | `110864` | `1145` | `68` | `[1, 54, 226, 60]` |
| `7loop_pair2_a` | `123260` | `1237` | `72` | `[1, 58, 254, 69]` |
| `7loop_pair2_b` | `123260` | `1144` | `67` | `[1, 53, 219, 56]` |

4. **Pure-`Init` Lean `0`-`native_decide` Kernel Feasibility Probe (`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`):** Compiled cleanly `< 60 s` with `0` `Mathlib` imports, `0` `sorry`, and `0` `native_decide` / `Lean.ofReduceBool` across all `7` kernel/CRT theorems (while R5 static audit rejected injected `native_decide`, `sorry`, and non-`Init` imports), whereas full `13`-loop `2^26` (`262144x` chunk256) / `1235990`-flat (`19312.34x` `K4` 64-subset lattice) `0`-`native_decide` WHNF kernel replay is strictly **`KILL_FALSIFIED`** under the `< 60 s` compile cap.

| Lean Theorem | `#print axioms` |
|---|---|
| `HeppKernelCore.ga_cuts_chunk256_kernel` | `['propext']` |
| `HeppKernelCore.ga_gb_crt_uniqueness_kernel` | `['propext', 'Classical.choice', 'Quot.sound']` |
| `HeppKernelCore.ga_local_structure_kernel` | `[] (0 axioms)` |
| `HeppKernelCore.gb_local_structure_kernel` | `[] (0 axioms)` |
| `HeppKernelCore.k4_hepp_exact_kernel` | `['propext']` |
| `HeppKernelCore.primes_bound_kernel` | `[] (0 axioms)` |
| `HeppKernelCore.primes_coprime_kernel` | `[] (0 axioms)` |

