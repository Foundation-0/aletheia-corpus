# Assignment: Exact Conductive-Medium Thomson Dissipation, RC Elmore Delay & Stationary-Compute Energy Scaling Certificates
Working repo: `/tmp/work_island3_silic0n` (`Foundation-0/silic0n`).
Create branch `feat/conductive-medium-elmore-sram-certs` off `HEAD` and place all new files strictly inside `studies/conductive-medium-elmore-sram-certs/` (do NOT touch `catalog.json`, root `README.md`, or `LICENSE`, so there are zero merge conflicts with open PRs!).

## Scientific Core (Exact Physical-Substrate Circuit & Energy Laws over `Int`/`Fraction`)
Build and formally verify four exact physical-computing modules connecting conductive network physics, distributed RC interconnect scaling, and stationary in-memory energy bounds:
1. **Universal Thomson's Principle & Dirichlet Joule-Dissipation Optimality (Cleared-Denominator `Int`):**
   - For any finite conductive network with positive integer conductances `g_e > 0`, node potentials `v`, and interior harmonic balance (`sum_{j} g_{ij}(v_i - v_j) = 0` at every interior node `i`), prove universally over `Int`:
     - Non-negativity `P(v) = sum_e g_e (v_i - v_j)^2 >= 0`,
     - Exact **Orthogonality / Thomson Decomposition**: for ANY perturbation `h` vanishing on boundary terminals (`h_b = 0`), the cross-term `2 * sum_e g_e (v_i - v_j)(h_i - h_j) = 0` identically, yielding **`P(v + h) = P(v) + P(h) >= P(v)`** (strictly `> P(v)` whenever `h` is non-constant on a connected edge!).
     - Instantiate on exact `2`-node series, `3`-node star-delta (`Y-Delta` exact rational equivalence!), and `4`-node Wheatstone bridge networks (exact rational effective conductance + exact zero-current balanced bridge condition `g_1 g_4 = g_2 g_3`!).
2. **Exact Distributed RC Ladder Elmore Delay (`O(N^2)`) & Optimal Repeater Linearization (`O(N)`):**
   - Prove universally over `Nat`/`Int` the exact Elmore delay sum `2 * sum_{k=1}^N k = N * (N + 1)` (`tau_N = r * c * N(N+1)/2`, quadratic interconnect scaling wall!).
   - Prove universally the exact cleared-denominator **AM-GM Repeater Optimality Inequality**: for positive wire term `A = alpha * N^2`, repeater cost `B = t_buf`, and segment count `m >= 1`, `(A + m^2 * B)^2 >= 4 * m^2 * A * B`, establishing the exact linear-in-`N` lower bound on repeatered delay and exact crossover length `N*` where `m >= 2` repeaters strictly beat unbuffered wire!
3. **Exact Stationary-Compute vs Bus-Transfer Energy Separation (`E_vn / E_cim`):**
   - Model transferring `M` operand weights across bus capacitance `C_bus` (`E_vn = M * C_bus`) vs stationary local bitcell accumulation (`E_cim = M * C_loc + C_acc`, exact rational capacitance ratios in scaled `fF` units, constant `V_dd^2` factored out).
   - Prove universally over positive integers: whenever `C_bus >= (K + 1) * C_loc` and `M * C_loc >= K * C_acc`, the energy savings ratio strictly satisfies `E_vn > K * E_cim` (e.g., exact `> 8x` dominance on representative planar CMOS / open-PDK capacitance budgets, explicitly labeling modeled physical parameters as design-point inputs vs universal algebraic theorems!).
4. **Volatile `binary64` Cancellation Negative Control:**
   - Construct an explicit near-balanced Wheatstone bridge witness (`g_1 g_4 - g_2 g_3 = 1` at `2^{27}` conductance scale) where `binary64` reports exact balance (`0`) while exact `__int128` arithmetic proves non-zero bridge current (`1`), confined strictly to a volatile negative control.

## Mandatory 4-Language Independent Verification (ZERO Vacuity!)
1. **Pure-`Init` Lean 4.36.0 (`studies/conductive-medium-elmore-sram-certs/lean/ConductiveElmoreCert.lean`):**
   - Pure `Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `Classical.choice`, ZERO hardcoded `9=9` literal tautologies!).
   - Prove `>= 45` **genuinely universally quantified** theorems over `Int`/`Nat`: Thomson's quadratic decomposition `P(v+h) = P(v) + P(h)` on series, star, and Wheatstone networks; exact `Y-Delta` conductance equivalence; Wheatstone exact balance `g_1 g_4 = g_2 g_3 <-> v_bridge_diff = 0`; exact Elmore triangular sum `2 * triSum N = N * (N + 1)` by induction; universal cleared-denominator AM-GM repeater lower bound `(A + m^2 * B)^2 >= 4 * m^2 * A * B` & exact optimality equality at `A = m^2 * B`; universal stationary-vs-bus energy ratio dominance `E_vn > K * E_cim`!
   - Include `#print axioms <thm>` for EVERY theorem — every single one must report `[]`.
   - Run `lake build` (`RC=0`) and `$HOME/.local/bin/leanchecker --fresh ConductiveElmoreCert` (`RC=0`, record peak RSS `<200 MiB`).
2. **Exact Python Oracle (`python/verify_conductive_elmore.py`):**
   - Pure stdlib (`int`, `fractions.Fraction`, `hashlib`, `json`, `sys`); ZERO bare `assert`s; deterministic `certificate.json` + SHA-256; kills `>= 80` forged certificates across `>= 8` tamper classes (`0` false accepts).
   - Byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
3. **Independent Strict C11 Verifier (`src/conductive_elmore_cert.c`):**
   - Independently recomputes ALL Thomson network dissipations, `Y-Delta` identities, Wheatstone bridge solutions, RC Elmore ladders (`N = 1..64`), repeater optima, stationary-vs-bus design tables, and `>= 80` mutant rejections from parsed inputs using overflow-checked `__int128` arithmetic (ZERO hardcoded summary literals!).
   - Compile & pass BOTH `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` (report benchmark checks/s) AND `-std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic`, byte-identical to Python.
4. **End-to-End Check, Hygiene & Ship PR:**
   - Include `check.sh`, `.gitignore` (ignoring `.lake/`), and concise technical `STUDY.md` (clean direct prose, clearly distinguishing universal theorems from modeled CMOS parameter inputs; ZERO internal IDs like `LPI-*`/`EXP-*`/`SOP-*`/`S258`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/model names, ZERO secrets).
   - Remove `.lake/`, compiled binaries, and `__pycache__` before commit.
   - Run `$HOME/.local/bin/aletheia audit-check studies/conductive-medium-elmore-sram-certs --safety-scan --include-host-hygiene --lean-audit --json` (`PASS`, `0` findings).
   - Commit cleanly on `feat/conductive-medium-elmore-sram-certs`, push to `origin` (`Foundation-0/silic0n`), open PR via `gh pr create`, and check `gh pr checks`.
   - Write a compact `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_ISLAND3_SILIC0N_DEC13.md` and remove `/tmp/work_island3_silic0n` after verified push.
