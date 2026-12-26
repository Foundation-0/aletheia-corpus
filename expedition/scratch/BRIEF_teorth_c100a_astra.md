# Teorth Record Strike T3 — C100a (Planar Unit-Distance Measurable Independence / Sparse Farkas Dual + Algebraic Congruence Orbits)

You are executing a pure-mathematics record strike targeting **constant `100a`** in `teorth/optimizationproblems` (`main` pinned at `965c866653906f1a4bf5373ff30e21528bca0b3c`), guided by `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/TEORTH_OPT_PORTAL_CONVERGENCE.md` (Section 2, Strike #3).

## Live Frontier to Beat (Check Fresh via `gh` First!)
- `teorth/optimizationproblems` `constants/100a.md` on `main`: `[1/2, 9/16]` with `0.546510900175*`.
- Best open PR at snapshot: `#1041` upper **`0.546510163345*`** via `1027 d^2 + 93483542986 d <= 51089706654` (3 probes `X36, D36, D19_refl33`, 132 unit triangles, 329 `E(2)` transfers, 9 hypermetric inequalities; fixed-row floor `B/(K+G) = 51089706654 / 93483544013 ≈ 0.5465101606213749`).
- First check `gh pr list --repo teorth/optimizationproblems --state open --search "100a"` to ensure no newer PR has lowered `100a` further!

## Mathematical Strategy (Exact-Operator Transfer from Our Orgs)
1. Fetch `constants/100a.md` and `#1041`'s exact data, probes, hypermetric rows, congruence transfers, and verification scripts. Replay `#1041`'s exact polynomial, number-field checks ($\mathbb{Q}(\sqrt{33}, i\sqrt{3})$), and spectral floor completely first.
2. Note the crucial insight from our portal excavation: on `#1041`'s fixed rows, the spectral-only floor is `B/(K+G) ≈ 0.5465101606213749`. To strictly beat `#1041` (`0.546510163345*`) — and ideally break below `0.546510` or further! — you can BOTH:
   - Tighten the spectral floor enclosure / Bessel tail on existing rows (immediate gain toward `0.5465101606...` if `#1041` left `2.7e-9` on the table!), AND/OR
   - **Add genuinely new exact valid constraints** using `Foundation-0/math0#159` sparse Farkas dual peeling + `Foundation-0/incentre-lattices#126/#133` Eisenstein/mixed-Gram exact circle & bisector geometry:
     - Enumerate valid additional short hypermetric inequalities (e.g. integer vectors $b$ with $\sum b_i = 1$, $\|b\|_1 \le 7$, or clique/wheel/odd-hole/5-cycle valid inequalities on the unit-distance probe graph!),
     - Add missing exact `E(2)` congruence orbits across `X36, D36, D19_refl33` (and test adding a compact 4th exact algebraic Moser-spindle / Golomb / Eisenstein-twist probe whose coordinates lie cleanly in an exact number field!),
     - Re-solve the constrained LP dual in exact rational arithmetic so $B/(K+G)$ drops strictly AND the certified quadratic/polynomial $P(d) > 0$ on $[q, 1]$ excludes all $d \ge q$ strictly below `#1041`'s exact positive root!
3. **Exact Certification & Kill Gates (Laws 3 & 4):**
   - Every hypermetric/combinatorial inequality MUST be proved valid for all $\{0,1\}$ independent-set indicator vectors on the probe graph (exact brute-force or integer-LP proof!).
   - Every unit-distance edge and `E(2)` congruence MUST be verified in exact algebraic number-field arithmetic (zero floating-point tolerances!).
   - Spectral floor over $[0, R]$ and analytic Bessel tail MUST use rigorous outward interval/rational/Arb-style enclosures (never heuristic grid sampling!).
   - Independent 0-shared-code verifier (`int`/`Fraction` + rigorous interval arithmetic where Bessel $J_0$ enters, `0` uncertified floats, `0` bare `assert`s), `>= 15` adversarial mutation kills, `3/3` R4 parity.

## Deliverables & Strict `SOP-23` / `teorth` Human-Review Policy
- **DO NOT open any PR on `teorth/optimizationproblems` directly!**
- **If `RECORD_BEATEN=YES`:**
  1. Open a PR on `Foundation-0/math0` in strictly disjoint directory **`teorth_c100a/`** (branch `feat/teorth-c100a-record`, author `Ahraz Arifuddin <shahid@askaconsult.com>`, `apros` prose, `0` internal IDs/host paths/model names/Co-Authored-By).
  2. Push a clean fork branch `ahrazzle/optimizationproblems:100a-upper-bound-improvement` based on latest `teorth/optimizationproblems:main`.
  3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_100a_pr/{diff.patch,body.md,VERIFICATION.md}` (`body.md` in crisp `apros` voice with concise AI disclosure per `CONTRIBUTING.md`, ZERO `"The asterisk stays..."` line, ZERO internal IDs/host paths/model names).
- **If `RECORD_BEATEN=NO`:**
  - Document exact verified best value vs `#1041` and obstruction to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_100a_pr/VERIFICATION.md`.

## Required Receipts (Write BOTH Identically, `<=20` Lines!)
Write identical key=value receipts to BOTH:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c100a_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c100a_ext_receipt.txt`
Keys: `STATUS`, `RECORD_BEATEN` (`YES`/`NO`), `OLD_MAIN_BOUND`, `BEST_OPEN_PR`, `BEST_OPEN_PR_BOUND`, `NEW_BOUND`, `GAIN`, `MATH0_PR_URL`, `TEORTH_FORK_BRANCH`, `TEORTH_FORK_SHA`, `DIFF_PATH`, `BODY_PATH`, `VERIFICATION_PATH`, `INDEPENDENT_ORACLE`, `MUTANTS_KILLED`, `R4_PARITY`, `CORE_FLOATS`, `BARE_ASSERTS`, `PYCACHE`, `CLEANUP_OK`.
Clean up all temporary clones in `/tmp` via `shutil.rmtree` before exit.
