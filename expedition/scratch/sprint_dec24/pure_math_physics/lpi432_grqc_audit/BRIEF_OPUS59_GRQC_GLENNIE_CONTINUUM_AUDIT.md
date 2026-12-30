# Pure-Math, Octonionic Algebra, and General-Relativity Lean 4 Audit of `lukehutch/gr-qc` (and `lukehutch/matmul-9-ov-4`)

ALETHEIA-SCOPE: pure-lean

Output directory (writable):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi432_grqc_audit`

Primary raw harvest (read-only):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/portals_dec30_chiasm_grqc/RAW_GR_QC.md`
(also inspect `grqc/` metadata in the same directory)

## Scope & Strict Scientific Standards
**LICENSE HYGIENE (`license: null`):** `lukehutch/gr-qc` has NO open-source license (`license: null`, all rights reserved). Treat `RAW_GR_QC.md` strictly as read-only study material: cite claims/theorems cleanly, NEVER copy/paste or vendor source text/code from `gr-qc` into deliverables; write 100% clean-room original scripts, proofs, and prose.

You are conducting an adversarial, steelmanned, zero-shared-code mathematical and Lean 4 formal-verification audit of the six-paper arc in `lukehutch/gr-qc` (`main@c49d9242af046267a0103ba405f46582332a1f7e`) and checking exact-operator convergences or obstructions against our canonical math/physics repositories (`Foundation-0/continuum`, `Foundation-0/physics0`, `Foundation-0/gravity`, `Foundation-0/math0`, `[REDACTED_SECRET:private_org_ref]`).

Do NOT dismiss anything prematurely, and do NOT accept any third-party claim without exact verification! Split prototype friction / axiomatic smuggling from genuine mathematical structure.

## Mandatory Deliverables
0. **Prior-Baseline Delta Context (Do NOT Waste Time Re-Checking Unchanged Old Files):**
   - Our earlier Dec 5 `P500` check of `lukehutch/gr-qc` (`main@886c8872a492`) saw 5 papers and 34 `.lean` files (all 0 sorry/custom-axiom/`native_decide` at that commit, with Paper IV $H_0^*=68.7505$ quarantined).
   - Today's Dec 30 snapshot (`main@c49d9242af04`) expanded to **6 papers (+Paper VI: Octonionic Reality / Glennie $G_8$ qutrit test $\le 4/27$ in $J_3(\mathbb{O})$, conditional Born/MLR, uncomputability corollary) and 40 `.lean` files (+6 new Lean files)**!
   - Focus your deepest audit effort on the **NEW Paper VI + the 6 new/updated `.lean` files**, while running an automated mechanical scan across all 40 `.lean` files for `axiom`/`sorry`/`admit`/`opaque`/`native_decide`/`unsafe`.

1. **Complete Lean 4 Forensic Audit of all 40 `.lean` files in `lukehutch/gr-qc`:**
   - Extract and inspect EVERY `.lean` file in `RAW_GR_QC.md`.
   - Catalog EVERY `axiom`, `sorry`, `admit`, `opaque`, `native_decide`, custom postulate, or vacuous/tautological definition vs genuine nontrivial proved theorems!
   - Separate what is *genuinely proved from Mathlib/core foundations* from what is *assumed as an axiom and merely restated*.
   - Summarize in a structured table (`LEAN_AUDIT_TABLE.json` + section in report).
2. **Independent Zero-Shared-Code Exact-Rational Verification of Paper VI (Glennie $G_8$ Identity & $4/27$ Bound in the Exceptional Jordan Algebra $J_3(\mathbb{O})$):**
   - Write a fresh, zero-float (`int` / `fractions.Fraction` ONLY, zero bare `assert`s) Python verifier `verify_glennie_j3o.py` from first principles (Cayley-Dickson octonions $\mathbb{O}$ over $\mathbb{Q}$, Hermitian $3\times 3$ matrices $J_3(\mathbb{O})$ with Jordan product $X \circ Y = \frac{1}{2}(XY + YX)$).
   - Independently verify:
     (a) Glennie's degree-8 identity $G_8(X, Y, Z) = 0$ identically on special Jordan algebras ($\mathbb{R}, \mathbb{C}, \mathbb{H}$ Hermitian $3\times 3$ matrices),
     (b) Exact nonzero evaluation of $G_8$ on $J_3(\mathbb{O})$,
     (c) Whether Paper VI's claimed sharp upper bound $\le 4/27$ (and the 64-setting qutrit / Albert-algebra obstruction and conditional Born/MLR claims) actually hold mathematically, or whether there is a normalization bug, missing hypothesis, or counterexample!
   - Run 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and a mutation test (`mutate_glennie_j3o.py`) achieving 100% kill rate.
3. **Exact Derivation & Assumption Audit of Papers I–V vs `Foundation-0/{continuum,physics0,gravity}`:**
   - Audit Paper I ($F = -\hbar\nabla\omega$, $m_g = m_i$, unitary BMV), Paper II (quaternionic Dirac), Paper III (vacuum-bandwidth axioms $\to$ Einstein field equations & $\sqrt{2}\,\ell_P$ floor), Paper IV (Planck-to-Hubble 7 laws, $H_0^* = 68.7505$, Landauer radiative caps), and Paper V ($\mathbb{H}_0 \subset \mathbb{O}$ 7D internal algebra, $N_g = 3$).
   - Isolate EVERY hidden assumption, dimensional-analysis leap, circular premise, or genuine mathematical derivation!
   - Cross-check directly against our active equilibrium/continuum derivations in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (and local checkouts of `continuum`/`physics0`/`gravity` if present, or their summaries in `cartography/`): where is there a genuine exact-operator convergence (e.g., finite-resolution/bandwidth cutoff, bounce radius vs $\sqrt{2}\,\ell_P$, gradient-equilibrium force law) vs an irreconcilable obstruction or numerology?
4. **Bonus SOP-10 Check (`lukehutch/matmul-9-ov-4`):**
   - If publicly reachable (read-only), inspect `https://github.com/lukehutch/matmul-9-ov-4` (Lean repo!) and check whether it contains genuine verified fast-matrix-multiplication algebraic identities (tensor rank / Strassen-style bilinear algorithms) or just scaffold/axioms, and whether anything transfers to `Foundation-0/math0`.
5. **SOP-27 Recursive Why-Peel & Unlock Synthesis:**
   - Peel the strongest verified core of `lukehutch/gr-qc` (especially the octonionic Glennie $G_8$ obstruction and any non-circular continuum/bandwidth law) to certified mathematical bedrock (stopping strictly at proven bounds).
   - Identify any concrete, verified `N1`/`N2` theorem, minimal counterexample, or upstream contribution worth shipping to `Foundation-0/math0`, `Foundation-0/continuum`, or `Foundation-0/physics0`.
6. **Final Report & Checksums:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi432_grqc_audit/OPUS59_GRQC_AUDIT_REPORT.md` + `SHA256SUMS`.
