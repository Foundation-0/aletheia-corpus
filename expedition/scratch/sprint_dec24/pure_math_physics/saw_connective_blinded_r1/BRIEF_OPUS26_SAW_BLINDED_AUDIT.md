ALETHEIA-SCOPE: pure-lean

# Independent Blinded Mathematical & Code Verification: Exact Upper Bounds for Self-Avoiding Walk Connective Constants

You are performing a ruthless, independent, zero-shared-code adversarial mathematical and computational audit of a candidate pure-mathematics / lattice-combinatorics submission claiming three strict improvements over published rigorous upper bounds for self-avoiding walk (SAW) connective constants on:

1. 3D Simple Cubic lattice ($\mathbb{Z}^3$): claimed $\mu(\mathbb{Z}^3) \le 946853293/200000000 = 4.734266465$ (claimed strictly below Pönitz–Tittmann 2000 `4.7387`)
2. 2D Triangular lattice ($\mathbb{T}$): claimed $\mu(\mathbb{T}) \le 846994047/200000000 = 4.234970235$ (claimed strictly below Alm 2005 `4.251419`)
3. 2D Kagome lattice: claimed $\mu(\text{Kagome}) \le 16033823/6250000 = 2.56541168$ (claimed strictly below the Guttmann–Parviainen–Rechnitzer + Duminil-Copin–Smirnov transfer bound $g(h) = (h+\sqrt{h^2+4h})/2 \approx 2.5674465$ where $h = \sqrt{2+\sqrt{2}}$)
Plus two diagnostic lattices: 2D Square ($\mathbb{Z}^2$, `2.6785876447`, explicitly tagged N0) and 2D Honeycomb ($\mathbb{H}$, `1.8706089175 > \sqrt{2+\sqrt{2}}`, sanity check).

## Read-Only Snapshot & Writable Output Directory

- **Read-only candidate snapshot (do NOT modify):** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/saw_connective_blinded_r1/`
  - `REPORT.md`
  - `PRIOR_ART_SAW_CONNECTIVE.md`
  - `verify_saw_bounds.py`
  - `mutate_saw_bounds.py`
  - `verification.txt`, `mutation_audit.txt`, `SHA256SUMS`
  - `certificates/` (`bounds.json`, `cubic.keep`, `cubic.v`, `triangular.keep`, `triangular.v`, `square.keep`, `square.v`, `honeycomb.v`, `kagome.v`)
- **Writable audit workspace (write all your scripts and reports here):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/saw_connective_blinded_r1/`
- **Required final verdict report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/saw_connective_blinded_r1/BLINDED_AUDIT_VERDICT.md`

Strictly CPU-only. Use standard system `python3 -I -B` (pure Python stdlib `int`/`fractions.Fraction`, zero floats in any proof-checking path).

## Audit Mandate — Try to Break Every Proof, Invariant, Edge Case, and Line of Code

Treat this submission as potentially flawed until EVERY mathematical step and EVERY certificate check is independently established from scratch. Specifically audit all 6 pillars below:

### 1. Mathematical Soundness of the Direct Chord-Shortcut Automaton (§1–§2)
- Check the visited-site invariant for the backwards path $P_0 = 0, P_1, \dots, P_l$ with chord jumps. Could discarding intermediate sites while retaining a site beyond a chord EVER accidentally forbid a genuine SAW step or collapse distinct physical walks into the same transition?
- Check the **tie-breaking / symmetry canonicalization** proof with extreme care:
  - When a state path is symmetric (nontrivial stabilizer in $D_4$, $D_6$, or the 48-element signed-permutation group $B_3$ of $\mathbb{Z}^3$), does choosing the first minimizing symmetry in fixed order produce a genuine injection from $n$-step SAWs into move-choice sequences of the automaton?
  - Specifically check whether applying the forgetting rule *after* canonicalization could ever double-drop or mis-index a legal next physical step, or whether parallel moves (two distinct admissible directions $d_1 \ne d_2$ mapping to the same canonical target state) are handled with exact multiplicity without dividing by any stabilizer.
- Check the **packed base-128 coordinate encoding** ($x + 128y + 128^2 z$): prove whether carries or overlaps can occur for all reachable coordinates up to $k \le 32$, including differences $P_i - P_j$ and one-step neighbor checks on $\mathbb{Z}^2$, $\mathbb{Z}^3$, and the 60-degree triangular coordinate system.
- Check the **positive-vector Collatz–Wielandt inequality** $q A v \le p v$ with $v_i > 0$ on potentially reducible / transient nonnegative matrices: verify the exact induction proving $c_n \le (\max v / \min v)(p/q)^n$ and hence $\mu \le p/q$.

### 2. Mathematical Soundness of the Honeycomb-to-Kagome Conflicting-Detour Proof (§3–§5)
- This is the most delicate and clever proof in the paper — scrutinize EVERY step ruthlessly:
  - Does EVERY rooted Kagome SAW $e_0, \dots, e_n$ uniquely produce a honeycomb SAW spine $u_0, \dots, u_m$ (coalescing runs of length 1 or 2) plus bounded endpoint choices, with zero missing edge cases (e.g. $m=0$, $m=1$, closed-loop edge reversals, endpoint traps, initial edge orientation)?
  - Verify the **internal contact matching claim**: do nonconsecutive adjacent *internal* honeycomb spine vertices really have disjoint third-edge pairs (forming a matching, never a shared edge across 3 vertices)? Verify carefully on the bipartite honeycomb graph (degree 3) whether two nonconsecutive internal vertices $u_i, u_j$ adjacent in $\mathbb{H}$ can EVER share their third edge with a third internal vertex $u_k$!
  - Verify the exact detour factor reduction: if two internal spine vertices share their third edge, they cannot both take the detour ($x^2$), so their combined factor is at most $x^2 + 2x^3 = y^2 \cdot \frac{1+2x}{(1+x)^2}$ where $y = x + x^2$. Check whether *either* of them could use that shared edge as part of an endpoint run or an adjacent spine edge instead — could $D \le C + 4$ ever fail by 1 or 2 if endpoint vertices touch internal vertices? Prove the EXACT constant in $D \le C + \text{const}$!
  - Verify **contact counting before shortening** in §3: can a single contact pair $(u_i, u_j)$ EVER be double-counted along a spine (e.g. once from $u_i$ and once from $u_j$, or via symmetry reorientation)? Check whether the contact counter in `verify_saw_bounds.py` matches the exact mathematical definition of $D(\omega)$!
  - Verify the **bipartite color flip** $x \mapsto d - x$ for honeycomb distances in §3 and the symmetry group of the color-rooted honeycomb lattice (confirming vertex and edge transitivity and exact bijection of outgoing moves).
  - Verify the **Hölder moment inequality** ($r=12$), the exact integer dominance test $B[p(p+2q)]^r \le b(p+q)^{2r}$ AND the $c=2$ ceiling factor $\lceil b^2/B \rceil$ (verify that $\lceil b^2/B \rceil / B \ge a^{2r}$ — check the direction of rounding! Wait: if $b/B \ge a^r$, then $(b/B)^2 \ge a^{2r}$, and $\lceil b^2/B \rceil / B \ge (b/B)^2 \ge a^{2r}$ — verify every sign and inequality direction carefully!).
  - Verify the **exact honeycomb parafermionic upper bound derivation** (§5) and the exact integer bracket $739103626009/400000000000 < \sqrt{2+\sqrt{2}} < 9238795325113/5000000000000$ and $H/J = 18477590650226/10^{13} > \sqrt{2+\sqrt{2}}$.
  - Verify the final strict generating-function root test $[q(p+q)]^r H^{r-1} P < p^{2r} J^{r-1} Q$ and prove rigorously that it implies $\limsup_m (y^m Z_m)^{1/m} < 1$ and hence $\sum_n c_n(\text{Kagome}) x^n < \infty$ at $x = q/p$, proving $\mu(\text{Kagome}) \le p/q$.

### 3. Zero-Shared-Code Independent Verifier (From Scratch!)
Write your OWN completely independent, zero-shared-code pure-stdlib Python verifier (`independent_saw_recheck.py` in your writable output dir, zero floats, `int`/`Fraction` only, zero imports from the candidate scripts) that reads ONLY the raw binary/JSON files in `$SNAP/certificates/` (`bounds.json`, `*.keep`, `*.v`):
1. Independently reconstructs the exact lattice step tables, symmetry groups ($D_4, D_6, B_3$, honeycomb color-preserving symmetries), BFS state graphs, chord-subsequence legality checks, honeycomb distance table, and contact counts $c \in \{0,1,2\}$.
2. Independently checks EVERY ONE of the 5,016,989 integer Collatz–Wielandt row inequalities across all 5 systems (`square`, `cubic`, `triangular`, `honeycomb`, `kagome`), checking strict positivity of every vector entry, exact byte lengths, zero unused bytes, and exact integer residuals.
3. Also independently computes the **tightest exact rational upper bound** $\max_i (A v)_i / v_i$ (as exact `Fraction` or decimal ceiling) implied by each supplied certificate vector — checking whether the claimed bounds have strict positive slack and measuring how much tighter the exact same certificate is!
4. Independently verifies exact small-length SAW counts $c_n$ on $\mathbb{Z}^2, \mathbb{Z}^3, \mathbb{T}, \mathbb{H}$, and Kagome (by direct brute-force graph enumeration, not sharing a single line with the candidate code) and explicitly tests the **automaton upper bound on finite walk counts** $c_n \le (A^n \mathbf{1})_\varnothing$ for small $n$ AND verifies the Kagome contact-penalized generating-function bound directly against exact brute-force Kagome walk counts for $n \le 9$!
5. Run 3× R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH the candidate `verify_saw_bounds.py` and your `independent_saw_recheck.py`, confirming identical SHA-256 outputs and zero warnings/errors.

### 4. Candidate Verifier & Mutation Suite Code Audit
- Read EVERY line of `verify_saw_bounds.py` and `mutate_saw_bounds.py`.
- Check for hidden bugs, silent integer/encoding assumptions, missing boundary checks, tautological checks, or loopholes in `verify_saw_bounds.py` (e.g., could a crafted `.keep` or `.v` file slip past any check? Does `verify_saw_bounds.py` truly reject all illegal chords, duplicate vertices, non-adjacent jumps, non-positive entries, trailing bytes, JSON float/bool types, overflow beyond $k$?).
- Run `mutate_saw_bounds.py` and verify `161/161` killed, plus check if any realistic fault class is missing.

### 5. Independent Prior-Art & Record-Claim Check
- Scrutinize `PRIOR_ART_SAW_CONNECTIVE.md` and every published bound cited:
  - Simple Cubic $\mathbb{Z}^3$: Pönitz–Tittmann 2000 (`4.7387`), Clisby–Liang–Slade §7.2 correction of the invalid `4.7114` claim, any later published upper bounds (`Alm 2005`, etc.).
  - Triangular $\mathbb{T}$: Alm 2005 (`4.251419`), Pönitz–Tittmann, etc.
  - Kagome: Guttmann–Parviainen–Rechnitzer (`cond-mat/0410241`) + Duminil-Copin–Smirnov (`1007.0575`) $g(h) \approx 2.5674465$, plus any known later upper bounds.
  - Flag any gaps, imprecisions, or caveats needed in the novelty/priority framing (keeping Law-4 discipline strict: `N1` only if strictly below all verified rigorous upper bounds, never overclaiming `N2` without external confirmation).

### 6. Structured Verdict (`BLINDED_AUDIT_VERDICT.md`)
Write a thorough, crystal-clear `BLINDED_AUDIT_VERDICT.md` in your writable output dir containing:
- Explicit verdict: `PASS`, `PASS_WITH_MINOR_HARDENINGS`, or `FAIL` (with zero sugarcoating if you find ANY fatal mathematical or verification bug!).
- Itemized findings table (`F1`, `F2`, ...) classified by severity (`CRITICAL`, `MAJOR`, `MINOR`, `NOTE`).
- Full proof audit of every theorem/lemma in §§1–6 (especially Kagome internal-contact matching, $D \le C + 4$, contact non-double-counting, chord-shortcut visited-site invariant, symmetry tie-breaking, and Hölder rounding).
- Full numerical output and SHA-256 receipts from your zero-shared-code `independent_saw_recheck.py` (including tightest exact rational bounds and brute-force finite-$n$ checks) plus 3× R4 parity checks.
- Exact list of any hardenings recommended before public publication.
