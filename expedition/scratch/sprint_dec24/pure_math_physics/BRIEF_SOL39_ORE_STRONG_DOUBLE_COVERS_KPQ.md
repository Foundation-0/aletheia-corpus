# Package Verified Bundle: Complete Classification of Strong Chromatic Index for All Double Covers of Complete Bipartite Graphs

## Authoritative Inputs (Read In Full First!)
1. Primary proof (§6, lines 103–112):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/PROOFS.md`
2. Supporting exact verifier code in the same folder:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra93_fallback_batch3/core.py`
   (Also inspect `play2_open_frontier/opus56_n2_frontier` if present ONLY to verify exact definitions/conventions for double covers of $K_{p,q}$, sign matrix $S \in \mathbb{F}_2^{p \times q}$, and strong chromatic index $\chi'_s$ — DO NOT copy any internal IDs, repo names, model names, or private notes into the public bundle!)
3. Mandatory external writing skill (READ BEFORE writing `README.md` or `MANUSCRIPT.md`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate script: `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py`

## Target Directory & Exact 9 Public Files
Write a completely self-contained, public-ready study bundle in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ore_strong_double_covers_kpq_classification/`

Containing EXACTLY these 9 files (zero extra files, zero `__pycache__`, zero `.pyc`):
1. `README.md`
2. `MANUSCRIPT.md`
3. `verify_ore_double_covers.py`
4. `independent_oracle.py`
5. `mutate_ore_double_covers.py`
6. `verify_bundle.py`
7. `CERTIFICATES.json`
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt`

## Mathematical Content to Prove & Independently Verify (100% Exact `int` / `fractions.Fraction`, Zero Floats!)
1. **Honest Attribution and Scope (MANDATORY):**
   - Explicitly credit classical foundations: Fouquet–Jolivet (1983) and Erdős–Nešetřil (1985/1988) on strong edge-colouring and strong chromatic index $\chi'_s(G)$, Faudree–Gyarfas–Schelp–Tuza (1990) on strong chromatic index of bipartite graphs ($\chi'_s(K_{p,q}) = pq$, Brualdi–Quinn / Mahdian bipartite conjecture $\chi'_s(G) \le \Delta_A \Delta_B$), and standard signed-graph / 2-lift (double-cover) switching equivalence (Zaslavsky 1982).
   - Explicitly state the exact scope proved and verified here, with ZERO repo/org names or internal IDs in public prose (`README.md` and `MANUSCRIPT.md`).
2. **Exact Classification Theorem for ALL 2-Lifts (Double Covers) of $K_{p,q}$:**
   - Let $p, q \ge 1$ and let $G(S)$ be the 2-lift (double cover) of the complete bipartite graph $K_{p,q}$ determined by a sign matrix $S \in \mathbb{F}_2^{p \times q}$: vertex set $(A \times \mathbb{F}_2) \cup (B \times \mathbb{F}_2)$ where $|A|=p, |B|=q$, and for each $(i, j) \in A \times B$ and sheet bit $\sigma \in \mathbb{F}_2$, there is an edge between $(i, \sigma)$ and $(j, \sigma \oplus S_{ij})$ (total $2pq$ edges, max degrees $\Delta_A = q, \Delta_B = p$, so $\chi'_s(G(S)) \le pq$ — prove this upper bound too or check whether $\chi'_s(G(S)) \le pq$ holds universally for every 2-lift of $K_{p,q}$! Wait: CHECK carefully! In any 2-lift of $K_{p,q}$, the two lifts of any base edge $(i, j)$ form a matching of size 2 — are they at distance 1 from each other? NO, they are disjoint, AND can they share a connecting edge? YES, if there exists $(i', j')$ forming an even/odd $C_4$! Wait: in $K_{p,q}$, two lifted edges $\{(i,0),(j,S_{ij})\}$ and $\{(i,1),(j,1\oplus S_{ij})\}$ are connected by an edge iff there is NO switching — wait: $(i,0)$ is adjacent to $(j, S_{ij})$, and $(j, 1\oplus S_{ij})$ is adjacent to $(i, 1)$; is $(i,0)$ adjacent to $(j, 1\oplus S_{ij})$? NO! Because $K_{p,q}$ is a simple graph, $(i,0)$ has ONLY ONE neighbour over $j$, namely $(j, S_{ij})$! So the two lifts of $(i, j)$ are ALWAYS at distance $\ge 2$ in the line graph — i.e., ALWAYS an induced matching of size 2 in $G(S)$! Giving EVERY edge colour $(i, j) \in A \times B$ ALWAYS yields a valid strong $pq$-edge-colouring of $G(S)$!! VERIFY THIS EXPLICITLY AND PROVE IT!).
   - **Main Classification Theorem (`PROOFS.md` §6):**
     For EVERY $p, q \ge 1$ and EVERY sign matrix $S \in \mathbb{F}_2^{p \times q}$, let $\bar{S}$ be the switching-normalized sign matrix (or equivalently check $\operatorname{rank}_2$ over $\mathbb{F}_2$ AFTER vertex-sheet switching! WAIT — CHECK CAREFULLY!! Switching row $i$ flips all entries in row $i$, i.e. adds $e_i \mathbf{1}^\top$, and switching column $j$ adds $\mathbf{1} e_j^\top$! Does $\operatorname{rank}_2(S)$ mean the rank of the switching-normalized matrix $S'$ with first row and first column zero — i.e. the cycle-space / 2x2-submatrix twist invariant $S_{i_1 j_1} \oplus S_{i_1 j_2} \oplus S_{i_2 j_1} \oplus S_{i_2 j_2}$?! READ `PROOFS.md` §6 AND `core.py` VERY CAREFULLY ON THIS EXACT POINT!!):
     - Wait: look at `PROOFS.md` §6: *"Rank zero gives two disjoint copies. Rank one gives precisely... Indeed $S = u v^\top$ in rank one, with both bit types present on each side. Merging vertices of the same type and sheet leaves the 8-cycle..."* — YES!! Under switching, you can ALWAYS switch row 0 and col 0 to zero (Wait: switching can change rank by at most 1! If $S = u v^\top$ has rank 1, switching rows with $u_i = 1$ makes ALL entries where $v_j=1$ become 0 and where $v_j=0$ become 1, STILL rank 1! Switching NEVER changes whether all $2\times 2$ minors / 4-cycles are balanced? Wait: for $S = u v^\top$, the $2\times 2$ parity sum $S_{i_1 j_1} \oplus S_{i_1 j_2} \oplus S_{i_2 j_1} \oplus S_{i_2 j_2} = (u_{i_1}\oplus u_{i_2})(v_{j_1}\oplus v_{j_2})$, which is NONZERO whenever $u_{i_1}\ne u_{i_2}$ and $v_{j_1}\ne v_{j_2}$!! SO READ `PROOFS.md` §6 AND `core.py` IN FULL — DO NOT GUESS! Verify the exact switching-invariant definition of the matrix $S$ (anchored with row 0 = 0, col 0 = 0, or raw $S$ modulo switching — prove the exact invariant characterization!).
   - Prove BOTH directions of the complete classification cleanly in `MANUSCRIPT.md`:
     1. **Trivial upper bound:** Every double cover $G(S)$ of $K_{p,q}$ satisfies $\chi'_s(G(S)) \le pq$ (via the lift-pair colouring assigning colour $(i,j)$ to both lifts of base edge $(i,j)$).
     2. **Exact $\chi'_s(G(S)) = pq$ iff (anchored/switching-invariant) $\operatorname{rank}_2 \le 1$:**
        - **Rank 0 (balanced cover):** $G(S) \cong K_{p,q} \sqcup K_{p,q}$ has two disjoint $K_{p,q}$ components, hence $\chi'_s = pq$ (since every two edges in one copy of $K_{p,q}$ are within distance 1 in $L(K_{p,q})$, max induced matching size is 2, $2pq / 2 = pq$).
        - **Rank 1 (exact 8-cycle blow-up):** Under switching, $S$ takes the rank-1 block form $u v^\top$ with both $0$ and $1$ present on each side; merging vertices of identical type and sheet projects $G(S)$ onto the 8-cycle $C_8$ (prove carefully that any induced matching of size $\ge 3$ in $G(S)$ cannot exist because in $C_8$ — or in the blow-up of $C_8$! Check exact max induced matching size of the blow-up of $C_8$: $C_8$ has $8$ edges and maximum induced matching size $2$!! Because picking 3 disjoint edges on an 8-cycle leaves only 2 vertices unused, so at least two of the 3 edges MUST be connected by one of the remaining edges! Prove this cleanly in `MANUSCRIPT.md`, giving $\alpha'(G(S)^2) = 2 \implies \chi'_s(G(S)) \ge 2pq / 2 = pq$, hence $= pq$ EXACTLY!).
        - **Rank $\ge 2$ ($\chi'_s(G(S)) \le pq - 1$):** Whenever the switching-normalized sign matrix has $\mathbb{F}_2$-rank $\ge 2$, prove that $S$ contains an explicit $3 \times 3$ (or minimal) rank-2 witness pattern yielding an **induced matching of size 3** (diagonal triple!) PLUS a constructive $(pq - 1)$-strong-edge-colouring using those 3 edges in one colour class and keeping the remaining $pq - 2$ pairs properly coloured (Check the EXACT constructive colouring in `PROOFS.md` §6 and `core.py`! Wait: can you colour a rank-2 cover with $pq - 1$ colours by merging 3 base edges into 2 colours? YES! 6 lifted edges of 3 base edges partition into TWO induced matchings of size 3, reducing 3 colours to 2 colours — saving 1 colour!!).
     3. **Multi-colour Saving Theorem (`Next strike` in `PROOFS.md` §6):** Prove AND verify that packing $k$ **edge-disjoint** witnessed rank-2 diagonal triples in the base $K_{p,q}$ saves at least $k$ colours simultaneously: $\chi'_s(G(S)) \le pq - k$, because each disjoint triple splits its 6 lifted edges into 2 induced matchings of size 3 using its own dedicated 2-colour palette without interfering with any other base edge!
   - **Exhaustive Exact Verification Across Families & Witnesses:**
     - Exhaustively verify ALL switching-normalized matrices $S \in \mathbb{F}_2^{(p-1)\times(q-1)}$ for all small $(p, q)$ (e.g. $(2,2)$, $(2,3)$, $(3,3)$, $(3,4)$, $(4,4)$ up to full $2^{(p-1)(q-1)}$ where feasible, e.g. $2^4 = 16$ for $3\times 3$, $2^6 = 64$ for $3\times 4$, $2^9 = 512$ for $4\times 4$ — that's only `512` matrices, instant in exact integer bitmasks!!).
     - For EVERY single matrix in those exhaustive spaces, verify:
       (a) exact $\mathbb{F}_2$ rank (both raw-anchored AND switching-invariance check across random/all gauge switchings!),
       (b) if rank $\le 1$: exact maximum induced matching size in $G(S)$ equals $2$ (computed exhaustively over all edge triples!), proving $\chi'_s(G(S)) = pq$ unconditionally!
       (c) if rank $\ge 2$: constructive explicit valid strong $(pq - 1)$-edge-colouring verified edge-by-edge (no two edges of the same colour share a vertex OR have an edge connecting their endpoints)!
     - Verify explicit larger $(p, q)$ witnesses (e.g. $p, q \in \{5, 6, 7, 8\}$) including multi-triple packings achieving $\chi'_s \le pq - k$ for $k = 2, 3, 4$ with explicitly verified strong $(pq - k)$-edge-colourings!

## Hardened Verification Engineering (Pre-Bake ALL 5 Rules + ALL Opus Audit Lessons!)
1. **Zero-Shared-Code Independent Oracle (`independent_oracle.py`):**
   - Define "primary verifier" and "independent oracle" clearly on first use in `README.md` and `MANUSCRIPT.md`.
   - Primary engine (`verify_ore_double_covers.py`): uses $\mathbb{F}_2$ row-reduction rank on normalized $S$, algebraic blow-up / $C_8$ projection, and constructive diagonal-triple 2-colouring.
   - Independent oracle (`independent_oracle.py`): builds the full explicit $2(p+q)$-vertex, $2pq$-edge graph $G(S)$ directly from adjacency lists, constructs the explicit square of the line graph $L(G(S))^2$, directly verifies independent-set / strong-colouring validity on ALL pairs of same-colour edges, computes exact maximum induced matching size $\alpha_{\text{ind}}(G(S))$ independently via clique/independent-set check on $L(G(S))^2$, and verifies $\mathbb{F}_2$ rank via independent nullspace/subdeterminant enumeration!
2. **Paired Source-Logic Mutations + Dynamic Crash Accounting (`mutate_ore_double_covers.py`):**
   - At least 14 strictly paired semantic mutations (28+ total), where EVERY `(primary, oracle)` pair injects the EXACT SAME conceptual mathematical fault in both engines, ALL rejected by live mathematical checks in pure-math mode (separate from certificate-tamper refusals!).
   - Certificate-tamper suite: 14+ altered certificates rejected by BOTH engines (`UTF-8` strict, no BOM discrepancy).
   - Dynamic crash controls: ALL 6+ exception classes (`OSError`, `ValueError`, `TypeError`, `KeyError`, `IndexError`, `RuntimeError`, and `SyntaxError` via runtime `raise SyntaxError("control")` inside the math function!) at BOTH math stage AND certificate stage across BOTH engines (24+ crash controls!), confirming `crash_as_kill == 0` AND verifying via a live self-check that scoring a crash as a kill reports `crash_as_kill > 0` and fails!
3. **Self-Contained Hardened `verify_bundle.py` (Zero Known Audit Pitfalls!):**
   - **NO `ast.Pow` or `pow`** anywhere in bundle Python code (use integer bit shifts `1 << k`!).
   - **Only `from fractions import Fraction`** if needed (ban `import fractions`!).
   - **Ban float parsing in `json.loads`** (`parse_float=reject_float` enforced in AST scanner + live negative control!).
   - **Ban `truediv`, `float`, `complex`, `round`, `Decimal`, `eval`, `exec`, `getattr`, `__import__`, float-producing `os.stat` attrs**, with live negative controls for EVERY closed bypass!
   - **NO private/internal label deny-list in public `verify_bundle.py`** (only generic hygiene: reject host user-home paths and control-byte corruption!).
   - Pure-path `TMPDIR`/`TEMP`/`TMP` containment guard NEVER creating any file inside `--root`, with a live negative control verifying zero files created.
   - Unresolved-component `os.lstat` walk on root, ancestors, and all bundle files independently in ALL 4 entrypoints.
   - Clean distinct exit codes/labels (`10` `MATH-REJECT`, `11` `CERT-REJECT`, `12` `GUARD-REJECT`, `13` `TIMEOUT`), generous timeouts (`60s` child / `300s` outer) with kill/reap on timeout, real `-O` parity checked inside `verify_bundle.py`, binary CRLF + digest-mismatch + malformed-line manifest controls, and ZERO hardcoded constant receipt metrics!
4. **3-Mode Parity, RO Copy, `apros`, Hygiene:**
   - Exact 9 files, `PYCACHE=0`, zero `/home/` paths, zero internal IDs, zero repo/org names, zero model/vendor/CLI names.
   - `verify_apros_gate.py --dupes --strict` == `0` failures and `0` warnings on BOTH `README.md` and `MANUSCRIPT.md`.
   - 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bundle.py --root . --check` AFTER final reseal: exit `0`, empty stderr, byte-identical stdout, fast runtime (target `< 15s`!).
   - Fresh `0444/0555` RO copy in `/dev/shm/ro_test_ore_double_covers` matching exact stdout SHA-256 and empty stderr, then cleaned up (`chmod -R u+w` then `rm -rf`).
   - Write concise `<= 22`-line receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/ORE_DOUBLE_COVERS_PKG_RECEIPT.md`
