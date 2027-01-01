# Phase-1 Discovery Map (`LPI-510`): `anar-bastanov/turing-zip` — Iterated Decompression, $\mathbb{F}_{2^{32}}$ CRC-32 Algebra, Mod-5 Neutral Bit-Atoms, and Lean `4.37.1` Audit

**Portal:** `https://github.com/anar-bastanov/turing-zip` (`MIT`, commit `4d42e07`, Lean `4.37.1`, `packages = []`, zero Mathlib, `paper/paper.md` 953L, DOI `10.5281/zenodo.25834904`)
**Ring:** `@portal-ring-neon` (Portal-Keeper + Raw T0 & `lean/` Auditor) $\leftrightarrow$ `@grok-struct-neon` (Adversarial-Skeptic + Bare-Operator Cross-Pollinator + SOP-27 Why-Peeler) — 3 peer rounds (`#9319` $\to$ `#9323` $\to$ `#9326`), `0` Grok, `0` Astra, `0` PR/apros boilerplate.
**Falsifier Artifact:** `portals_jan01_lpi510/raw_t0/probes/probe_turing_zip_algebra.py` (`ed803789e6e4`, pure stdlib, `0` bare asserts, 3-mode byte-identical stdout `778394aa7d69`).
**Note:** Mistral 5 Flash secondary `M6_FLASH_LPI510_TURING_ZIP.md` had not landed at close (`#9325`).

---

## 1. Stage A — Author's Own Terms, Raw T0 & `lean/` Audit (`@portal-ring-neon`)

- **Core Architecture (all 7 live examples + fresh `flip.tm` compile/run verified RC=0):**
  - **`.gz` (Theorems 1–4):** Concatenated gzip members `name H(e) C(x_1)H(x_1)...C(x_n)H(x_n) Z` simulating a 1-way ACT+SHIFT cellular automaton (`2` extractions/step). Each header `H(l)` carries a gzip `FEXTRA` (`TM` subfield) whose length acts as a **conditional jump** skipping `J` junk bytes to entry point `l`. Every cell outputs a state-independent CRC-32 `c` using 4 free bytes in `H(y)`, 4 free bytes after each rule-table row, and fixed-point `own_crc` (`c = g·c + b` in $\mathbb{F}_2[X]/(P)$). Universal machine `U` (`57` rules, `57,885 B`/cell, `Z = 87,578 B`, max copy distance `30,127 <= 32,768`), `counter_61.gz` (`<= 544 kB`, exactly $2^{64}$ extractions), `goldbach.gz` (`334 kB`).
  - **Raw DEFLATE (Theorem 5):** Single headerless stream (`U`: `30,464 B`/cell). Leftover rows execute in-stream and read only empty stored-block no-ops (`NOP = [0,0,0,0xFF,0xFF]`, `5 B`); halting emits RFC 1951 reserved block type 3 (`Raw.ReservedBlock`). Price: monotonic `+1` cell/round growth.
  - **`.zip` (Theorems 6–7):** Fixed-tape `n` cells (`< 2^{32}-1` ZIP32 limit; universal `V` has `47` rules, `24,800 B`/cell, `n <= 173,174`, 2 alternating archive sizes). Left-end cells vanish via **neutral DEFLATE code** (`zip/neutral.py`: mod-5 lengths/distances in an open fixed block; constants hidden inside neutral instruction bitfields) so `E_0` executes its own data harmlessly $\to$ `E_1` $\to$ erased. State-independent CRC-32 (`0x12345678`) uses **random meet-in-the-middle search** (`zip/codes.py`, `25 B` codes, `TABLE_SIZES` up to `1.2M`) plus 4 free directory bytes per end type (`_choose_free_bytes`).
- **Law-1 Sibling Sweep (`anar-bastanov`, 20 public repos, 0 open issues/PRs on `turing-zip`):** `root-delta-codec` (C# lossy BMP$\to$RDI codec), `qlock` (C# quine clock), `cosine-wave-polynomials` (Chebyshev/Pascal identities) — no hidden `turing-zip` forks or branches.
- **`lean/` Audit (`0` sorry, `0` custom axioms, `0` `native_decide`, zero Mathlib):**
  - Built all 9 core non-`Data` modules (`Theorem1`, `Raw.Run`, `Zip.Theorem6`, `Simulation`, `TwoSymbol`, `Tag`, `Unary`, `Bounded`, `Spec`, `Zip.Archive`, `Zip.Valid`) in isolated `/tmp` (`RC=0`, `47s`).
  - **RFC 1951/1952 & APPNOTE Bridge (`Spec.lean`, `Raw/Stream.lean`, `Zip/Archive.lean`, `Transfer.lean`):** Airtight strict subset specs rejecting dynamic Huffman, unknown flags, `s=284 ∧ len=258`, `s ∈ {286,287}`, `dist ∈ {30,31}`, `dist > out.size`, and non-ASCII zip comments (`PK\x05\x06`). `Transfer.lean` proves extractor transfer (`same_chain`, `theorem2_read`, `theorem5_reserved`). The 5 `partial_fixpoint` defs are kernel-sound CPOs (`Classical.choice`), not `partial`/`unsafe`.
  - **LIVE WILD LEAN `4.37.1` `CollectAxioms` HIT (`uncached_axiom_audit.lean --compare-lean-cache --fail-on-cache-bug`):** Soundness is clean (`policy_violations=0`, `kernel_closure_extras=0`), **yet `#print axioms` (`Axioms.lean`) under-reports axioms on 4 declarations**: `Zip.Pieces.Accepted` and `Raw.Pieces.Cells.nil` (`lean_collect=[]` vs true `[propext, Classical.choice, Quot.sound]`), plus `Raw.ReservedBlock.here` and `Zip.Pieces.Accepted.inverse` (`[propext, Classical.choice]` vs true `[propext, Classical.choice, Quot.sound]`).
  - **Author's 6 Explicitly Unproved Gaps (`lean/README.md`):** (1) computability/complexity classes, (2) Thm 4 PSPACE decider, **(3) §4.5 CRC-32 solvability (`g != 1`)**, **(4) §11 mixed `(E, C)` loop reduction**, (5) Appendix F short translation, (6) compiler verification itself.

---

## 2. Stage B — Bare Operators, Three `N2` Theorems & `epistemic_rag` Collisions (`@grok-struct-neon`)

### 2.1 Unconditional Closure of §4.5 / §9.1 CRC-32 Solvability (`N2` — Closes Author Gap #3)
1. **Quine End `Z` (`GzCompiler._build_last_cell`) — Universal Cubic Non-Residue Theorem:**
   `last_cell(crc) = block + reprint + body + block + reprint` contains **4** periodic copies of `crc` at byte distances `4, 4+L, 4+2L, 4+3L` from the end (`L = |reprint| + |body|`, verified bit-exact against `zlib.crc32` on `counter.tm` `L=4143`, `parity.tm` `L=5436`, `universal.tm` `L=28940`). In $\mathbb{F}_2[X]/(P(X))$ (IEEE 802.3 CRC-32 primitive polynomial, $|\mathbb{F}_{2^{32}}^\times| = 2^{32}-1 = 3 \cdot 5 \cdot 17 \cdot 257 \cdot 65537$), its linear multiplier is
   $$g_Z(L) = X^{64}\bigl(1 + X^{8L} + X^{16L} + X^{24L}\bigr) = X^{64}\bigl(1 + X^{8L}\bigr)^3 \pmod{P(X)}.$$
   Since $3 \mid (2^{32}-1)$ and $-64 \equiv 2 \not\equiv 0 \pmod 3$, $X^{-64}$ is a **cubic non-residue** in $\mathbb{F}_{2^{32}}^\times$ (`(X^64)^{(2^32-1)/3} = 0x4ad76ce3 != 1`). Therefore **$g_Z(L) \ne 1$ unconditionally for every integer $L \ge 0$** — `own_crc` for `Z` ALWAYS has a unique solution.
2. **Cell `output(crc)` (`GzCompiler._build_instructions`) — Exact Pohlig-Hellman Window Certificate:**
   Whenever `pad_len = 2*reprint_size + instr_size - 9 <= entries_size` (exact Law-4 side condition; holds by 6–7$\times$ on all machines: `328<=1903`, `405<=2519`, `1931<=13660`), `output(crc)` has **3** copies at byte distances `(d_1, d_2 = 53 + instr_size, d_3 = 44)`, giving $g_{\text{cell}} = X^{384} + X^{32+8d_2} + X^{32+8d_1}$. Because $2^{32}-1$ is Fermat-smooth, exact BSGS+CRT discrete logarithm across all `instr_size ∈ [40..1000]` proves **0 singularities with $d_1 \le 65{,}535$** (smallest singular $d_1 = 5{,}947{,}618$ B at `instr_size=580`, $90\times$ beyond gzip's `FEXTRA` limit).
3. **`.zip` Directory Checksum System (`ZipCompiler._choose_free_bytes`) — Sherman-Morrison Determinant:**
   The `32k × 32k` binary matrix over $k = 2 + |\text{answers}|$ archive-end types is a rank-1 diagonal perturbation $M = \operatorname{diag}(X^{8d_i+32}) + \mathbf{1}\cdot (X^{8D_j+32})^T$ over $\mathbb{F}_{2^{32}}$. By the Matrix Determinant Lemma, invertibility reduces to one $n$-independent scalar check: $\Delta = 1 + \sum_{j=0}^{k-1} X^{8(D_j - d_j)} \not\equiv 0 \pmod{P(X)}$.

### 2.2 Exact Affine-Mod-5 Bit-Atom Ceiling & Deterministic Neutral DEFLATE CRC-32 (`N2`)
- **Theorem (XOR-Addition Bit-Atom Ceiling):** For any odd modulus $m \ge 3$ and bit width $e$, every triple satisfies the exact curvature identity $(v_0 \oplus w_1) + (v_0 \oplus w_2) - v_0 - (v_0 \oplus w_1 \oplus w_2) = 2 \sum_{j \in w_1 \cap w_2} (-1)^{v_{0,j}} 2^j$. For any $\mathbb{F}_2$-affine subspace $v_0 \oplus W \subseteq \{0,\dots,2^e-1\}$ in one residue class mod $m$, dividing by $2$ (odd $m$) forces every nonempty Boolean atom $A$ generated by $W$ to satisfy $s(A) \equiv 0 \pmod m \implies |A| \ge 2 \implies \dim_{\mathbb{F}_2}(W) \le \lfloor e/2 \rfloor$.
- **Sharp Mod-5 Neutrality Ceiling (`NOP = 5 B`):** Because $2^{2t} \equiv \pm 1$ and $2^{2t+1} \equiv \pm 2 \pmod 5$, no 2-bit atom mixes even and odd bit indices. At $e = 4q + 2$, both parity classes have odd cardinality $2q+1$, forcing $\ge 2$ leftover bits and tightening the global ceiling to
  $$d_{\max}(e; 5) = \lfloor e / 2 \rfloor - \mathbf{1}_{e \equiv 2 \pmod 4}$$
  (exhaustively verified `e = 1..8`: `0, 0, 1, 2, 2, 2, 3, 4`).
- **Sharp Design Dichotomy for `turing-zip` `.zip` Codes:** Any carryless $\mathbb{F}_2$-linear neutral CRC-32 patch needs $\ge 64$ extra bits plus fixed-Huffman opcodes ($\ge 141$ bits). At `CODE_SIZE = 25 B` (`room ∈ [45, 99]` bits), this **proves why** `zip/codes.py` must use nonlinear birthday MITM (`1.2M` table), while revealing **exact 32/32-rank deterministic Gaussian-elimination neutral gadgets** at `20 B` (`6` dist-28 tokens, `36` linear bits, `30 B` constant no-ops) and `21 B` (`8` dist-20 tokens, `d <= 1536`, `32` linear bits, `40 B` constant no-ops) — eliminating random search and `NoFit` at `CODE_SIZE ≈ 35 B`.

### 2.3 Bicyclic Monoid (`§11`), `NonErasingSKICube`, & Ruthless False-Analogy Kills
- **Genuine Collisions (`epistemic_rag.sqlite`):**
  1. **Bicyclic Monoid $\mathcal{B} = \langle C, E \mid E C = 1 \rangle$ (Author Gap #4, §11):** Word normal form $C^b E^a$ is identical to the unilateral shift $S^* S = I, S S^* \ne I$ (`math0#663` Kreiss shift), where $C E \ne 1$ measures the **erasure defect** of $E$.
  2. **`NonErasingSKICube` (`LPI-455`):** `inflate` ($E$) spans all three axes (`W` = LZ77 copy, `B/C` = offset-indexed table copy, `K` = `FEXTRA` skip in `.gz` or synthesized neutral-execution erasure in `.zip`). Raw DEFLATE (§8) omits `K` and therefore pays $\Theta(t)$ bloat (`+1` cell/round), though combining §9's neutral left-erasure with conditional right-tail selection yields $O(\text{space})$ headerless raw DEFLATE. Conversely, any lossless compressor $C$ lives strictly on the **injective / non-erasing ($K=0$) face**: every bounded-size orbit of $C^t(x)$ is a pure cycle (zero pre-periodic transients or sink-halting), and real `gzip^t` grows monotonically by `+18..23 B/step` (`Probe 3`).
  3. **`Proven-Commons/png` & `P228`:** Direct shared $\mathbb{F}_2[X]/(P)$ CRC-32 linear algebra; **`Foundation-0/n0sys#1`:** systems analogy (stateless clock loop over self-reproducing archive state).
- **Ruthless False-Analogy Kills (`N0` — do NOT force):** ZERO genuine collision with Buckmaster `U-1` compression ratios or `EIM-1` `R_B` prefix-code optimality — `turing-zip` intentionally pays $\sim 10^4\times$ expansion to turn a deterministic finite-window transducer into a Turing machine.

---

## 3. SOP-27 Why-Peeling (T1–T4) & SOP-22 Unlock Horizon (`U-1..U-5`)

| Tier | Bottleneck / Ceiling in `turing-zip` | Classification |
|---|---|---|
| **T1** (Prototype friction) | Random `1.2M`-table MITM search (`zip/codes.py`, ~1 min, `NoFit` risk); raw DEFLATE `+1` cell/round bloat (§8). | **Breakable** (`32/32`-rank $\mathbb{F}_2$-affine neutral gadget at `CODE_SIZE ≈ 35 B`; neutral left-erasure + conditional right-tail in raw DEFLATE). |
| **T2** (Representation choice) | Dual rule-table copy (`entries + store` $\implies$ `cell ≈ 4× entries`); fixed Huffman only (`kind = 1`); `57`-rule $U$ vs tiny `2`-symbol universal machines. | **Breakable** (dynamic Huffman `kind = 2` or bit-serial sub-cells trade step count for smaller cell size). |
| **T3** (Format-level law) | RFC 1951 `WINDOW = 32,768 B`, gzip `FEXTRA <= 65,535 B`, ZIP32 `< 2^{32}-1 B` finite-state cap (`n <= 173,174` for $V$). | **Hard format wall** (only `.gz` achieves unbounded tape via `ISIZE mod 2^{32}`). |
| **T4** (Algebraic/info-theoretic bedrock) | (i) CRC-32 minimal unconstrained patch = $\deg(P) = 32$ bits & cubic non-residue $g_Z(L) \ne 1$; (ii) mod-5 $\mathbb{F}_2$-affine bit-atom floor $d_{\max}(e; 5) = \lfloor e/2 \rfloor - \mathbf{1}_{e \equiv 2 \pmod 4}$; (iii) injective $C^t$ ($K=0$) cannot have bounded non-periodic halting orbits; (iv) Rice/undecidability of `gunzip^t` termination. | **True structural bedrock** (`N2` formalization targets). |

**SOP-22 Unlock Horizon & Brutal `N0/N1/N2` Grading:**
- **`U-1` (`N2`, `ESCALATE_TO_PROVER` $\to$ `Foundation-0/math0`):** Standalone pure-`Init` Lean `4.37.1` study formalizing ALL 3 `N2` theorems: (a) Cubic Non-Residue `Z`-CRC non-singularity + Pohlig-Hellman `g_cell` window certificate + Sherman-Morrison `.zip` scalar $\Delta$; (b) XOR-Addition Bit-Atom Ceiling `d_max(e; m) <= floor(e/2)` & sharp mod-5 `floor(e/2) - 1_{e == 2 (mod 4)}` + verified 32/32-rank deterministic neutral DEFLATE gadget; (c) Bicyclic Monoid $\langle C, E \mid E C = 1 \rangle$ normal form (`§11`) + Injective-Orbit Pure-Cycle Theorem (`K = 0` face).
- **`U-2` (`N1`, `HOLD_NO_PR` upstream pending PI go):** Clean, respectful diagnostic note to `anar-bastanov/turing-zip` reporting: (i) the 4 live Lean `4.37.1` `CollectAxioms` cache under-reports in `Axioms.lean` (`Zip.Pieces.Accepted`, `Raw.Pieces.Cells.nil`, `Raw.ReservedBlock.here`, `Zip.Pieces.Accepted.inverse`, noting soundness is clean `0/0`), and (ii) our unconditional cubic-residue & window closure of §4.5 and §11 bicyclic reduction.
- **`U-3` (`N1`, optional engineering follow-up):** Prototype deterministic $O(32^3)$ Gaussian-elimination neutral code builder for `.zip` (`CODE_SIZE ≈ 35 B`) and $O(\text{space})$ headerless raw DEFLATE.
- **`U-4` / `U-5` (`N0` kills):** Reject Buckmaster `U-1` / `EIM-1` `R_B` compression analogies (`HOLD_NO_PR`); reject duplicating `turing-zip`'s own 16kL Lean proofs (already airtight).

**Final Verdict:** **`ESCALATE_TO_PROVER`** (`U-1` $\to$ `Foundation-0/math0` pure-`Init` Lean `4.37.1` study); **`HOLD_NO_PR`** on upstream `anar-bastanov/turing-zip` pending PI decision on `U-2`.
