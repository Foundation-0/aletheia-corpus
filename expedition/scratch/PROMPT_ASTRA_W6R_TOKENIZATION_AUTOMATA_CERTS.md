# Brand-New Public Repository Task: `Moissanite-Labs/tokenization-automata-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6r-tokenization-automata-certs`
(target GitHub repo: `Moissanite-Labs/tokenization-automata-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-integer/combinatorial (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **byte-level BPE tokenization, finite-state constrained decoding automata (DFA/FST), Kraft–McMillan prefix-code optimality, and exact subword boundary-splitting obstructions**:
1. **Exact Byte-Level BPE Merge-Rank Monoid & Round-Trip Bijection Certificates:**
   - Certify exact byte-level BPE encoding/decoding invariants on deterministic merge tables (rank-ordered pairwise merges $(a, b) \mapsto c$ over 256 base byte tokens + merged tokens):
     1. Exact round-trip lossless bijection $\operatorname{decode}(\operatorname{encode}(x)) = x$ for every byte sequence (including multi-byte UTF-8, NUL bytes, adversarial repeating runs, and arbitrary binary payloads!),
     2. Exact **canonical greedy merge-order uniqueness** (verifying that linear-time priority-queue / linked-list BPE agrees `100%` token-for-token with naive repeated-minimum-rank pairwise rewriting!),
     3. Exact **non-homomorphism / boundary-splitting obstruction witnesses**: explicit pairs $(u, v)$ certifying $\operatorname{encode}(u \cdot v) \neq \operatorname{encode}(u) \cdot \operatorname{encode}(v)$ (and exact prefix-token heal boundary certificates showing when token healing changes the valid continuation set!),
     4. Exact **unreachable / dead-merge token obstruction**: explicit merge-table witness where a lower-rank earlier merge consumes a constituent before a higher-rank rule can ever fire (`unreachable token` certificate!).
2. **Exact Constrained-Decoding DFA / Regular-Grammar Token-Mask Certificates:**
   - Certify exact DFA state-transition composition over multi-byte vocabulary tokens: for any DFA $M = (Q, \Sigma, \delta, q_0, F)$ (e.g., strict JSON number/string/object grammar, balanced bounded-depth identifiers, strict ISO-date / integer-arithmetic grammar) and vocabulary $V \subset \Sigma^+$, certify:
     1. Exact token-level transition lift $\hat{\delta}(q, t)$ and exact **live-state reachability** (backward BFS fixed-point certifying exact set $Q_{\mathrm{live}}$ of states that can reach $F$!),
     2. Exact **valid-token bitmask certificate** $\mathrm{Mask}(q) = \{ t \in V : \hat{\delta}(q, t) \in Q_{\mathrm{live}} \}$ proving BOTH **soundness** (zero rejected strings ever get unmasked when accepting) and **completeness** (zero valid continuations get falsely masked out!),
     3. Explicit **dead-state & multi-token lookahead obstruction witnesses** (a token whose individual bytes look locally valid at intermediate steps yet lands in a dead sink state, and a malformed counterfeit mask falsely admitting an invalid token!).
3. **Exact-$\mathbb{Q}$ Prefix-Code Kraft–McMillan Inequality, Entropy Floor & Compression-Ratio Certificates:**
   - Certify exact Kraft sum $\sum_i 2^{-\ell_i} \le 1$ over `fractions.Fraction` for Huffman/prefix codebooks, exact **non-prefix-free ambiguity obstruction** (explicit string with two distinct decodings under a non-uniquely-decodable codebook!), and exact rational bits-per-byte compression ratios across structured vs random byte corpora.
4. **Bit-Exact C11/SIMD Byte-Class Scanner, Pair-Rank Match & Token-Mask Bitset Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) byte-level BPE merge-encoder + DFA state-transition & vocabulary-mask bitwise-AND logit-filter kernel (`uint64_t` bitmasks with `AVX2` / `AVX-512F` vectorized byte-pair screening & bitmask application) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact token-ID & mask-bit equality** across every supported ISA path and the independent Python `int` oracle across diverse byte streams and vocabulary sizes (including non-SIMD-multiple lengths), and benchmark throughput (`MB/s` / `Mtokens/s`, speedup vs Python & scalar C11) plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction` — zero external tokenizer libraries required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (non-associative BPE boundary split, unreachable BPE merge rule, cyclic/invalid merge graph, DFA dead-state mask forgery, Kraft-violating codebook $\sum 2^{-\ell_i} > 1$, ambiguous non-prefix code).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, BPE/DFA-mask/Kraft/obstruction highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6R_TOKENIZATION_AUTOMATA_CERTS_DEC11.md`
