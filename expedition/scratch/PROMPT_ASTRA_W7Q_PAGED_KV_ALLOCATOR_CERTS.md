# Brand-New Public Repository Task: `Moissanite-Labs/paged-kv-allocator-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7q-paged-kv-allocator-certs`
(target GitHub repo: `Moissanite-Labs/paged-kv-allocator-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-integer/rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **PagedAttention Block-Table Memory Allocation, Prefix-Caching Reference-Count Conservation, Copy-on-Write (CoW) Isolation, Radix-Tree Prefix Deduplication & Memory-Safety Obstructions**:

1. **Exact-$\mathbb{Z}/\mathbb{Q}$ PagedAttention Logical-to-Physical Block-Table Bijection & Attention Equivalence Certificates:**
   - Certify exact equivalence between contiguous logical KV caches ($K[0..L-1], V[0..L-1]$) and non-contiguous physical paged caches indexed through page tables $P_r[b] \in \{0..M-1\}$ (block size $B \in \{4, 8, 16, 32\}$): every logical token position $t = b B + o$ maps to physical slot $(P_r[b], o)$ producing **zero rational residual** on exact multi-head dot-product attention outputs across multi-request batches!
   - Certify exact **Internal Fragmentation Upper Bound**: total wasted slots across $R$ active sequences is strictly bounded by $\sum_{r=1}^R (B - 1) = R(B - 1)$ (strictly `< 1` block per sequence!), contrasted against worst-case contiguous pre-allocation reservation waste!
2. **Exact-$\mathbb{Z}$ Prefix-Sharing Reference-Count Conservation, Copy-on-Write (CoW) & Eviction Safety Certificates:**
   - Model the complete physical block pool (`M` blocks) as a formally verified state machine with operations `ALLOC`, `SHARE_PREFIX`, `FORK_BEAM`, `APPEND_COW`, `FREE_SEQ`, `EVICT_LRU_ZERO_REF`.
   - Certify across multi-step multi-tenant request traces:
     1. **Exact Conservation Law:** $|\text{FreePool}| + |\text{AllocatedPool}| = M$ at every single transition (`0` leaked blocks, `0` double-freed blocks!).
     2. **Exact Reference-Count Invariant:** $\text{refcount}[p] \equiv |\{(r, b) : P_r[b] = p\}|$ identically for every physical block $p$ at every step!
     3. **Exact Copy-on-Write Isolation:** when sequence $r_1$ mutates a shared tail block ($\text{refcount}[p] \ge 2$), CoW allocates a fresh physical block $p'$, copies exact bytes, decrements $\text{refcount}[p]$ by 1, and leaves sibling sequence $r_2$'s prefix bytes **bit-identically untouched**!
3. **Obstruction & Concurrency/Memory-Safety Failure Witnesses:**
   - Construct explicit adversarial failure witnesses: (a) **Missing CoW Cross-Tenant KV Corruption** (mutating a shared block with $\text{refcount} = 2$ in-place silently corrupts another user's KV prefix and flips attention output!), (b) **Premature Eviction / Use-After-Free Obstruction** (evicting a block with $\text{refcount} > 0$), (c) **Block-Leak / Double-Free Conservation Violation** ($|\text{Free}| + |\text{Used}| \neq M$), and (d) **Prefix Hash-Collision Without Full-Token-Chain Verification Obstruction** (demonstrating two distinct token prefixes mapping to the same truncated tag, showing why exact token-chain or collision-free prefix-trie matching is required!).
4. **Bit-Exact C11/SIMD Paged KV-Cache Gather-Dot Attention & Block-Copy Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int8`/`int16` paged block-table gather-dot attention kernel (`int64` exact accumulation directly traversing indirect page-table indices `block_table[b]`) verified against contiguous dense layout.
   - Verify **0-bit exact agreement** across contiguous vs arbitrary scrambled page-table permutations, across every supported ISA path, and against the independent Python `int`/`Fraction` oracle, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses for every failure class above.
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, paged-bijection/CoW/refcount-conservation/collision highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7Q_PAGED_KV_ALLOCATOR_CERTS_DEC11.md`
