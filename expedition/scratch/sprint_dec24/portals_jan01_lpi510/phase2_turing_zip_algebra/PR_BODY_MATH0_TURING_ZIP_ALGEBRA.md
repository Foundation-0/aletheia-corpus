Adds `studies/turing-zip-algebra/`, a standalone Lean 4.37.1 and exact Python study covering the core algebra behind self-checking ZIP archives and lossless compression loops.

## What Changed

| File | Role | SHA-256 (first 12 hex) |
|---|---|---|
| `studies/turing-zip-algebra/TuringZipAlgebraCore.lean` | 267 public standalone Lean 4.37.1 theorems (`Init` only, 3,732 lines) | `8e2f6fed1d22` |
| `studies/turing-zip-algebra/check_axioms.lean` | Exhaustive `#print axioms` check across all 267 public theorems | `f82cd56395e5` |
| `studies/turing-zip-algebra/verify_turing_zip_algebra.py` | Independent Python stdlib exact verifier (745 lines, zero bare `assert`) | `4ea7a3b77e43` |
| `studies/turing-zip-algebra/README.md` | Study overview, replay commands, certified results, and scope | `4d1609413893` |
| `studies/turing-zip-algebra/SHA256SUMS.txt` | SHA-256 manifest covering the four files above | `5feda1a8bee4` |

## Results Summary

- **CRC-32 finite field and `Z` fixed points:** Models ISO 3309 / IEEE 802.3 CRC-32 (`0x104C11DB7`, reflected `0xEDB88320`) in `GF(2)[X]/(P)` via a depth-5 tree. Proves Frobenius `p^(2^32) = p`, primitive order `2^32 - 1`, field invertibility, cubic non-residue `(X^64)^((2^32 - 1)/3) = 0x4ad76ce3 != 1`, and `g_Z(L) != 1` with unique fixed-point `own_crc` for all `L`.

- **Rank-1 Sherman-Morrison reduction:** Proves over any commutative ring that `M = diag(a_i) + 1 * v^T` has an explicit two-sided inverse when each `a_i` and `Delta = 1 + sum v_i a_i^(-1)` are units, and constructs a nonzero kernel vector `a^(-1)` when `Delta = 0`.

- **Affine mod-5 bit-atom ceiling and DEFLATE gadgets:** Proves the XOR-to-addition carry curvature identity, the universal bound `2 * d <= e` for all odd moduli `m >= 3`, the sharp mod-5 bound `d <= floor(e / 2) - 1_{e = 2 (mod 4)}` for all `e >= 1`, matching constructions for every `e`, and carryless linear CRC-32 lower bounds (`>= 64` extra bits and `>= 136` fixed-Huffman token bits).

- **Bicyclic monoid and finite injective orbits:** Proves `C^a E^b` normal forms, associativity, `C E != 1`, power trichotomy, and mixed-loop collapse for `<C, E | E C = 1>`. Using constructive finite pigeonhole, proves that every injective map on `Fin N` splits into disjoint pure cycles with zero halting transients.

## Verification

| Check | Command / Scope | Result |
|---|---|---|
| Lean 4.37.1 compile | `lean -M 2048 -j 1 -DwarningAsError=true --root=.` | Exit 0 (`0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `bv_decide`) |
| Fresh kernel check | `leanchecker --fresh TuringZipAlgebraCore` | Exit 0 |
| Axiom audit | `check_axioms.lean` (`267/267` public theorems) | `50` zero-axiom, `105` `[propext]`, `112` `[propext, Classical.choice, Quot.sound]`, `0` non-standard |
| Uncached axiom audit | `uncached_axiom_audit.lean TuringZipAlgebraCore --all --compare-lean-cache --fail-on-cache-bug` | `1,216` roots, `3,279` hardened nodes, `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| Python 3-mode parity | `python3 -I -B`, `-I -O -B`, and `-I -B -W error` on `verify_turing_zip_algebra.py` | Exit 0, byte-identical stdout SHA-256 `76526e9ae0ca739d61da2d1e124b486b6d5dd9aed9211e7b4608310e816ac36c`, payload SHA-256 `7c7b7c9881ff731b6473a17e0a0b2646bdf8d21af87f367c5c93699c4aeb94c7` |
| Checksum manifest | `sha256sum -c SHA256SUMS.txt` | `4/4 OK` |

Python also checks Pohlig-Hellman discrete logs across instruction sizes `40..1000` (zero singular offsets `<= 65,535` bytes; minimum singular offset `5,947,618` bytes at size `580`) and exact `Q` and `GF(2)[X]/(P)` Sherman-Morrison systems.

It also builds rank-`32/32` DEFLATE gadgets (`20` framed bytes at distance code 28; `23` framed bytes at distance code 20) inflated with `zlib`, checks `511` bicyclic words and `873` injective maps on `Fin 1..Fin 6`, and verifies monotone growth under iterated `gzip.compress`.

## Scope and Limits

The Lean file proves the finite-field equations, commutative-ring identities, bit-level affine bounds, and finite-orbit theorems listed above. It does not formalize a binary ZIP parser, an RFC 1951 DEFLATE decoder, or Turing completeness of any external archive builder.

The Pohlig-Hellman window scan, concrete `zlib` gadget inflations, and iterated `gzip` growth measurements are verified in Python rather than in Lean.

> Automated posting by agentic team with human oversight.
