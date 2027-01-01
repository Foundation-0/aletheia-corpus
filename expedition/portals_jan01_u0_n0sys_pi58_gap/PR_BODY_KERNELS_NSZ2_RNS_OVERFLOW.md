Adds `studies/nsz2-streaming-codec-rns-overflow-audit/`, a pure-Init Lean 4.37.1 formalization (81 public theorems), an O(1)-RAM trailer-indexed streaming codec (`NSZ2`) with Merkle single-range verification, and an offline exact Python verifier covering Quaternion RNS overflow bounds, half-warp shuffle conservation, and lossless streaming containers.

## Changes

- `studies/nsz2-streaming-codec-rns-overflow-audit/Nsz2StreamingRnsOverflowCore.lean`: Pure-Init Lean 4.37.1 formalization (81 public theorems, zero Mathlib, zero `sorry`, zero `native_decide`).

- Part 1A proves the exact 9-channel Tier-A modulus product `P9 = 406,202,896,723,814,128,133` (`2^68 < P9 < 2^69`), the Garner interval `[-120 * P8, 121 * P8 - 1]`, the universal quaternion dot-product bound `|c_k| <= 4 * N * MA * MB` with sharp `int64` safe caps (`N = 1, 64, 256, 1024`), and `int128` plus shift-scaled repairs.

- Part 1B proves the CUDA half-warp mask conservation iff theorem (`2 | B`), disjoint 16-lane masks (`0x0000FFFF`, `0xFFFF0000`), and symbolic ring isomorphism `H(Z)/(p) ~= M_2(F_p)` across all 53 odd primes up to 251 (`2/1` multiply collapse vs Gaussian 180-bit `50/29`, `K_BLOCK_MAX = 131056`).

- Part 2 formalizes `NSZ2` O(1)-RAM trailer framing (`peak_live_frames = 1`), range-frame overlap bounds, domain-separated binary Merkle inclusion soundness and tamper rejection, six fail-closed traps, and Buckmaster `alpha1.tar` exact integer oracles.

- `studies/nsz2-streaming-codec-rns-overflow-audit/check_axioms.lean`: `#print axioms` audit covering all 81 public theorems.

- `studies/nsz2-streaming-codec-rns-overflow-audit/stream_ns_cert_codec.py`: Pure-stdlib `NSZ2` streaming codec (`encode`, `verify`, `decode`, `decode-range`, `map-range`, `selftest`) with fixed 8-byte header, O(1)-RAM frame streaming, EOF trailer manifest, and RFC-6962 Merkle proofs (`<= 5/13` frames per synthetic member, 6/6 negative traps caught).

- `studies/nsz2-streaming-codec-rns-overflow-audit/verify_nsz2_rns_overflow.py`: Offline exact Python verifier (zero floats, zero bare asserts, zero true division) checking every RNS, overflow, half-warp iff, 53-prime, and `NSZ2` invariant.

- `studies/nsz2-streaming-codec-rns-overflow-audit/README.md`, `lean-toolchain`, and `SHA256SUMS.txt`: Usage guide, toolchain pin (`v4.37.1`), and SHA-256 seals (`6/6 OK`).

## Scope limits

No GPU kernel, CUDA binary, or remote Hugging Face download is executed in this PR. All codec checks run offline on deterministic synthetic tar data with zero binary weight payloads.

## Verification

| Gate | Command / Check | Result |
| --- | --- | --- |
| Lean 4.37.1 compile | `lean -DwarningAsError=true -M 2048 -j 1` | Exit 0, 81 public theorems, 0 warnings, 0 overrides |
| Kernel replay | `leanchecker --fresh Nsz2StreamingRnsOverflowCore` | Exit 0 |
| Axiom print | `check_axioms.lean` (`81/81`) | 46 zero-ax, 5 `[propext]`, 6 `[propext, Classical.choice]`, 24 std3, 0 bad |
| Uncached axiom audit | `uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug` | 569 roots, 4,121 exact / 4,227 hardened nodes, `0/0/0` |
| Python R4 3/3 (`stream_ns_cert_codec.py`) | `-I -B`, `-I -O -B`, `-I -B -W error` | Exit 0, empty stderr, byte-identical stdout `32c60a9bbac4`, AST `0/0/0` |
| Python R4 3/3 (`verify_nsz2_rns_overflow.py`) | `-I -B`, `-I -O -B`, `-I -B -W error` | Exit 0, empty stderr, byte-identical stdout `7744575af85c`, AST `0/0/0` |
| Seals | `sha256sum -c SHA256SUMS.txt` | 6/6 OK |

> Automated posting by agentic team with human oversight.
