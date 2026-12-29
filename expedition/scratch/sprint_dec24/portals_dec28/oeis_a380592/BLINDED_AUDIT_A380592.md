## VERDICT: PASS_WITH_CAVEATS

Blinded 7-gate independent audit of OEIS A380592 double round-robin package (n=1..12).

| Gate | Name | Result | Key Evidence |
|------|------|--------|--------------|
| 1 | Manifest & Tree Integrity | PASS | 25/25 SHA256 OK (before+after), 1:1 census, zero pycache/pyc/binaries/asserts |
| 2 | Leak/Secret/Host-Path Scan (R1) | PASS | Zero hits on all 24 patterns (host paths, usernames, token prefixes, em-dash, internal IDs, parent-dir refs) |
| 3 | Prose Gate (apros) | PASS | 3/3 .md files: 0 failures, 0 warnings (--dupes --strict) |
| 4 | Independent Math Verification (R2) | PASS | Brute force n=1-4 (1,3,27,1083); independent C++ two-halves n=5,6 (296081, 696779523); direct C++ n=1..11 all match incl. a(9),a(10),a(11); forward C++ 55/55 residues; independent CRT 55/55; 14/14 prime congruences; 300/300 rotation mod-p; C(11,h)≡(-2)^h (mod 11) all 11; edge cases p=2,3,k=1 all OK; no-draw matches A007080 n=1..12; proof audited line-by-line, no missing hypotheses |
| 5 | C++ Audit + Python R4 Parity | PASS | Integer bounds verified (64-bit≤6, 128-bit≤9, GMP≥10); table bounds exact (row 41, col 9); 19-comparator sorting network valid (0-1 principle); combinadic ranking bijective (1.7M sequences, 0 collisions); thread safety correct (atomic acquire/release, call_once, thread_local); zero -Wall -Wextra warnings; modular bound (9^9+1)*2^31<2^64; all 3 R4 modes PASS |
| 6 | Lean 4.37.1 Verification | PASS | Clean build (exit 0); zero sorryAx/Classical.choice/ofReduceBool/sorry/admit; imports only Init; theorems non-vacuous (verified via #print); leanchecker N/A (no Lake oleans for standalone file) |
| 7 | Scope Honesty, Cleanup, Verdict | PASS_WITH_CAVEATS | a(1-8)="OEIS", a(9-10)="VERIFIED", a(11-12)="Computed"; "no claim of priority"; CRT uniqueness claimed only through n=10; a(12) scope honestly stated as direct run + modular checks (not full CRT); scratch cleaned; final SHA256 25/25 OK |

### Caveats

1. **External credit for a(9)/a(10) could be more explicit.** RESULTS.md uses "proposed" and "VERIFIED" (vs "Computed" for a(11)/a(12)) and states "no claim of priority," but does not name the external source of the a(9)/a(10) values. The distinction is clear but attribution is implicit.

2. **leanchecker could not be run**: the Lean file is standalone (imports only Init, no Lake package), so no olean files exist for leanchecker to check. The direct `lean` invocation succeeded with zero errors and zero warnings, and `#print` confirmed both theorems are non-vacuous with constructive proof terms.

### Independent Verification Summary (Gate 4 detail)

- **Brute force** (zero shared code): n=1,2,3,4 → 1, 3, 27, 1083. Per-score coefficients match receipts exactly.
- **Two-halves C++ DP** (written from scratch, <40 lines): n=5 → 296081, n=6 → 696779523. Per-score coefficients match receipts exactly.
- **Direct C++ solver** (from copied deliverable): n=1..10 all match; n=11 (3 threads, 15.3s) matches a(11)=16892685077134956432626821285067206614729.
- **Forward C++ solver**: all 55 residues (n=1..10) match residues.txt byte-for-byte.
- **Independent CRT**: all 55 coefficients reconstructed from 5 prime residues match receipts. Modulus product 45671921168693645933699105804560590380377589537 > 3^90, confirming uniqueness.
- **Prime congruence theorem**: all 14 valid (p,k) pairs with pk≤12 verified. a(pk)≡a(k) (mod p) unless (-2)^k≡1 (mod p), in which case p|a(pk). Edge cases p=2 (always q≠1), p=3 (always q≡1, so 3|a(3k)), k=1 all confirmed.
- **C(11,h)≡(-2)^h (mod 11)**: all 11 values verified.
- **C(p-1,h)≡(-1)^h (mod p)**: verified for p=2,3,5,7,11, all h.
- **300 rotation mod-p invariants**: all pass (coeff%p == fixed%p).
- **Equal-block coefficient congruence** C(pk,pj+h)≡C(k,j)*(2^h*C(p-1,h))^k (mod p): all pass.
- **Endpoint invariants**: C(n,0)=1, C(n,1)=derangement count, C(n,n-1)=no-draw count. All verified independently for n=1..5 by direct enumeration and two-halves.
- **No-draw counts match A007080** for n=1..12.
- **Mathematical proof audit**: the prime congruence proof in RESULTS.md was audited line-by-line. The orbit-counting argument, the geometric series summation, and the use of Fermat's little theorem (q^p≡q mod p) are all correct. No missing hypotheses or edge cases found.
- **a(12) bit width**: 164 bits, 50 digits, < 2^168 as claimed.

### Verification scope of a(12) (as stated in deliverable)

The deliverable honestly states that a(12) is verified by: (a) deterministic multi-limb C++ direct computation, (b) 60 modular rotation checks (5 primes × 12 scores), (c) prime congruence checks for n=12=2*6=3*4, (d) endpoint/no-draw invariants. It explicitly does NOT claim full multi-prime CRT reconstruction for a(12). CRT uniqueness is claimed only through n=10. This scope statement is accurate.
