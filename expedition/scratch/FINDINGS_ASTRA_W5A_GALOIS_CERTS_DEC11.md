# Exact Galois certificates · 11 December 2026

- Local repository `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5a-galois-certs` targets `Foundation-0/galois-certs`. Clean `main`, MIT.
- Commit `1f3b9516f8f26cc7ce2213aa186a57d63e2a2aee`.
- Manifest SHA-256 `4051e670acccf4d60f1cac248366ff4b52a86ab76309e5ec098e118d0184fb83`. All 28 entries passed `sha256sum -c SHA256SUMS`.
- The 204-line proof covers 19 polynomials, 55 good-prime factorizations and exact Sylvester discriminants.
- Degrees 2–4 give $C_2$, $C_3,S_3$, $C_4,V_4,D_4,A_4,S_4$. Both quartic block tests and all cubic resolvent factors were verified.
- $S_5$ for $x^5-x-1$, $x^5-4x+2$, $x^5-6x+3$ via prime pairs $(3,2),(3,7),(5,11)$ giving shapes $5$ and $2+3$.
- $A_5$ for $x^5+20x+16$ and $x^5+2x^3+2x^2-x-2$ via square discriminants and shapes $5,1+1+3$ at $(3,7),(3,13)$. A double transposition alone also fits $D_5$.
- Neither $S_5$ nor $A_5$ is solvable. Their derived series stabilize at order 60.
- Solvable $C_5$ from the real 11th cyclotomic field, $D_5$ from $x^5-5x+12$, $F_{20}$ from $x^5-2$. Simple Cayley roots are $0,100,0$ respectively.
- Verified $\Phi_1$ through $\Phi_{30}$ and 15 period splits. The 17-gon tower has degrees $1,2,4,8,16$ with $2\cos(2\pi/17)$ at 8 and $\zeta_{17}$ at 16.
- Wantzel obstructions use $x^3-2$ modulo 7 and $8x^3-6x-1$ modulo 5. Both degrees are 3.
- All three isolated Python modes passed 17 tests with zero skips. Independent C11 `__int128` passed `-O3` and ASan/UBSan with warnings as errors.
- Every mode killed 204/204 row-check deletion mutants and rejected 6,983/6,983 distinct corrupted proofs. This measures the specified mutation families.
- Three isolated replays matched byte for byte, including binaries. Replay SHA-256 `2896858d1bce5776c4e40f614a0669886c62151132f6060d58d38bafa91b38e0`.
- Seven fresh-process medians were 10,408,715 ns in C and 383,911,539 ns in Python, about 36.9× faster in C. Peak child RSS including compilation was 117,184 KiB.
- N0 covers the classical results. N1 is limited to local implementation and witness repairs. No new theorem or priority claim.
- CPU only, one thread, WEIGHTS=0. No network, pushes, PRs or Lean builds.
