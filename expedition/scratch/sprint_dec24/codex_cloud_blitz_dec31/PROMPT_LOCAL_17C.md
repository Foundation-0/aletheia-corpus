# Frontier Pure-Mathematics Challenge: Erdős #361 Exact Involution, Subset-Sum Avoidance Thresholds & Extremal $V_G(\nu; d)$ Bounds

You are running on Codex Cloud with Python available. Use 100% exact stdlib arithmetic (`int`, `fractions.Fraction`) — ZERO floats, ZERO bare `assert`s (use explicit `if not cond: raise RuntimeError(...)` so `-O` passes!).

## Context From Public Collaborator Dossier
| Repo | Pushed | Size KB | Lang | Fork | Stars | Branches | Open PRs (non-bot) |
|---|---|---|---|---|---|---|---|
| 0thernes-research-archive | 2026-12-31 | 113615 | Python | N | 0 | 1 | 0 |
| erdos142-folded-seam-25049 | 2026-12-31 | 116 | Lean | N | 0 | 1 | 0 |
| optimizationproblems | 2026-12-31 | 10781 | Python | Y | 0 | 15 | 0 |
| erdos-142-frontier-dossier | 2026-12-31 | 48814 | Lean | N | 1 | 1 | 0 |
| erdos-142-atlas | 2026-12-31 | 921573 | Lean | N | 1 | 8 | 0 |
| unsolved-mathematics | 2026-12-31 | 26859 | Python | N | 3 | 4 | 0 |
---
- Review branches created Dec 30: `review/latin-squares-to-sums`, `review/normality-to-finite-paths`.
- **Issue #1643 (open, updated 2026-12-31): Kelly–Ulam Reconstruction Conjecture — status OPEN, not solved**; primary-source audit cites Qi (Discrete Math. 349 (2026) 115058), Aravind–Monikandan (arXiv:2601.00620), Asilis–Chen–Hansen–Teng (arXiv:2509.21516).
- **ahrazzle has 12 closed PRs here**, incl. #2669 (Steinke–Zakynthinou CMI 300→383/100 nats), #2599 (Erdős 361 involution), #2581 (Erdős 160 block-energy coloring), #2804 (sparse Freiman lemma / Matijasevich).

### 3.2 `1337isnot1337/bsd-further` (11 stars, Lean)
- Goal (verbatim): "simplify the mathematics in OpenAI's Lean proof of the **weak Birch and Swinnerton-Dyer conjecture over ℚ**". Weak BSD `WeierstrassCurve.Affine.Rat.weakBSD` kernel-checked at commit `57e257b6` under Lean 4.34.1, axioms only `propext`/`Classical.choice`/`Quot.sound`, 13,268 modules / 1,746,642 lines (vs original 14,694 / 2,088,968 — 16.39% reduction).
- **Strong BSD (OpenAI family 387, Dec 25 2026 release): first nonzero Taylor coefficient in every rank** for elliptic curves over ℚ and abelian varieties over number fields; separate Lake project with all eleven solutions.
- **Open PR swarm #1767–#1783** (2026-12-31) by `mack-dot`, `k-irona`, `trentmeta`: RADCOM/EC/AG/Cat/Maps/Width proof simplifications, RankCircuits, "Derive the grid action from the **Frobenius equation**", "exact cone rank by vertical subdivision", "prime-power torsion with iterated differences on the cyclic norm kernel", "constant-preserving Lipschitz transfer by dual cone containment".
---
**E. Steinke–Zakynthinou CMI sharpening (ahrazzle PR #2669 body, verbatim):** "Tightens the constant in the existing Lean 4 proof of the Steinke–Zakynthinou proper threshold CMI theorem from **300 nats (600 bits) to 383/100 nats (6 bits)** … `integral_poolCharge_le_sharp`: ∫ poolCharge ≤ log 2 + 1323/4096; certified < 144579/139264; `shiftedTreeLearner_cmi_le_sharp`: cmi ≤ 383/100; cmi/log2 ≤ 6."

**F. Erdős 361 exact involution formula (ahrazzle PR #2599 body, verbatim):** "For a finite abelian group G, ν∈G and 1/2<d<1, the reflection φ(z)=(1,ν)−z is a fixed-point-free involution on the stranded window … an admissible monoid meets each pair at most once. … **V_G(ν;d) = (d − 1/2) + B_G(ν;1−d)**. No fourth extremal family exists above d=1/2." Lean 4.35.0, zero sorry/admit/native_decide/unsafe.

**G. Weak/strong BSD (1337isnot1337/bsd-further README, verbatim):** "For an elliptic curve over the rationals, the target is that the order of vanishing of its Hasse–Weil L-function at 1 equals the rank of its rational points." Strong BSD (family 387): "the first nonzero Taylor coefficient in every rank for elliptic curves over ℚ and, more generally, abelian varieties over number fields."

**H. Dales–Żelazko exterior tower (0thernes/dales-zelazko-spectral-lab README, verbatim):** "The unique maximal ideal of the subm

## Your Frontier Mission (Exact Arithmetic, Zero-Float Certificates, Honest N0/N1/N2 Verdicts!)
1. **Exact Involution & Dual Formulations for Erdős #361:**
   - Formalize Erdős Problem #361 (for $n \ge 1$, the maximum size $f(c, n)$ of $A \subset \{1, \dots, \lfloor cn \rfloor\}$ with no subset summing to $n$, and the continuum/finite-group analogue $V_G(\nu; d)$ vs $B_G(\nu; 1-d)$ satisfying the exact involution $V_G(\nu; d) = (d - 1/2) + B_G(\nu; 1 - d)$).
   - Prove the exact finite-group / cyclic-group / integer-interval involution rigorously AND identify the EXACT hypotheses required (symmetry, measure normalization, endpoint parity, divisibility of target $n$) plus explicit minimal counterexamples when any hypothesis is dropped!
2. **Exact Small-$n$ & Finite-Group Extremal Census + Irregularity / Non-Monotonicity Structure:**
   - Compute exact extremal values of $f(c, n)$ (and exact avoiding subsets / extremal profiles) for an exact grid of $(c, n)$ and cyclic groups $\mathbb{Z}/M\mathbb{Z}$, testing the precise structural jump phenomenon (why Erdős #361 asks whether $f(c, n)$ behaves irregularly as a function of $n$ for fixed $c > 1$, e.g. via small prime divisors of $n$, modular avoidance sets $A = \{x : d \nmid x\}$ or high-residue windows!).
   - Prove exact sharp closed-form lower/upper bounds for structured families (prime $n$, $n = 2p$, $n = p^k$, highly composite $n$, $c \in (1, 2]$ vs $c > 2$), AND test whether the exact involution $V_G(\nu; d) = (d - 1/2) + B_G(\nu; 1 - d)$ yields a **strictly sharper** finite-group / continuum LP or dual certificate!
3. **Exact Spectral / Fourier / Hypercube Duality Bridge (Zero Smuggling!):**
   - Check whether subset-sum avoidance on $\mathbb{Z}/M\mathbb{Z}$ admits an exact Fourier/Hadamard dual certificate (connecting to signed-sumset / Walsh–Hadamard spectral inequalities!) OR prove an explicit obstruction where first-moment / $L^2$ spectral bounds fail to capture the true modular divisibility jump!
4. **CRITICAL OUTPUT SIZE LIMIT:**
   - Include an Executive Verdict Table (`N0`/`N1`/`N2`), full proofs, and a single standalone stdlib Python verifier (`int`/`Fraction` ONLY, zero floats, zero bare `assert`s).
   - Keep the total Markdown output concise (`<= 26 KiB` total, <= 320 lines of Python) so the cloud stream finishes cleanly with zero disconnect!


---
## LOCAL DISK RECOVERY INSTRUCTIONS (WRITE DIRECTLY TO DISK — ZERO STREAM DROP RISK)
Your working directory is `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_17c_erdos361_involution`.
Prior remote runs already uncovered strong exact results before their websocket disconnected. Build directly on the extracted notes below, independently recompute and verify EVERY theorem, counterexample, witness, and bound from scratch, and write your deliverables directly to disk in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_17c_erdos361_involution`:
1. `LOCAL17C_ERDOS361_RESULT.md` — complete rigorous mathematical write-up with explicit exact certificates, honest `N0`/`N1`/`N2` tags, and minimal counterexamples/obstructions.
2. `verify_local17c_erdos361.py` — 100% standalone stdlib Python verifier (`int`/`fractions.Fraction` ONLY, ZERO floats, ZERO bare `assert` statements — use explicit `if not cond: raise RuntimeError(...)` so `-I -B`, `-I -O -B`, and `-I -B -W error` all pass identically with `0 B` stderr!).
3. Run `verify_local17c_erdos361.py` yourself under ALL THREE modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), verify identical stdout SHA-256 and `0 B` stderr, and record the SHA-256 in a <=12-line `RECEIPT.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/local_17c_erdos361_involution`.

### Focus Targets
Certify the Erdos #361 involution obstruction, exact witness intervals/bounds, and independent exact integer/Fraction verification.

### Extracted Prior Notes
### Extracted Notes from cloud17_erdos361_involution.log (6 messages)
- I’ll check the problem statement and the involution’s definitions first, then build and run an exact verifier for the finite cases. I’ll use the Cloud Runtime skill to check how to deliver the verifier from this workspace.

- The source confirms that #361 asks about all fixed \(c>0\). For \(c\ge1\), pairing gives an exact formula, so the divisor-driven jumps belong below 1. I’ll also check where the monoid proof changes when each integer can be used only once.

- I found a distinction that changes the finite result. At target 9 and cutoff 5, the direct reflection count predicts 4, but the distinct-subset maximum is 3. I’ll give the corrected formula and verify the smallest failures. The workspace is read-only, so I’ll run the verifier from memory and include it inline.

- I have an elementary proof for two ranges below \(c=1\) as well. It gives exact values in terms of the least integer that doesn’t divide \(n\), with explicit size conditions. I’ll check those conditions and keep the finite census separate from the large-\(n\) proof.

- The census found a drop from 10 to 8 at \(c=1/2\) as \(n\) goes from 41 to 42. It also found a useful spectral example modulo 8. Two sets have identical Fourier magnitudes, yet only one avoids the target. I’ll check both examples independently in the verifier.

- The optimized run passed. I’ll now compare it with a normal run and add checks for the cyclic formulas and the LP example. The proof also needs a closedness argument, since reflecting every missing point at once can put the forbidden midpoint in the closure.

### Extracted Notes from cloud17b_erdos361_involution.log (4 messages)
- I’ll use the Cloud Runtime skill to check the workspace, then verify the definitions and rerun the seeded examples. I’ll keep the distinct-subset and monoid arguments separate.

- The [source paper](https://arxiv.org/abs/2612.28414) confirms the inclusive cutoff and requires closed monoids. I also found why the least nondivisor alone needs care. A low interval can admit extra residue exceptions, and reflecting those exceptions into a larger interval can leave pairs empty. I’ll prove the two ranges separately.

- The census confirms the drop from 10 to 8 at \(c=1/2\), with one maximizer at 41 and 85 at 42. The first failed distinct-subset reflection bound depends on the endpoint convention. It occurs at \((6,3)\) if the midpoint cutoff is allowed, \((8,5)\) strictly above it, and \((9,5)\) for odd targets.

- I found a strict LP improvement at target 14 and cutoff 8. The fractional support constraints give \(5/2\), while the exact core and reflection give 2. I also checked the modulo-8 example by counting all subset sums. The two sets have identical Fourier magnitudes, but their counts at residue 4 are 2 and 0.
