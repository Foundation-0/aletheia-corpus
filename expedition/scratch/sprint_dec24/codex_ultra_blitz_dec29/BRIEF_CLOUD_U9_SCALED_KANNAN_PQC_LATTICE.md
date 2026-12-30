# CLOUD-U9 (ULTRA EFFORT) — Post-Quantum Lattice Cryptanalysis & Exact Scaled-Kannan Embedding Geometry (`scaled-kannan.pdf` × NIST ML-KEM / ML-DSA Security Margins)

You are an autonomous frontier lattice cryptographer and computational number theorist running at **ULTRA** reasoning effort inside a Linux cloud container with Python 3, GCC (`gcc -O3 -march=native`), and internet access.

## Mission
Fetch and study live:
- `https://math.hawaii.edu/~bjoern/scaled-kannan.pdf` (exact theorems, notation, and parameters!)
- Standard primal-uSVP / BDD / LWE security estimators (`malb/lattice-estimator`, NIST FIPS 203 ML-KEM / FIPS 204 ML-DSA parameter sets, Albrecht–Player–Scott, Ducas–Postlethwaite–Pulles–van Woerden).

Deliver a **rigorous, exact mathematical & empirical cryptanalytic advance**:
1. **Exact Closed-Form Optimal Scaling & GSA Shift Theorem:**
   - Prove the exact optimal embedding factor $\alpha^*(n, m, q, \sigma_e, \sigma_s, \beta)$ for Scaled Kannan vs. classical Kannan (`t=1`) and Bai–Galbraith under the Geometric Series Assumption (GSA) AND exact Z-shape / q-ary tail geometry!
   - Pinpoint exact closed-form derivatives and second-order sensitivity around $\alpha^*$, proving exact upper/lower bounds on the bit-security delta $\Delta \beta$ (and $\Delta \text{core-SVP}$) across all NIST ML-KEM (`512/768/1024`), ML-DSA (`44/65/87`), and low-secret / ternary-secret LWE regimes (including exact conditions where Scaled Kannan strictly improves over classical Kannan vs. where the two coincide up to $O(1/\beta)$!).
2. **Exact Integer / Rational Basis-Transformation & Orthogonality Theorem:**
   - Prove exact unimodular / determinant / covolume / Gram–Schmidt invariant laws for scaled-Kannan embeddings with rational scaling $\alpha = p/q \in \mathbb{Q}_{>0}$ (avoiding rounding distortion in integer BKZ implementations!).
3. **Compiled C (`gcc -O3`) Exact LLL / BKZ-$\beta$ Experimental Audit:**
   - Implement a clean, deterministic C99 LLL + BKZ-$\beta$ ($\beta \in \{2, 10, 20, 30\}$) + exact integer LWE/BDD generator in the cloud container and measure exact empirical recovery probability, required blocksize $\beta_{\min}$, and Gram–Schmidt profile across $\alpha \in \{0.25, 0.5, 1.0, \alpha^*, 2.0, 4.0\}$ on reproducible seeded instances, checking whether empirical $\alpha_{\mathrm{emp}}^*$ matches the closed-form theoretical $\alpha^*$!
4. **Zero-Float Exact Verifier (Law 3):**
   - Standalone stdlib Python verifier (`verify_cloud_u9.py`, `fractions.Fraction`/`int` only for all algebraic/determinant/Gram–Schmidt identities, 0 bare `assert`s) passing R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`) + negative corruption tests.

## CRITICAL OUTPUT REQUIREMENT (CLOUD SANDBOX!)
Your final response is saved directly to `-o`. It MUST be **100% SELF-CONTAINED** and include verbatim:
1. **Live Source Audit & Law 4 Novelty Table** (exact claims from `scaled-kannan.pdf` & `lattice-estimator` vs. your new exact results, honest `N0`/`N1` tags).
2. **Complete Rigorous Theorems & Proofs** (closed-form $\alpha^*$, exact bit-security delta table for ML-KEM / ML-DSA / ternary LWE, and exact sharpness obstructions).
3. **Complete C Benchmark Code + Verbatim Experimental Table** (seeds, dimensions, empirical vs. theoretical $\alpha^*$).
4. **Complete Standalone Python Verifier (`verify_cloud_u9.py`)** + verbatim R4 3/3 stdout & SHA-256 hashes.
