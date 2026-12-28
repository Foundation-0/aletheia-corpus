# Codex Cloud Frontier Strike #9: Exact World-Record Hunt on Classical Coding & Spherical / Discrete Geometry Tables (Brouwer $A(n,d,w)$ / $A(n,d)$ / Lee / Spherical & Grassmannian Packings)

## Mission
Use your full mathematical depth, live web access, fast compiled C++ (`g++ -O3 -march=native -pthread`), exact Python (`int`, `fractions.Fraction`), and `Lean 4.37.1` (`import Init` ONLY) to find and formally certify a **GENUINE NEW WORLD RECORD** (or strict bound tightening / new exact optimal construction) in classical discrete coding theory or spherical/Grassmannian packing — AND connect the exact algebraic structure back to low-bit vector quantization (`SphereMap` / Hadamard-rotated codebooks).

## Step 1: Live Prior-Art Table Recon (Mandatory — ZERO Stale Memory!)
Fetch the CURRENT published tables (through Dec 2026) from authoritative online sources:
1. Andries Brouwer's tables of binary constant-weight codes $A(n,d,w)$ and unrestricted binary codes $A(n,d)$ (and recent arXiv 2024–2026 record updates, e.g., Ostergard / Schrijver / Polak / Litjens / Laurencot / recent SAT/flag-algebra/tabu records).
2. Binary/ternary equidistant, Lee-metric, permutation, or Grassmannian / spherical packing tables (e.g., Conway–Hardin–Sloane / Sloane's spherical codes / kissing numbers / equiangular lines / exact rational tight frames).

Identify **3–5 concrete open record gaps** (where `lower_bound < upper_bound` and current state-of-the-art is reachable by clever group-orbit / quasi-cyclic / automorphism-prescribed / MaxClique / simulated-annealing / tabu / exact ILP / rational LP dual search in 15–25 minutes on 4 CPU cores).

## Step 2: High-Speed Exact Search (C++ `g++ -O3` + Exact Duals)
Pick the **highest-yield target(s)** and attack BOTH sides:
- **Primal (New Lower Bound Record):** Write a fast multi-threaded C++ (`g++ -O3 -pthread`) search using automorphism groups (cyclic, dihedral, $\mathrm{PSL}(2,q)$, semi-direct products, constant-weight orbit incidence + MaxClique / simulated annealing / tabu / local swap-add / Kempe-like 2-for-1 and 3-for-2 neighborhoods) to **STRICTLY BEAT** a published lower bound in Brouwer's table (or spherical/Grassmannian/permutation/Lee table)!
- **Dual (New Upper Bound Record — if primal resists or in parallel):** Construct an **exact rational (`fractions.Fraction`)** Delsarte / Schrijver / Terwilliger / block-diagonal SDP or LP dual certificate that **STRICTLY IMPROVES** a published upper bound (checking every PSD / nonnegativity inequality via exact rational Cholesky / $LDL^\top$!).

**Anti-Stall Pivot Rule:** If your first target proves tight after 5–8 minutes, immediately pivot to your #2 or #3 open gap! Do NOT waste 25 minutes on an already-tight parameter when neighboring open gaps exist.

## Step 3: Zero-Shared-Code Exact Verification + `Lean 4.37.1` Certification
For EVERY record, bound tightening, or exact extremal family discovered:
1. Independently verify the ENTIRE witness with **TWO zero-shared-code exact oracles** (`int` / `fractions.Fraction` — zero floating point!).
   - For binary/constant-weight codes: check exact cardinality $|C|$, exact weight $w$ of every codeword, exact pairwise Hamming distance $\ge d$ for all $\binom{|C|}{2}$ pairs, and 0 duplicates.
   - For spherical/Grassmannian/LP dual certificates: exact rational inner products / exact rational $LDL^\top$ positivity with zero float tolerance.
2. Double-check online (arXiv / Brouwer / recent papers through Dec 2026) that your parameter is NOT already surpassed in published literature (`N0`/`N1`/`N2` honesty!).
3. Write and compile a **complete `Lean 4.37.1` (`import Init` ONLY, 0 `sorry`, 0 `axiom`)** module proving:
   - The general structural/algebraic theorem (e.g., orbit-lift distance preservation, dual bound soundness, or exact quantization distortion identity), AND
   - Concrete machine-checked verification of the exact witness / record!

## Step 4: Dual Transfer to Low-Bit Vector Quantization (`SphereMap`)
Strip domain labels to bare operators and prove (exact rational/integer math + paired empirical Python test on Gaussian & heavy-tail vectors) whether your exact constant-weight / spherical / Lee codebook yields a measurable distortion or bit-packing advantage over matched-rate scalar quantization under signed Hadamard rotation. Report HONEST wins AND losses!

## Step 5: `SOP-27` Recursive Why-Peel to Bedrock
Peel *why* the record construction / dual barrier holds layer by layer until a certified combinatorial/algebraic bedrock (explicitly distinguishing proved impossibility from search-space artifact).

## Required Output Format (Emit EVERYTHING in Final Markdown!)
1. **Headline Verdict & Novelty Tag (`N2` / `N1` / `N0`)**: Exact parameter, prior published record (with exact URL/citation checked live), your exact achieved value, and delta.
2. **Exact Verbatim Witness**: Compact exact generator/orbits OR full codeword list / exact rational dual matrix (plus SHA-256 of canonical serialization).
3. **Dual Exact-Oracle Verification Output**: Exact counts, min distance / exact rational margins, zero-error receipts.
4. **Complete Verified `Lean 4.37.1` Source (`import Init` only)** + exact compiler exit status & axiom check.
5. **Complete Reproducible C++ / Python Code** (clean, standalone, self-contained).
6. **Quantization Transfer & `SOP-27` Why-Peel**.
7. **Honest Scope, Limitations & Next-Wave Targets** (what neighboring gaps look immediately breakable next).
