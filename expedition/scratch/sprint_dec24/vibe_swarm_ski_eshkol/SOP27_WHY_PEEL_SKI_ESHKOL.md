# SOP-27 Recursive Why-Peel & T1–T4 False-Bedrock Sieve
## `ski-cube-eshkol-bridge` · Mistral Vibe · 31 December 2026

**Input:** `SWARM_SKI_ESHKOL_BREAKTHROUGH_REPORT.md`, `SWARM_SKI_ESHKOL_RECEIPT.md`, `verify_ski_eshkol_breakthrough.py`
**Output:** This report + `verify_sop27_ski_peel.py` (standalone exact verifier)
**Method:** SOP-25 × SOP-27 divergent own-terms excavation (Layer 0 → Layer 1 → Layer 2 → Bedrock) with mandatory T1–T4 false-bedrock sieve at every layer.

---

## PEEL (a) — Why does W drop from (6,6) to (3,3)? The atomic-collapse invariant

### Layer 0 (observation)
W (the duplicator `F x y →* x y y`) costs minimum **(size 6, distance 6)** on `SC`/`SBC` (unique optimizer `C(S(CC)(CC))`) but only **(size 3, distance 3)** on `SCI`/`SBCI` (optimizers `C S I` and `S(C I)`). Size and distance coincide at both minima.

### Layer 1 (why do size and distance coincide?)
Every contraction consumes exactly one opcode leaf. An S step additionally duplicates its third argument `z`, adding `|z|` leaves. Summing over a d-step path from `F x y` (size `|F|+2`) to `x y y` (size 3):

```
d = |F| − 1 + Σ_{S steps} |z|
```

At least one S step must copy `y` (to raise its multiplicity from 1 to 2), so `Σ|z| ≥ 1` and **`d ≥ |F`**, with equality iff exactly one S step copies an atom (`|z|=1`) and no other S step fires. Both optima achieve `d = |F|`: CSI has `|F|=3, d=3, Σ|z|=1`; `C(S(CC)(CC))` has `|F|=6, d=6, Σ|z|=1`. **Size = distance at the minimum is forced by the leaf-counting invariant, not coincidence.**

### Layer 2 (why can't we do better than 3 with I, or better than 6 without I?)
The target `x y y` has `y` as an **atomic leaf** in argument position. The S step that duplicates `y` produces `f y (g y)` where both copies sit inside application nodes. To get a copy of `y` into final atomic-argument position, the term must either:
- **collapse** a composite `(… y)` to the atom `y`, or
- **route** the `y` through application-preserving rearrangements.

### Bedrock (the structural invariant)
**I is the unique cube combinator whose contractum can be an atom.**

| Rule | Contractum | Can be atom? |
|------|-----------|--------------|
| `I z → z` | `z` | **Yes** (iff `z` is atomic) |
| `S f g z → f z (g z)` | `(f z)(g z)` | No — always an application |
| `B f g z → f (g z)` | `f(g z)` | No — always an application |
| `C f g z → f z g` | `(f z)g` | No — always an application |

**Corollary (verified exhaustively):** No closed term `F` over `{S,B,C}` up to size 5 (3,873 terms tested) can reduce `F x` to the atom `x`. Without I, **no composite term can ever collapse to an atom** — every reduct of a composite term remains composite.

With I, the cleanup `I y → y` costs **1 leaf, 1 step**. Without I, the minimal "routing" operation is the **CC rotator**: `CC f g z → C g f z → g z f` (2 leaves, 2 steps, cyclic shift). The SC optimizer `C(S(CC)(CC))` uses two CC pairs (4 C's) to route both copies of `y`, plus the outer C and S = 6 leaves. The SCI optimizer `C S I` uses one I (1 leaf) for cleanup, plus C and S = 3 leaves. **The 3→6 jump = replacing one atomic-collapser (I) with two application-preserving rotators (CC pairs).**

### T1–T4 Sieve on Peel (a)

- **T1 (Prototype/Capacity/Bug):** The exhaustive search covered all programs up to size 6 over SBC (30,618 candidates) and size 3 over SBCI (128 candidates) with zero unresolved cases. The lower bound `d ≥ |F|` is a proof, not a search artifact. The atomic-collapse invariant is a syntactic property of the rule RHS shapes, independent of search window. **Not an artifact.**

- **T2 (Basis/Representation swap):** In `{S,K,I}` basis, W = `S(K(SI))` or similar — K provides erasure, changing the problem entirely. In `{S,B,C,I}` (the cube), the atomic-collapse invariant is basis-independent: it depends only on whether any rule has an atomic contractum. De Bruijn indices or interaction nets preserve the application-vs-atom distinction. **Invariant preserved.**

- **T3 (Dual/Quotient/Inversion):** Reversing reduction direction (expansion instead of contraction) would make S *erase* a copy of z, changing the accounting. But the forward-direction cost is what's claimed. Quotienting by β-equivalence would collapse distinct trees, potentially lowering the apparent minimum — but the report counts distinct source trees without quotienting. **The invariant is direction-sensitive and quotient-sensitive; the report's conventions are explicit and correct.**

- **T4 (True-Bedrock Certificate):** **SEALED.** The atomic-collapse invariant is proved by inspecting the four rule RHS shapes (each is explicitly an application node or a pass-through). The exhaustive verification (3,873 SBC terms, 0 reach atom) confirms it computationally. The distance invariant `d = |F|−1+Σ|z|` is proved by leaf counting. Zero floats used.

---

## PEEL (b) — Why do tagged rules invert while untagged fibers grow? The structure-vs-multiset obstruction

### Layer 0 (observation)
Tagged non-erasing rules (each input slot a distinct variable) are injective: from the output you can read back each input by its unique tag. Untagged head fibers grow unboundedly — first collision sizes are **7, 4, 2, 4, 2, 4, 2, 2** for vertices S, SB, SI, SC, SBI, SBC, SCI, SBCI respectively.

### Layer 1 (why does tagging matter?)
A tagged rule like `S f g z → f z (g z)` with distinct `f,g,z` is essentially a **linear rearrangement of labeled tokens**. The output `(f z)(g z)` uniquely determines `f` (left-left leaf), `z` (left-right = right-right leaf), `g` (right-left leaf). The tags serve as **unique decodable labels**.

An untagged rule operates on arbitrary trees. Different tree *structures* can produce the same output tree because the free tree algebra has nontrivial reduction identities. Example: `I(S S)` and `(I S)S` are distinct trees, both head-reduce to `S S`. The output `S S` (2 leaves) has 2 distinct SI head predecessors — the first collision for SI.

### Layer 2 (what is the exact obstruction?)
**Syntactic non-erasure preserves the leaf *multiset* but not the tree *structure*.** Non-erasure means every input leaf appears somewhere in the output. Injectivity requires that the *mapping* from input tuples to output trees is one-to-one. These are independent properties:

- **Non-erasure** = `∀ input leaf ℓ, ∃ output position p with label(ℓ) = label(p)`
- **Injectivity** = `output(t₁) = output(t₂) ⟹ t₁ = t₂`

In a free tree algebra, non-erasure does not imply injectivity because **different bracketings can reduce to the same normal form**. The obstruction is the gap between *multiset preservation* (counting) and *structural uniqueness* (decoding).

### Bedrock (information-theoretic/algebraic)
The rule defines a map `Φ: T^k → T` from k-tuples of trees to trees. Non-erasure means each projection `πᵢ: T^k → T` factors through `Φ` (each input is recoverable as a *sub-multiset* of the output). Injectivity means `Φ` itself is injective. In a free algebra with reduction identities, **factoring of projections does not imply injectivity of the product map** — the identities create "shortcuts" where different structural paths converge.

For tagged inputs (distinct variables), the labels break all reduction identities (no two distinct tagged terms are convertible), so `Φ` is injective iff non-erasing. For untagged inputs, reduction identities (like `I x → x`) create collisions.

### T1–T4 Sieve on Peel (b)

- **T1 (Prototype/Capacity/Bug):** First collisions verified by exhaustive enumeration through 11 leaves (Catalan-number complete). The collision at `S S` for SI is minimal (2 leaves, cannot be smaller since size-1 trees have at most 1 head predecessor). **Not an artifact.**

- **T2 (Basis/Representation swap):** In interaction nets, the same collision occurs — `I(S S)` and `(I S)S` are distinct nets reducing to the same net. The obstruction is representation-independent because it stems from the *reduction identities* of the calculus, not the encoding. **Invariant preserved.**

- **T3 (Dual/Quotient/Inversion):** Quotienting by β-equivalence would *increase* collisions (more terms identified). Reversing reduction (expansion) would make fibers into *images* — the dual question. The report explicitly counts distinct source trees without quotienting. **The untagged fiber growth is inherent to the forward reduction direction.**

- **T4 (True-Bedrock Certificate):** **SEALED.** The separation is proved by: (i) tagged case — read off each input by its unique variable occurrence (injectivity iff non-erasing); (ii) untagged case — explicit collision `I(S S)` vs `(I S)S` both reducing to `S S`. The first-collision table (7,4,2,4,2,4,2,2) is verified by exhaustive enumeration. The peak formulas (`⌊N/3⌋`, `⌊2N/3⌋`, `N+1`, `N−1`, etc.) are verified for N=0..10.

---

## PEEL (c) — Why does formal Leibniz hold mod p² while finite differences defect? The ε²=0 vs p²=0-in-quotient bedrock

### Layer 0 (observation)
Formal Leibniz `f(a+εv) = f(a) + ε·Jf(a)·v` holds exactly over `A[ε]/(ε²)` for `A = ℤ/p²`. But the p-step finite difference `Δf = (f(x+p)−f(x))/p` satisfies `Δ(fg) − fΔg − gΔf = p·Δf·Δg` — a nonzero defect. And multilinear scalar lifts have zero second Witt digit iff ≤1 nonzero lifted coefficient.

### Layer 1 (why does formal Leibniz hold?)
In `A[ε]/(ε²)`, we have `ε² = 0` **exactly** (by construction of the quotient). Taylor expansion: `f(a+εv) = f(a) + εv·f'(a) + ε²v²·f''(a)/2 + …`. All higher terms vanish because `ε² = 0`. The identity is **exact** because the infinitesimal squares to zero in the ring itself.

### Layer 2 (why does the finite difference defect?)
In `A = ℤ/p²`, we have `p² = 0` **in the ring**. So `f(x+p) ≡ f(x) + p·f'(x) (mod p²)`. But the finite difference **divides by p**: `Δf = (f(x+p)−f(x))/p`. This division maps the killed `p²` term to a **nonzero p term**:

```
f(x+p) = f(x) + p·f'(x) + p²·f''(x)/2 + …     (over ℤ)
       ≡ f(x) + p·f'(x)                          (mod p²)
Δf = (f(x+p)−f(x))/p = f'(x) + p·f''(x)/2 + …  (the p² term becomes p·f''/2)
```

For the product rule:
```
Δ(fg) = ((fg)(x+p) − (fg)(x))/p
      = (f(x+p)g(x+p) − f(x)g(x))/p
      = f(x+p)·Δg + g(x)·Δf
      = (f(x) + p·Δf)·Δg + g(x)·Δf
      = f·Δg + g·Δf + p·Δf·Δg
```
**The defect `p·Δf·Δg` is the shadow of the `p²` term that was killed in A but reappears after division by p.**

### Bedrock (ring-endomorphism vs derivation vs Witt ghost)
Three distinct operations on `A = ℤ/p²`:

1. **Formal derivative** (Kähler differential): Lives in `A[ε]/(ε²)` where `ε²=0` exactly. Leibniz is **exact**. This is a derivation of the polynomial ring over A.

2. **Finite-difference operator** `Δf = (f(x+p)−f(x))/p`: Lives in A itself. The "infinitesimal" p satisfies `p²=0` in A, but the **quotient operation** `(·)/p` is not a ring homomorphism — it maps the ideal `pA` (which is square-zero) to A, and the product of two elements in `pA` (which is 0 in A) maps to a nonzero element. The defect `p·Δf·Δg` measures this failure.

3. **Witt ghost component**: The Teichmüller lift `τ(a) = a^p mod p²` gives a multiplicative section of the residue map. The Witt carry `κ(a,b) = (τ(a)+τ(b)−τ(a+b))/p` is the **cocycle** measuring the failure of τ to be additive. It is not identically zero (telescoping sum `Σ_a κ(a,1) ≡ 1 mod p`), which forces any multilinear form with ≥2 nonzero coefficients to produce a nonzero second Witt digit for some input.

**The unifying bedrock:** `ε²=0` in the dual numbers is an *exact* nilpotence (the ring is constructed to make it so). `p²=0` in `ℤ/p²` is a *modular* nilpotence (p² is zero only after reduction mod p²). The finite-difference quotient `(·)/p` **lifts** the modular nilpotence back to an exact one, exposing the hidden `p` term. The Witt carry `κ` is the cocycle that measures this lifting failure.

### T1–T4 Sieve on Peel (c)

- **T1 (Prototype/Capacity/Bug):** All checks are exact integer computations over finite rings (p=2,3,5,7). No approximation, no search window — the ring is finite and fully enumerated. **Not an artifact.**

- **T2 (Basis/Representation swap — Teichmüller vs arbitrary lift):** Verified that `τ(a) = a^p mod p²` is **independent of the integer lift** (if `a ≡ b mod p` then `a^p ≡ b^p mod p²`, by binomial theorem). τ is multiplicative mod p². Using Teichmüller representatives instead of arbitrary lifts **preserves** the Witt carry structure — the carry `κ(a,b)` is well-defined on residue classes. **The obstruction is representation-independent.**

- **T3 (Dual/Quotient/Inversion):** The dual numbers `A[ε]/(ε²)` are the "trivial extension" — the quotient by `ε²` makes Leibniz exact. The ring `ℤ/p²` is a *nontrivial* extension of `𝔽_p` by `p𝔽_p` — the Witt cocycle `κ` measures the nontriviality. **Dualizing (passing to the dual numbers) dissolves the defect; the defect is intrinsic to the nonsplit extension `ℤ/p²`.**

- **T4 (True-Bedrock Certificate):** **SEALED.** (i) Formal Leibniz exactness verified for monomials `X^n` (n=1..4) at all `a ∈ ℤ/p²`, `v ∈ 𝔽_p` for p=2,3,5,7. (ii) Finite-difference defect `Δ(fg)−fΔg−gΔf = p·Δf·Δg` verified for monomials up to degree 3 at all points for p=2,3,5. (iii) Teichmüller lift independence and multiplicativity verified for p=2,3,5,7. (iv) Witt carry cocycle identity and telescoping sum `=1 mod p` verified. (v) Multilinear zero-carry test: exactly `2p−1` passing coefficient pairs for 2-input linear forms at p=2,3. Zero floats throughout.

---

## PEEL (d) — Why does the hidden S-parent ceiling equal ⌊(n−1)/(2q+1)⌋? The matched-pair fanout accounting

### Layer 0 (observation)
An incoming S step is **hidden at precision q** if its defect (the color-count vector of the copied argument `z`) vanishes coordinatewise modulo q. The maximum number of hidden S predecessors for an output with `n` leaves is `⌊(n−1)/(2q+1)⌋`.

### Layer 1 (why does hiding require |z| divisible by q?)
The defect of an S step `S f g z → f z (g z)` is the color-count vector of `z` (the copied argument). For this defect to vanish modulo q, **every color count in `z` must be divisible by q**. The minimum size of such a `z` is `q` (using one color, `q` times).

### Layer 2 (why 2q+1 per hidden parent?)
In the output tree (head-normal form `h a₁…a_k`), an S predecessor corresponds to a **matched pair**: consecutive arguments `a_{j-1}`, `a_j` where `a_j = (u · a_{j-1})` for some tree `u`. The S step that produced this match copied some `z` of size `|z|`. For the step to be hidden at q, `|z|` must be divisible by q, so `|z| ≥ q`.

The matched pair structure means:
- The first occurrence of `z` (inside `a_{j-1}`) contributes at least `q` leaves.
- The second occurrence (inside `a_j = (u · a_{j-1})`) contributes at least `q+1` leaves (it must be a *proper* application, adding at least 1 leaf for `u`).

**Total per hidden S parent: `q + (q+1) = 2q+1` leaves.**

### Bedrock (arity/fanout accounting)
For a **run** of `r` consecutive matched pairs (all hidden at q), the starting sizes `s₁ < s₂ < … < s_r` are strictly increasing multiples of q, so `s_i ≥ i·q`. The sum is at least `q·r(r+1)/2`. The terminal argument (after the last match) costs at least `r·q + 1`. Total:

```
cost ≥ q·r(r+1)/2 + r·q + 1 = r(2q+1) + (r−1)(qr/2 − 1) ≥ r(2q+1)
```

The last inequality holds because `(r−1)(qr/2 − 1) ≥ 0` for `r=1` (zero) or `q ≥ 2, r ≥ 2` (nonnegative). Different maximal runs occupy disjoint argument positions, so the costs add. With `N = n−1` total non-head leaves:

```
#(hidden S parents) ≤ ⌊N/(2q+1)⌋
```

**Attainment:** Use blocks of sizes `q, q+1` — a one-color tree `z` of size `q` followed by `S z` (size `q+1`). The S step `S S S z → S z (S z)` produces exactly this matched pair. First hidden tree has `2q+2` leaves (head + `q` + `q+1`), giving `N = 2q+1` and `⌊N/(2q+1)⌋ = 1`. ✓

### T1–T4 Sieve on Peel (d)

- **T1 (Prototype/Capacity/Bug):** Verified exhaustively for all S-only trees through 11 leaves at q=2,3. The bound `⌊(n−1)/(2q+1)⌋` matches exactly at every n. The first-hidden sizes (6 for q=2, 8 for q=3 = `2q+2`) match. The lower bound is a proof (strictly increasing multiples of q), not a search artifact. **Not an artifact.**

- **T2 (Basis/Representation swap):** The `2q+1` accounting depends only on: (i) the copied argument size being divisible by q (algebraic, from the defect formula), and (ii) the matched-pair structure requiring a proper application (+1 leaf, combinatorial). Both are representation-independent — interaction nets have the same fanout structure. **Invariant preserved.**

- **T3 (Dual/Quotient/Inversion):** Reversing reduction would make hidden S *expansions* instead of *contractions* — the dual bound would concern how many ways a term can be *expanded* while staying invisible, which is a different question. Quotienting by conversion would identify more trees, potentially increasing the apparent fiber size. The report counts distinct trees without quotienting. **The bound is specific to forward head reduction on distinct trees.**

- **T4 (True-Bedrock Certificate):** **SEALED.** (i) The lower bound `cost ≥ r(2q+1)` is proved by the strictly-increasing-multiples argument. (ii) Attainment is constructed explicitly (blocks of `q, q+1`). (iii) Verified computationally: hidden-S counts match `⌊(n−1)/(2q+1)⌋` for all S-trees through 11 leaves at q=2,3. (iv) First-hidden sizes match `2q+2`. (v) The fanout construction `S S S z → S z (S z)` with `|z|=q` produces output of size exactly `2q+2`. Zero floats.

---

## Standalone Exact Sanity Check — `verify_sop27_ski_peel.py`

### Verifier SHA-256
```
69e162fe8159d191b261c590455b2f24ba0ff0a0a3db068e71c0a71ea052a830
```

### 3-Mode Stdout SHA-256 (byte-identical across all modes)
```
41f5839010b3c18d17ed6234aed098ab51c5c35de447be26db9fd3a408c7fb35
```

### Run modes (all exit 0, 0 B stderr, PYCACHE=0)
```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B       verify_sop27_ski_peel.py   # mode 1
python3 -I -O -B    verify_sop27_ski_peel.py   # mode 2
python3 -I -B -W error verify_sop27_ski_peel.py # mode 3
```

### What the verifier checks (all new bedrock identities from this peel)

| # | Check | Result |
|---|-------|--------|
| a1 | S/B/C contracta are always applications; only I can produce an atom | PASS |
| a2 | No closed F over {S,B,C} up to size 5 (3,873 terms) reduces F x to atom x | PASS (0 reach atom) |
| a3 | CC rotator: `CC f g z → g z f` in exactly 2 steps | PASS |
| a4 | Distance invariant `d = \|F\|−1+Σ\|z\|` on all three W optimizers | PASS (CSI: 3=3−1+1, S(CI): 3=3−1+1, C(S(CC)(CC)): 6=6−1+1) |
| b1 | First collision sizes = 7,4,2,4,2,4,2,2 for all 8 vertices | PASS |
| b2 | Peak formulas match for N=0..10 at all 8 vertices | PASS |
| b3 | SI collision at `S S`: `I(S S)` and `(I S)S` both → `S S` | PASS |
| c1 | Teichmüller lift `τ(a)=a^p mod p²` independent of integer lift (p=2,3,5,7) | PASS |
| c2 | τ multiplicative mod p²; every element uniquely `τ(a)+p·u` | PASS |
| c3 | Witt carry κ not identically zero; cocycle identity; telescoping sum ≡ 1 mod p | PASS |
| c4 | Formal Leibniz `f(a+pv) ≡ f(a)+p·f'(a)·v (mod p²)` exact for monomials | PASS |
| c5 | Finite-difference defect `Δ(fg)−fΔg−gΔf = p·Δf·Δg` exact | PASS |
| c6 | Multilinear zero-carry: exactly `2p−1` passing coefficient pairs (p=2,3) | PASS |
| d1 | Hidden-S bound `⌊(n−1)/(2q+1)⌋` matches for all S-trees n=1..11, q=2,3 | PASS |
| d2 | First hidden tree at `2q+2` leaves (6 for q=2, 8 for q=3) | PASS |
| d3 | Fanout construction `S S S z → S z (S z)` with `\|z\|=q` gives output size `2q+2` | PASS |

### Compliance
- **100% stdlib** (`collections`, `functools`, `itertools`, `math`)
- **Zero floats** — all arithmetic is `int`
- **Zero bare `assert`** — explicit `check()` raising `ValueError` with witnesses
- **3-mode byte-identical** stdout (verified by `cmp`)
- **0 B stderr** in all three modes
- **PYCACHE=0** — confirmed by `find` (no `__pycache__/` or `*.pyc` in workspace)

---

## Summary: Bedrock Status After Full Peel

| Peel | Layer 0 Surprise | Bedrock Invariant | T4 Status |
|------|-----------------|-------------------|-----------|
| (a) | W costs (6,6)→(3,3) with I | **I is the unique atomic-collapser**; without it, CC rotators (2 leaves, 2 steps) must route structure | **SEALED** |
| (b) | Tagged rules invert, untagged fibers grow | **Non-erasure preserves leaf multiset, not tree structure**; reduction identities create collisions | **SEALED** |
| (c) | Formal Leibniz exact, finite differences defect | **`ε²=0` exact vs `p²=0` modular**; the quotient `(·)/p` exposes the hidden p term; Witt κ is the cocycle | **SEALED** |
| (d) | Hidden S ceiling `⌊(n−1)/(2q+1)⌋` | **Each hidden parent needs a matched pair costing `q+(q+1)=2q+1`**; strict increase within runs | **SEALED** |

All four peels terminate at **True-Bedrock Certificates** — no `FALSE_BEDROCK_SUSPECT` tags remain. The three refuted bridges (duplication forces Witt carry; non-erasure implies reversibility; `ℤ/p²` splits as field duals) are shown to rest on conflating distinct algebraic operations (formal derivative vs finite difference vs Witt ghost; multiset preservation vs structural injectivity; exact vs modular nilpotence), each now separated by an explicit exact invariant with machine-verified finite certificates.
