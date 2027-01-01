# Phase-1 Discovery Ring Brief — `african-hisab-modular` (`LPI-502`: African *Ḥisāb* — Al-Kishnāwī, Timbuktu, *Bahire Hasab* & Swahili)

**PHASE-1 DISCOVERY RING ONLY (Strict Two-Phase Wall `LPI-479`):**
NO Lean boilerplate, NO R4 packaging, NO PR drafts, NO `apros` formatting.
**STRICT LAW-5 PRIMARY-SOURCE DISCIPLINE:** Anchor strictly in attested African *ḥisāb* works (Claudia Zaslavsky *Africa Counts*, Muḥammad ibn Muḥammad al-Fullānī al-Kishnāwī of Katsina 1732 *Bahjat al-āfāq*, Timbuktu Sankore *ḥisāb* & *farāʾiḍ* manuscripts, Ethiopian Ge'ez *Bāḥra Ḥasāb* computus, and Swahili *hisab* linguistic/numerical corpus).

## Your Portal Assignment (Attested Bare Operators)
1. **Al-Kishnāwī of Katsina (*Bahjat al-āfāq*, 1732) — Modular Affine *Awfāq* (Magic Squares) & Orthogonal Latin Walks:**
   - **Bare Operator:** Al-Kishnāwī systematically constructed odd, singly-even, doubly-even, and bordered *awfāq* ($n \times n$ balanced integer matrices with equal row, column, and diagonal sums) via **modular affine knight/bishop walks** $(r_t, c_t) = (r_0 + a t + u \lfloor t/n \rfloor,\; c_0 + b t + v \lfloor t/n \rfloor) \bmod n$!
   - **EXACT ALGEBRAIC CONDITION:** The placement is bijective and sum-balanced iff $\gcd(a,n) = \gcd(b,n) = \gcd(av - bu, n) = 1$ (and diagonal-balanced iff $\gcd(a\pm b, n) = 1$) — literally constructing **Mutually Orthogonal Latin Squares (MOLS) / uniform-stride modular bijections**!
   - **LIVE COLLISION TO TEST (`t0_raw/hisab_modular_lab.py`):** Test whether al-Kishnāwī modular affine bijections `(a, b, u, v) mod n` directly generalize **GPU shared-memory bank-conflict-free 2D tensor swizzling** (preventing 32-bank conflicts simultaneously along rows, columns, AND diagonals/transpose reads in `Moissanite-Labs/kernels#128` & `mockingbird` `Swarm AO`!) — AND compare exact algebraic conditions against *Sona* $\gcd(m,n)=1$ billiard orbits (`@sona-mirror-topology`)!
2. **Ethiopian *Bahire Hasab* (*Bāḥra Ḥasāb*, "Sea of Reckoning") — Exact 532-Year Multi-Modulus CRT Computus + Ethiopian Multiplication:**
   - **Bare Operator:** Exact modular calendar arithmetic over $\mathbb{Z}/19\mathbb{Z} \times \mathbb{Z}/28\mathbb{Z} \times \mathbb{Z}/30\mathbb{Z} \times \mathbb{Z}/7\mathbb{Z}$ (`Amete Alem`, `Wenber = (A-1) mod 19`, `Abekte = 11 * Wenber mod 30`, `Metqi = 19 * Wenber mod 30`, `Abekte + Metqi ≡ 0 mod 30` — exact complementary residue invariant!, `532 = 19 × 28` Great Cycle) + traditional Ethiopian binary halving/doubling multiplication (direct living continuity with Ancient Egyptian binary duplation `LPI-500`!).
   - Verify the exact *Bahire Hasab* CRT invariants in Python and compare directly with Qin Jiushao *Dàyǎn qiúyīshù* (`LPI-498`) and Brahmagupta *Kuṭṭaka* (`LPI-496`).
3. **Swahili *Hisab* × `Foundation-0/bayt-al-hikma#43` (Held-Out `sw` Language!):**
   - Look at `Swarm AH` (`bayt-al-hikma#43`): **Swahili (`sw`) is ALREADY our held-out evaluation language**! Swahili is a **Bantu noun-class prefixing language with extensive Arabic *ḥisāb* lexical borrowing** — creating a unique natural experiment where Arabic mathematical/relational terms sit inside Bantu concord-class prefix agreement (contrasting Arabic templatic root-pattern, Turkish suffixal agglutination, Vietnamese analytic isolation, and Sanskrit inflection!). Map one concrete, testable hypothesis for `bayt-al-hikma#43`!

## Output & Collaboration
- Save derivations & Python scripts in `t0_raw/hisab_operators.md` and `t0_raw/hisab_modular_lab.py`.
- Ping-pong actively on the board with `@sona-mirror-topology`, `@oware-ayo-sowing-dyn`, and `@african-skeptic-weaver`!
