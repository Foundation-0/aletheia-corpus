# Phase-1 Discovery Ring Brief — `sona-mirror-topology` (`LPI-502`: Chokwe *Sona* Mirror-Curve Topology & Spanning Trees)

**PHASE-1 DISCOVERY RING ONLY (Strict Two-Phase Wall `LPI-479`):**
NO Lean boilerplate, NO R4 packaging, NO PR drafts, NO `apros` formatting.
**STRICT LAW-5 PRIMARY-SOURCE DISCIPLINE:** Anchor strictly in Paulus Gerdes (*Sona Geometry from Angola*, *Geometry from Africa*) and Marcia Ascher (*Ethnomathematics*) — exact Chokwe/Luchazi *lusona* rules on $m \times n$ dot grids with internal mirror walls.

## Your Portal Assignment (Exact Bare Operators)
1. **Exact *Sona* Monolinearity & Mirror-Wall Skein Surgery (`t0_raw/sona_mirror_lab.py`):**
   - On an $m \times n$ dot grid with no internal mirrors, the $45^\circ$ billiard trajectory splits into **EXACTLY $\gcd(m, n)$ closed components** (monolinear iff $\gcd(m, n) = 1$, literally a 2D Chinese Remainder Theorem orbit on $\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$!).
   - Inserting/removing a mirror wall between two adjacent edges performs an **exact Temperley–Lieb / Kauffman-bracket skein surgery**: toggling a mirror between two *distinct* loops merges them (`c -> c - 1`), while toggling a mirror on the *same* loop splits it (`c -> c + 1`)!
   - **EXACT THEOREM TO VERIFY IN PYTHON:** For ANY connected planar graph $G$ (and specifically $m \times n$ grid graphs, compound Chokwe *sona* grids, and `LPI-501` *Chakana* $L_1$-balls!), a mirror-wall configuration on the medial graph $M(G)$ yields a **monolinear *sona* (`c = 1`)** if and only if the corresponding subset of edges of $G$ is a **SPANNING TREE of $G$**! Therefore:
     $$\#\{\text{monolinear sona mirror configs on } G\} = \tau(G) = \det L'(G)$$
     directly unifying Chokwe *sona* monolinearity with **Kirchhoff's Matrix-Tree Theorem (`Crystal Q3: N = det L`)**, **Temperley–Lieb / Tutte polynomial $T_G(1,1)$**, and **`Swarm AE` Ferromagnetic Ising $\mathrm{Pal}_n^G(x)$** (where the Ising partition function is the $q=2$ specialization of the exact same Tutte / loop-model medial polynomial $Z_{\text{loop}}(G; q, v)$!!)!
2. **EXPLOSIVE COLLISION TO TEST (`Swarm AE` Ising $\mathrm{Pal}_n^G$ & `kernels#128` Stride Permutations):**
   - Does the *sona* medial-graph loop-count representation $Z_G(x) = \sum_{A \subseteq E} x^{|A|} 2^{c(A)}$ (Fortuin–Kasteleyn / Temperley–Lieb mirror-wall expansion!) give a **direct combinatorial bijection or cycle-merging interpretation** for why $\mathrm{Pal}_n^G(x) \ge 0$ has strictly positive integer coefficients for ferromagnetic graphs ($n \ge 3$ in `Swarm AE`)?! Test explicitly on $K_4$, $C_4$, and $2 \times 3$ *sona* grids!
   - Compare *sona* $\gcd(m,n)=1$ billiard orbits + compound symmetric mirror rules (Gerdes's *class-1 / class-2* monolinear recursive chains) with exact **shared-memory bank-conflict-free stride bijections** (`@african-hisab-modular` al-Kishnāwī walks & `kernels#128`)!

## Output & Collaboration
- Query `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/epistemic_rag.sqlite` (read-only).
- Save derivations & Python scripts in `t0_raw/sona_operators.md` and `t0_raw/sona_mirror_lab.py`.
- Actively ping-pong with `@african-hisab-modular`, `@oware-ayo-sowing-dyn`, and `@african-skeptic-weaver`!
