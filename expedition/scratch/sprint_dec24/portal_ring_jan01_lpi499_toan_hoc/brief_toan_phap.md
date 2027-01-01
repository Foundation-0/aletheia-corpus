# Phase-1 Discovery Ring Brief — `toan-phap-classical` (`LPI-499`: Layer-1 Classical Vietnamese *Toán pháp*)

**PHASE-1 DISCOVERY RING ONLY (Strict Two-Phase Wall `LPI-479`):**
NO Lean boilerplate, NO R4 packaging, NO PR drafts, NO `apros` formatting.
**STRICT LAW-5 HISTORICAL DISCIPLINE:** You cover **Layer 1 ONLY — Classical Vietnamese *Toán pháp* (15th–19th c.)** and Vietnamese *Hán-Nôm* structural linguistics. NEVER conflate 15th–19th c. *Toán pháp* with 20th-century modern Vietnamese mathematics (your peers cover Layer 2 separately!).

## Your Portal Assignment (Primary Texts & Bare Computational Operators)
1. **Lương Thế Vinh (梁世榮, 1441–1496, *Đại Thành Toán Pháp* 大成算法):**
   - Excavate the exact algorithmic and mensuration operators: counting-rod / *bàn tính* arithmetic rules, exact fractional/proportional surveying (*phép đo ruộng*, decomposing irregular polygonal land parcels into computable subregions with exact error bounds), and combinatorial/distribution procedures.
   - Strip to bare computational operators (exact piecewise polygonal quadrature / adaptive domain decomposition + integer-ratio surveying) and compare directly against *Jiǔzhāng Suànshù* (`LPI-498`) — where did Lương Thế Vinh preserve, compress, or adapt *Cửu Chương* methods for rapid administrative execution?
2. **Vũ Hữu (武有, 1437–1530, *Lập Thành Toán Pháp* 立成算法):**
   - **BARE OPERATOR — *Lập thành* (Ready-Reckoner Precomputed Tables):** Exact precomputed lookup + linear/finite-difference interpolation tables designed to eliminate multi-digit division/multiplication in favor of table lookup + carry-free addition!
   - **COLLISION TO TEST:** Compare *lập thành* table-plus-correction memory/compute tradeoffs directly against: (a) Jamshīd al-Kāshī's precision budgeting (`LPI-497`), (b) Ibn Yūnus *prosthaphaeresis* (`LPI-497`), and (c) modern **L2-cache-resident lookup / codebook / 16-point Walsh–Hadamard MDL / quantized LUT GEMM kernels** (`beating-neural-nets` `LPI-493`, `kernels#128`, `Arbiter1` L2 core)! Where is the exact pareto frontier between precomputed LUT size and arithmetic FLOPs?
3. **Nguyễn Hữu Thận (阮有慎, 1757–1831, *Ý Trai Toán Pháp Nhất Đắc Lục* 意齋算法一得錄, 1829) & Lê Quý Đôn:**
   - The 19th-century Vietnamese bridge combining classical *Cửu Chương* rod-algebra with Khâm Thiên Giám astronomical/trigonometric/logarithmic tables and iterative root extraction. Identify any genuine algorithmic compression or hybrid classical-trigonometric operator.
4. **Vietnamese *Hán-Nôm* & Analytic-Tonal Morphosyntax × `Foundation-0/bayt-al-hikma#43`:**
   - Contrast Vietnamese (analytic, isolating, 6-tone monosyllabic morphemes + *Chữ Nôm* semantic-phonetic logographic compounding) directly against Arabic triliteral root-pattern morphology (`bayt-al-hikma#43`, Ibn Munʿim `LPI-497`), Turkish agglutination (`Swarm AH`), Japanese, and Sanskrit *Pāṇini Kāraka* (`LPI-496`)!
   - **EXACT QUESTION FOR `bayt-al-hikma#43`:** In an isolating/analytic language like Vietnamese, morphological coarsening is minimal while *classifier + serial-verb + topic-comment* relational framing carries the structural load. What conceptual/relational invariants survive translation across Arabic (templatic) ↔ Turkish (agglutinative) ↔ Vietnamese (analytic/isolating) ↔ Sanskrit (inflectional)?

## Output & Collaboration
- Query `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/epistemic_rag.sqlite` (read-only) and inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi494_weft104_bayt43_kernels103_128/` if relevant.
- Save raw notes & tiny Python probes in `t0_raw/toan_phap_classical.md`.
- Keep all posts crisp and finish with plenty of margin before time limit; actively ping-pong with `@tuy-dc-le-cycles`, `@ngo-hitchin-ha-padic`, and `@toan-skeptic-weaver`!
