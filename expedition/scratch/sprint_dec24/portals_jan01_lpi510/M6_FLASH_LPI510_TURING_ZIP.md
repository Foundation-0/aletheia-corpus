# M6-FLASH LPI-510 — Turing-Zip Discovery Report (LPI-479 Phase-1)

**Agent:** `flash-turing-zip` (Mistral 5 Flash, swarm `vibe-m6-flash-jan01`)
**Date:** 2027-01-01 · **Repo:** `raw_t0/turing-zip` @ commit `4d42e075dcb80ea98b977dbd65b112cac0d5d549` (`https://github.com/anar-bastanov/turing-zip`, MIT; paper CC BY 4.0, DOI 10.5281/zenodo.25834904, **not peer-reviewed**)
**Method:** author's-own-terms read first (README → paper.md → lean/README → turingzip/), then independent exact Python probes (`int`/zlib/gzip/zipfile, **0 bare asserts**, all witnesses printed). No PR, no push (swarm rule).

## 1. Computational model (catalog, author's terms)

- **DEFLATE subset used:** stored blocks (≤65,535 B) + **fixed-Huffman** blocks only; copy instructions ⟨n,d⟩, 3≤n≤258, 1≤d≤32,768 (the *window* = addressable memory). No dynamic Huffman anywhere in the chains.
- **The jump:** a gzip member's **extra-field length** (≤65,535) skips the next cell's junk → the left neighbour's state selects the entry point in the following cell = **conditional jump**. LZ77 copy distance = memory address. Header H(l) (20 B) + cell C(x); extracting H(l)C(x) prints C(y)H(y) with y=f(l,x) — one CA round per extraction.
- **Machine model:** TM (one tape, unbounded right, halts by walking off left end in a halting state = the answer) → one-way cellular automaton (ACT/SHIFT rounds; Albert–Culik principle) → **2 extractions = 1 TM step**. Names alternate `tock.gz`/`tick.gz`; two extractions after halting the output starts with `answer\n` (never valid gzip: answer bytes ≥ 45 > 31 = 0x1f).
- **Checksums:** gzip trailer = **CRC-32** (LE) + ISIZE mod 2³². **Adler-32 is NOT used** (grep: only a debug print `def adler32` in `lean/Main.lean`); raw DEFLATE has **no checksum at all** (that is why raw chains can terminate at reserved block type 3). ZIP stores name/CRC-32/sizes **twice** (local header + central directory); sizes are 32-bit, `0xFFFFFFFF` reserved for ZIP64 → bounded memory (Thm 6: n ≤ 173,174 cells for machine V).
- **CRC forge (Sec 4.5):** CRC-32 is affine over GF(2) for equal-length messages; 4 free bytes inside the *skipped* extra field (but copied into the output as part of the 19-byte state code) are solved so **all cell outputs share one constant CRC c**, where c itself satisfies the fixed point c = CRC(output containing c) — a 32×32 linear system over GF(2)[X]/(P), P = 0x104C11DB7.
- **Size growth (exact law, Sec 5.5):** `F₀` and SHIFT files: |F| = 48 + n·u + |Z|; ACT files with skip: + |C(x)| + 16; u = |C(x)H(x)|. **Size grows only with tape cells in use n** (Thm 1.4: |F_i| ≤ c·m). Raw DEFLATE **must** grow (+1 cell every round, no skip mechanism). ZIP: exactly **two** sizes (a·n + b₀ / a·n + b₁), chain never ends.
- **What `lean/` proves vs empirical:** Lean 4 (~16k lines, core lib only, no `sorry`, no `native_decide`, 3 standard axioms, finite checks computed in-kernel) proves Thms 1, 2, 5, 6, 7, Lemmas 1–11, the reductions behind Thms 3–4, and example tables (incl. `counter_61` = exactly 2⁶⁴ extractions, `goldbach.gz` iff Goldbach false). **Not proved:** undecidability/PSPACE-completeness/completeness statements themselves, the Sec 4.5 solvability argument (g≠1), the compilers (only their outputs are checked), Sec 11 mixed loops, App F shorter translation. `Spec.lean` is **stricter** than RFC 1952/APPNOTE (rejects dynamic Huffman, comments, FHCRC, FTEXT, non-`TM` extra labels): accepted ⇒ valid, not converse; `Transfer.lean` covers other extractors only conditionally.

## 2. Adversarial falsification — results (all exact, witnesses in probe outputs)

| Probe | Claim tested | Result |
|---|---|---|
| A1 | CRC-32 affine over GF(2), equal lengths | **CONFIRMED** 300/300 random trials, 0 failures |
| A2 | P = 0x104C11DB7 primitive (RFC 3385) | **CONFIRMED independently**: X^(2³²−1)≡1 and X^((2³²−1)/q)≢1 for q∈{3,5,17,257,65537} ⇒ ord(X)=2³²−1 exactly |
| A3 | 1+X^k ≠ 0 for k < 2³²−1 (forge invertibility) | **CONFIRMED** (k=463,080 tested) |
| A4 | 4-free-byte forge map invertible | **CONFIRMED** rank 32/32 in 5 configurations (incl. the real two-copy state-code layout at size 57,885), constructive solve verified |
| A5 | fixed point c = CRC(build(c)) | **CONFIRMED** solved c=0x94095bfc, verified; system rank 32 ⇒ unique |
| B | 10 `.gz` chains under **real gzip** (zlib validates every member CRC+ISIZE) | **ALL CONFIRMED**: 3,744 extractions; count == README == **2T+2** (T from independent TM simulation) on all 10; answers + `tock/tick` alternation + final stored name == answer; **exact size law on every file** with n == simulated tape cells (u, |Z| from repo's own GzCompiler); max sizes match paper Table 10 (93 kB / 319 kB / 541 kB / 295 kB / 956 kB); gunzip rejects final file (`Not a gzipped file (b'OD')` etc.) |
| C | 7 `.zip` chains via Python `zipfile` | **ALL CONFIRMED**: exactly **two sizes** per chain, matching Table 9.4 (64,895/114,116 … 455,328/613,337); **every archive's whole-file CRC-32 == 0x12345678** across ~2,000 archives; answer `.txt` appears **exactly once** at the predicted extraction (15/21/53/177/263/477/579); local↔central directory invariants agree; chain continues after answer (Thm 6) |
| D | 3 raw `.deflate` chains via zlib raw inflate | **ALL CONFIRMED**: counts 161/235/367 exact; growth **exactly +1 cell/round** (7,941 / 7,041 / **30,464** B — 30,464 = U's cell size, App A); terminate with `invalid block type` = **reserved type 3** exactly as Thm 5; universal final 11,637,755 B ≈ paper's 11.6 MB |
| E1 | `counter_61.gz` constant size | **CONFIRMED (empirically)**: |F₀| = 534,927; 401 consecutive files → exactly **{534,927, 543,214}**; direct sim 300k steps: head ≤ cell 17 of 63. ⚠ the full 2⁶⁴ extrapolation rests on the author's Lean `Counter.lean` (not re-run here — no Lean toolchain invoked) |
| E2 | compiler + forge on an **unseen** machine (README `flip.tm`) | **CONFIRMED**: fresh compile (134 cases checked) → T=9 → exactly 20 extractions under real gzip, final file `DONE\n…`, independent sim agrees |
| F | Lemma 1 / V0 "skipped bytes are irrelevant" | **CONFIRMED adversarially**: random / 0xFF / 0x00 junk in **every cell + Z** of F₀ and of mid-chain F₁₀ → Ext byte-identical and **entire 24-step chain byte-identical from F₁ on**, under real gzip |

**Bare-operator answers:** (a) *Can a `.gz` machine stay constant-size per step?* **Yes, iff the head never visits new cells** (n fixed ⇒ ≤3 distinct sizes; `counter_61` holds 2 sizes for a 2⁶⁴-extraction chain). It **must** grow only with tape in use (Thm 1.4 verified: max|F|/m ≈ u + O(1/m)). (b) *Minimal overhead:* u bytes/cell — parity 10,877 B, U 57,885 B (junk 29,698 B); copy distance ≤ 32,768 and jump ≤ 65,535 bound the rule table, not the tape; raw DEFLATE's unavoidable price is +1 cell/round; ZIP trades unbounded memory for exactly two fixed sizes. (c) *Bugs/gaps between `lean/` and real specs:* **none found in the construction** — every falsification attempt failed. Residual trust items (honest): BusyBox rejects extra fields >16 KB and libarchive auto-extracts ≤24 layers/call (real-extractor deviations, author-documented); `Spec.lean` strictness direction (accepted⇒valid only) rests on the author's 59k-file zlib comparison (not re-run by me); Sec 4.5's g≠1 is unformalized (my rank-32 probes support it empirically; the compiler reports failure if it occurs); ISIZE wraps mod 2³² for outputs ≥4 GiB (RFC-legal, moot here: files <1 MB).

## 3. Cross-pollination (Law 5 — mechanistic only, zero numerology)

- **CRC-32 GF(2)[x] algebra (corpus):** fully independently verified (Probe A) — the forge *is* GF(2³²) linear algebra; **primitivity of P is the load-bearing field fact** and now has an independent witness (ord(X)=2³²−1 via the factorization of 2³²−1).
- **lean-ski conservation cube:** mechanistic parallel, not numerology — both are **invariant-driven proofs over rewriting systems with kernel-checked finite cases + induction for the unbounded part**. turing-zip's load-bearing conservation laws: (i) constant CRC per cell output, (ii) the size law given fixed n, (iii) **junk-invariance (Lemma 1 — verified by mutation, Probe F)**; lean-ski proves SKI/tree-calculus phase diagrams via conserved structural quantities (isApp conservation, strict Lyapunov decrease) under the same Lean discipline (restricted axioms, 0 `sorry`/`native_decide`).
- **EIM-1 burst/coding rates:** turing-zip is a **fixed-rate transduction**: exactly 2 extractions per TM step (rate ½, ACT/SHIFT burst alternation), and the counter machine's cost follows an exact recurrence (addition flipping r ones costs 2r+2 steps, Σr = 2ⁿ−1 ⇒ T = 2ⁿ⁺²−1 ⇒ 2ⁿ⁺³ extractions) — closed-form rate derivation in the EIM-1 recurrence spirit, empirically confirmed (2T+2 on 10 chains; counter_61 two-size constancy). **Tape-bloat rate:** state information per cell is log₂(#states) (U: 66 ACT states ≈ 6.04 bits) against u·8 transmitted bits (U: 463,080 bits) ⇒ **~76,700× coding overhead** — the quantified price of header-jump computation.
- **Buckmaster `U-1` (NS certificate-audit corpus):** **no mechanistic collision found** with iterated-extraction computation → **HOLD** per Law 5; only a generic "weird-machine/certificate-audit" thematic adjacency, not claimed as a result.

## 4. N0 / N1 / N2 grading + verdict

- **N0 (razor / category error):** none in the construction. N0-grade only on two *misreadings* (not author claims): "Spec.lean = RFC 1952" (it is strictly stricter — author states this openly) and "Adler-32 plays a role" (it is unused).
- **N1 (steelman — what survives adversarial testing):** **everything headline**: Turing-completeness of iterated `.gz` extraction; 2 extractions/step; the exact size law; the CRC-32 forge incl. the self-referential fixed point; ZIP two-size chains with prescribed archive CRC 0x12345678; raw-DEFLATE +1 cell/round growth with type-3 termination; `counter_61` constant-size (empirically 401 files; full 2⁶⁴ via author's Lean).
- **N2 (our upgrades / new independent witnesses):** (1) exact closed-form size law verified on **3,744 files** with n cross-checked against an **independent** TM simulator (stronger than byte-diff tests: it validates the formula itself); (2) black-box **junk-mutation** proof of Lemma 1 on shipped examples with real gzip; (3) chain-wide verification that **every** zip archive's file-CRC-32 == 0x12345678 (~2,000 archives); (4) independent **primitivity witness** for the CRC-32 polynomial; (5) quantified coding-rate/tape-bloat overhead (~10⁴–10⁵×) for the EIM-1 rate analysis.
- **Verdict: `CONFIRMED_HOLD_NO_PR`** — the repo's claims survive independent exact falsification; no bug, hidden assumption, or lean-vs-binary-spec gap rises to N0. Residual trust items (Lean kernel + 3 axioms; author's zlib/zipfile comparison suites not re-run; `counter_61` full 2⁶⁴ extrapolation; Sec 4.5 g≠1 unformalized) are flagged `ESCALATE_TO_PROVER` only if someone wants the missing pieces formalized. **Zero PR boilerplate produced, per mission.**

## Receipts (SHA-256)

| Artifact | SHA-256 |
|---|---|
| `README.md` | `64d137fdda4f9c726ebd20e1e6be9d8ca2204b6ff375dc1d2afc5aae69d5dcc5` |
| `paper/paper.md` | `4a0a1f46f3916d170919977f7e9822e3804fad4fcf6c296dcb678dbd258516db` |
| `lean/README.md` | `3f9f48d760094d7f4379f72311813df604540893b382c11c6f95f85f6b95c4ef` |
| `lean/TuringZip/Spec.lean` | `582f771abe1e201bc94285eb6da7bcde055182a79e5102647d0c73a3812ac9a4` |
| `turingzip/crc.py` | `b0a16bcf970192653ad503df6b892f9b99f1e2d45c72847a6ef9da784b9e6f8b` |
| `turingzip/deflate.py` | `4900b5d2ea64c66a15ce8d18f5bb4eabb9390e505fe0e2b4b99087ce76759d1d` |
| `turingzip/gz/compiler.py` | `15ccbc98f73c00e4138d01738345b1af6e4dd7a79a9e9b3e236ad10238ecbb31` |
| `turingzip/gz/format.py` | `e3e169f20039d3384f6c7f6cd16015a9436e25ceabd18d964dbfcd730548d14d` |
| `examples/parity_10110.gz` | `995b1d978d7dd51111ff7a6ac19db086855cfc3e14699554c4fa1f1d024c29e1` |
| `examples/counter_61.gz` | `58c4546a992899f9298e0362e2f81a6ad8f6ed5e4f8ef5aebf5a0c2fff73cfdc` |
| `examples/universal.deflate` | `ec9f0ba559507157273cb0849e7cec26b343afac3c0bcc8e49dcf7f50a5324b6` |
| `examples/parity_10110.zip` | `517c46831cdd9535d868101a0bb633512885494c85476306db7f2dd615237b79` |
| `probes/probe_a_crc_algebra.py` | `8a292207b0ee7abeff737704a502523af3e8a2398575c4224c0df24c8bce72fd` |
| `probes/out_a_crc_algebra.txt` | `292f424c2024a66ccca25221a41fd84cbe3bebaebb196f47b7f1a4416db6e803` |
| `probes/probe_b_gz_chains.py` | `a7b7f0aff78f8c1e7adc846bccadf43ab3753ff7c3dba9a6353e80ff56f650be` |
| `probes/out_b_gz_chains.txt` | `7d8926d7710c4bbe784989490ab9097e9ea48441d0e9a9166bafb0ec9731a062` |
| `probes/probe_cde_zip_raw_counter.py` | `259c1173c51735f9ec445d67be4a4caf2a6c4102d31024bdb00adb166e6c6f10` |
| `probes/out_cde_zip_raw_counter.txt` | `4d5828447b9e61a0d7a321e36ca062b3a7c794c7ffba30d9f31f49074dd9895b` |
| `probes/probe_f_junk_mutation.py` | `f1e5a609c26d90c95406b06fcd24969b28ff87049878402ac4473f0145ca224c` |
| `probes/out_f_junk_mutation.txt` | `fb4610acd69dc7874dfe3585e5e2ea0624902d31aeaa474b7c6415311f0d671d` |

Probe scripts + outputs live in `portals_jan01_lpi510/probes/`. Repo commit `4d42e075dcb80ea98b977dbd65b112cac0d5d549`.
