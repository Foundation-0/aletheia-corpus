# Exact FMM tensor obstructions package receipt

- Part I verifies the 12-term mixed integral cap for the fixed 48-term rational gauge orbit.
- All 4,096 multiplication entries and 256 pair witnesses agree. The pair graph has two complete bipartite components of sizes 16 and 8.

- Each component has 384 AAB and 256 ABB forbidden triples, with 576 witnessing words of each type. The A maxima by B count are 10, 8, 8, 8, 0, 0, 0, 0. Four size-12 sets per component survive the necessary tests.

- Part II verifies rank at least 15 over F₂ and ℤ for the 8 × 8 × 8 core and its ambient remainder. All 512 core entries and 4,096 embedding entries agree.

- Of 255 nonzero contractions, 72 are invertible. Sixteen subspaces cover 52 tight slices. The filters leave 89 eligible first factors and 6,216 candidate terms on 41 first factors of span dimension 6.
- The nonzero annihilator bytes are 19, 167 and 180. The byte-19 contraction has entry 1 at row 0, column 2.

- Live controls pass 28/28 source mutations across 14 pairs, 14/14 altered certificates per checker, 12 mathematical and 2 certificate-stage crash controls, and zero crashes counted as kills.
- All 58 guard controls pass, including 36 path, 9 manifest and 13 AST checks.

- Isolated, optimised and warnings-as-errors checks exit 0 with identical stdout and empty stderr in 13,740, 13,943 and 14,186 ms.
- Shared stdout SHA-256 `f311c061cb170d013a319bf7dfeda4ffc9961e00f755cc3ffed5e857f3a865df`.
- Read-only copy PASS in 14,234 ms with the same stdout digest and empty stderr.

- SHA-256 manifest 8/8 OK. apros 0 failures and 0 warnings. Exactly nine bundle files. PYCACHE=0.
