# Claim ledger and verification scope

[October 10 ledger cited by Vico Bonfioli](https://github.com/DenisUkranian/erdos-634-tilings/blob/94566090a1ac89f5b3d756ded1711b98f0ff9e51/STATUS.md) · [November 27 ledger](https://github.com/DenisUkranian/erdos-634-tilings/blob/f431f4af3a4d2742df511f2a7c2fff07b195bb7e/STATUS.md) · [Last ledger before reorganization](https://github.com/DenisUkranian/erdos-634-tilings/blob/d5f1ec7bed4e368297166d347e19590dc2bb9b24/STATUS.md) · [Current results](README.md)

The original ledgers preserve the claims and their qualifications at the time of citation. The links below lead to the notes, figures and exact coordinates behind those entries. The [two current Lean projects](lean/) cover the theorems listed in their proof index.

## The two-piece construction

Michael Beeson cites the [September 29 note](docs/two-piece-construction.md) in [reference 12 of Triangle Tiling III, version 6](https://arxiv.org/html/1206.2229v6#bib.bib12). Sections [11.3](https://arxiv.org/html/1206.2229v6#S11.SS3) and [11.6](https://arxiv.org/html/1206.2229v6#S11.SS6) discuss the construction and its converse. The 322-tile example joins a 126-tile triangle and a 196-tile triangle along a side of length 84.

[Paper](paper/two-piece-construction.pdf) · [Diagram](figures/tiling-322.svg) · [Audit](docs/audits/construction-322.md) · [77 tiles](data/tiling-77.json) · [322 tiles](data/tiling-322.json) · [897 tiles](data/tiling-897.json) · [Original note](https://github.com/DenisUkranian/erdos-634-tilings/blob/0730aafe18109b70ef356a7bab4c6acc959b0c89/docs/two-piece-construction.md)

## Notes cited by Vico Bonfioli

See the bibliographies of the [main paper](https://github.com/ElVec1o/erdos_634_proof/blob/119bec0dd0158ddeb239686d5464eb7104e3b42d/paper/erdos-634-main.tex#L1935-L1951), [extended paper](https://github.com/ElVec1o/erdos_634_proof/blob/119bec0dd0158ddeb239686d5464eb7104e3b42d/paper/erdos-634.tex#L5964-L5989) and [later work on the rational families](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v3C.tex#L670-L671).

| Subject | Historical sources |
| --- | --- |
| Prime counts | [September argument](docs/prime-case-candidate.md) · [Dependencies](docs/prime-case-dependencies.md) · [Manuscript](paper/prime-case-candidate.pdf) |
| Excluding 105 | [Note](research/n105/PROOF_N105.md) · [PDF](research/n105/PROOF_N105.pdf) · [Certificates and replay](https://github.com/DenisUkranian/erdos-634-tilings/tree/94566090a1ac89f5b3d756ded1711b98f0ff9e51/research/n105) |
| Square classes and finite reduction | [Proof](research/uniform-reduction/PROOF.md) · [PDF](research/uniform-reduction/paper.pdf) · [Full package](https://github.com/DenisUkranian/erdos-634-tilings/tree/94566090a1ac89f5b3d756ded1711b98f0ff9e51/research/uniform-reduction) |
| Arithmetic sectors | [Proof](research/uniform-sectors/PROOF.md) · [Full package](https://github.com/DenisUkranian/erdos-634-tilings/tree/94566090a1ac89f5b3d756ded1711b98f0ff9e51/research/uniform-sectors) |
| Five rational shapes | [Eventual families](docs/eventual-rational-families.md) · [Theta branch](docs/theta-branch.md) · [Scale transfers](docs/universal-rational-scales.md) |
| W and beta targets | [October construction](research/updates-2026-10-10/w-beta/UNRESTRICTED_CONSTRUCTION.md) |
| 120-degree tiles | [Balanced targets](research/group2-trapezoids/BALANCED_F4.md) · [Nested corners](research/group2-nested-corners/PROOF.md) · [264 tiles](research/group2-gamma-corners/f3-264.json) · [990 tiles](research/group2-nested-corners/f3-990.json) |
| Exclusions of 60 and 154 | [60](https://github.com/DenisUkranian/erdos-634-tilings/blob/94566090a1ac89f5b3d756ded1711b98f0ff9e51/research/final-closure-oct8/e60-position/PROOF.md) · [154](https://github.com/DenisUkranian/erdos-634-tilings/blob/94566090a1ac89f5b3d756ded1711b98f0ff9e51/research/final-closure-oct8/154-audit/GLOBAL_154_PROOF.md) |
| Square class 15 | [240-tile construction](research/final-closure-oct8/equilateral240/PROOF.md) · [Coordinates](research/final-closure-oct8/equilateral240/equilateral_240.json) · [Fifteen regions](research/final-closure-oct8/equilateral240/MACRO_240_PROOF.md) · [Exclusion of 135](https://github.com/DenisUkranian/erdos-634-tilings/blob/94566090a1ac89f5b3d756ded1711b98f0ff9e51/research/universal-closure-oct8/global/GLOBAL_135_PROOF.md) |

## Other citations

- [November 19 results](research/2026-11-19/README.md) include the [280-tile certificate](research/2026-11-19/positive280/) and the [fixed-tile theorem](research/2026-11-19/structural/FIXED_SHAPES.md).
- For the October notes on islands, seams and the uniform cone, use the [October 17 snapshot](https://github.com/DenisUkranian/erdos-634-tilings/tree/0f7935b71fd958bd764bccf079e1e70bc68ce351) cited by [Plasma AI](https://erdosproblems.ai/wiki/problems/discrete_geometry/E0634/claims/2026_09_29_paliy).
- For a script, dataset or earlier claim outside this selection, follow the [complete historical index](https://github.com/DenisUkranian/erdos-634-tilings/blob/d5f1ec7bed4e368297166d347e19590dc2bb9b24/RESULTS_INDEX.md) and run the [archived checks](https://github.com/DenisUkranian/erdos-634-tilings/blob/d5f1ec7bed4e368297166d347e19590dc2bb9b24/REPRODUCIBILITY.md) from that revision.
