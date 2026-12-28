# 64 strict lower bounds for covering codes

27 December 2026. The results cover 53 mixed spaces and 11 uniform spaces. None repeats any of the 116 excluded cases.
The arrows give the published lower bound and the proved lower bound. No upper bound, exact minimum or global priority is claimed.

## [Kéri’s mixed table](https://old.sztaki.hu/~keri/codes/mixed_tables.pdf)

Each pair gives (ternary positions, binary positions). All [53 bounds](deliverable/data/mixed.tsv) also exceed [van Lint and van Wee’s formula](https://pure.tue.nl/ws/files/1995874/353803.pdf#page=113).
The formula already improves the table in 30 of these cases.

| Radius | Table to proof |
| --- | --- |
| 2 | (3,11) 367→380, (4,9) 290→291, (5,4) 42→43, (6,8) 911→961, (7,6) 729→732 |
| 2 | (8,1) 99→100, (8,2) 167→168, (8,4) 555→557, (9,2) 422→424, (9,5) 2351→2504 |
| 2 | (10,1) 555→556, (10,3) 1894→1900, (10,4) 3247→3341, (11,1) 1436→1441, (11,2) 2528→2531 |
| 2 | (12,2) 6253→6689, (13,1) 8713→9020 |
| 3 | (1,11) 19→20, (3,11) 71→78, (4,9) 58→59, (5,9) 117→125, (6,7) 96→97 |
| 3 | (7,5) 74→75, (8,3) 57→58, (8,4) 93→94, (8,6) 259→277, (9,2) 72→73 |
| 3 | (9,4) 207→208, (9,5) 341→373, (10,3) 283→286, (10,4) 451→479, (11,1) 217→220 |
| 3 | (11,2) 365→367, (11,3) 600→617, (12,1) 470→471, (12,2) 802→821, (13,1) 1076→1186 |
| 4 | (2,12) 16→19, (4,9) 16→18, (4,10) 24→27, (5,7) 12→14, (6,6) 15→17 |
| 4 | (6,7) 23→26, (6,8) 37→39, (7,6) 28→31, (8,6) 57→60, (9,5) 72→78 |
| 4 | (10,3) 55→59, (10,4) 91→102, (11,2) 70→79, (11,3) 116→127, (12,1) 89→99 |
| 4 | (12,2) 149→158 |

## [Kéri’s large alphabet table](https://old.sztaki.hu/~keri/codes/6-21_tables.pdf)

Each triple gives (alphabet size, length, radius). All [11 entries](deliverable/data/uniform.tsv) have key m. The proof leaves four to six positions free.

- (7,9,4) 264→268, (8,7,3) 196→197, (8,10,5) 287→288, (9,10,5) 481→493
- (10,7,3) 451→454, (11,8,4) 374→376, (12,8,4) 513→520, (13,8,4) 684→706
- (14,8,4) 917→933, (15,8,4) 1181→1216, (16,8,4) 1507→1554

[Leaps in Bounds](https://leapsinbounds.org/families/covering-code/) lists uniform alphabets of sizes two to five. No gain is claimed there. See the [sources](deliverable/evidence/sources.json) and [analysis](deliverable/WHY_PEEL.md).

- Lean 4.37.1 imported only Init. Six general theorems and 64 instances have zero axiom dependencies. Both the warning-strict build and fresh replay returned 0.
- C++17 and all three isolated Python modes agreed byte for byte. Each rejected 15 corruptions. The largest sampled aggregate RSS was 896,680 KiB.

- The strict README check with verify_apros_gate.py and duplicate detection reported zero failures and zero warnings.
- All 22 checksums passed in place and after extraction. The SHA-256 digest of deliverable/SHA256SUMS is `3cd78f9b3daa1a4f5cb0d6f15c4d60c7fa9e754844ccfb374c1c6ef4da192b0a`.
