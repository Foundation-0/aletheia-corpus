# Affine planes of order q with r insertions and r restored cyclic shifts

| M(n,d) | Prior | Certified | Gain | (q,r) |
|---|---:|---:|---:|---|
| M(85,84) | 595 | 644 | +49 | (9,4) |
| M(259,258) | 3108 | 3828 | +720 | (16,3) |
| M(260,259) | 3108 | 3829 | +721 | (16,4) |
| M(261,260) | 2088 | 3830 | +1742 | (16,5) |
| M(262,261) | 2096 | 3831 | +1735 | (16,6) |
| M(363,362) | 2541 | 6482 | +3941 | (19,2) |
| M(364,363) | 2548 | 6483 | +3935 | (19,3) |
| M(365,364) | 3650 | 6484 | +2834 | (19,4) |
| M(366,365) | 2555 | 6485 | +3930 | (19,5) |
| M(369,368) | 5535 | 6488 | +953 | (19,8) |
| M(370,369) | 5535 | 6489 | +954 | (19,9) |
| M(531,530) | 7965 | 11618 | +3653 | (23,2) |
| M(532,531) | 7965 | 11619 | +3654 | (23,3) |
| M(533,532) | 6510 | 11620 | +5110 | (23,4) |
| M(534,533) | 6510 | 11621 | +5111 | (23,5) |
| M(535,534) | 8025 | 11622 | +3597 | (23,6) |
| M(536,535) | 8025 | 11623 | +3598 | (23,7) |
| M(537,536) | 8055 | 11624 | +3569 | (23,8) |
| M(538,537) | 8055 | 11625 | +3570 | (23,9) |
| M(539,538) | 8085 | 11626 | +3541 | (23,10) |
| M(540,539) | 8085 | 11627 | +3542 | (23,11) |

The scan covered 587 lengths with zero overlap. Prior uses the best bound found in the cited sources, including 6,510 at 533 and 534. Global priority remains open.
Lean 4.37.1, Init only. `lake build --wfail` took 6.75 s and `leanchecker --fresh -v Records` took 53.50 s. Peak RSS was 678,944 KiB. All 55 `#print axioms` reports gave zero axioms, including the 21 bounds.

C++17 replay matched every byte. Both Python verifiers matched in all three modes over 171,098 rows and 831,036,714 pairs per pass. All 882 tamper tests rejected the input.
The strict apros gate with duplicate checks gave 0 failures and 0 warnings for four public Markdown files.

SHA256SUMS lists 44 files. Both checks returned 0 and extraction matched byte for byte.
Manifest SHA-256 `e756750048448d8b9e5ecb7f63b562c552a79f05be4d7c80d3c45a522162a9e1`
Archive SHA-256 `62c141dd696a49f1ca02a3cac4831a43ab18778538e3f52628b0094ef71de328`
