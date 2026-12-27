VERDICT: PASS

Each of the four regenerated certificates matched byte for byte across Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`). The independent verifier accepted all four with pins on and off.
All modes reported SHA-256 `3ab54e9baee0c6b0c79f02f9a8db5209f869c726292e2c97d0a7fe735fefb8fa`.
Pinned output SHA-256 was `fd23c18702c09c9229c23ec4a4b0d3076d339d3b6e06696454e0edbe188dcb66`.

The verifier checked 165 tubes, 144393 steps, 433179 differential inequalities and 1306233 coefficient bounds across four proofs. All 27 cells cover the box with disjoint interiors.
Each mode killed 697/697 distinct input edits for the exact expected reasons with pins off and on, plus 41/41 checker faults (738/738 overall). All 9 positive and 16 negative controls and the cache edit passed.

The freeze bound now uses an attained upper curve sample. The standard resistance sweep now uses only blackouts. Storage bounds and direct payload failures support the conditional energy ceiling.
The suite now checks file bytes twice, rejects duplicate inputs and tests cached proofs against in-place edits. The parser rejects exponent strings before rational conversion.

The syntax tree scan found no floating-point arithmetic, bare assertions or shared engine definitions. The only math import is integer lcm. No home directory paths or bytecode caches remain.
Both 40-line documents passed the strict duplicate and prose checks with zero failures and zero warnings.
SHA256SUMS covers 9 files. All 9 passed `sha256sum -c SHA256SUMS`.
