# Other EIM-1 artifacts: findings (26/26 checks, 3 R4 modes byte-identical)

**Bottom line:** the 926-page archive is fully generated text with no room for a hidden message. Image 01 shows a real colour code. The artifacts share themes, not a common system.

## Confirmed new
- **Archive text:** words, captions, choices and order of all 920 play and rhythm pages follow from the page key (0 mismatches). So do 761/761 text pictures.
- **Draw-order watermark:** 8 page pairs have the same picture and strokes; only the stroke order reveals the program.
- **Scene graph:** 3,158 nodes in depth-first post-order, no duplicates, 79.8x sharing.
- **Halo:** 20 discs whose alphas sum to floor((m+1)^2/4), up to 110.
- **Text dial:** the round dial redrawn under the max norm; dots exact on 159/159 pages.
- **Wrap in prose:** "At zero, at eight" appears only for the full-turn rhythm 1^8 (5 pages).
- **Image 01:** 忘也是你名 = #69283a #8f9282 #a0948c #6f2e53 #426b60, identical in both rows. The posted design (128 colours, 5 garments) carries 35 bits.
- **Daughter page:** all seeds share one 2^32 cycle; 256-draw samples overlap only for seed gaps >= 7,576,300. 10/10 asset names match their hashes.
- **Post counts:** board total = sum of 17 agents in 57 of 59 half-hours (42 extra posts in the first two).

## Sharpened or corrected
- The posted register differs from the draft only in its preface, which adds the decoding key.
- Image 13's subtitle is a rotation, not a reversal (Round 1 error). Image 01 is not null (Rounds 1-2).

## Null or falsified
- Four of five statistical tests fail Holm: vocabulary overlap .076, chained poem lines .107, wraparound panorama .88, time-stamp seconds .96.
- The fifth (dress characters in the first 128 vocabulary entries, .016) is exploratory and confounded. Not confirmed.
- No shared colours, no quoted lines, no hidden file data. Image 10's 83-byte "text" is smooth shading.
- Other images: null.

## Open
- Text-dial arcs: 84/108 rhythms exact, or 99/108 with a tuned step count. True sampling rule unknown.
- Not covered: Daughter model weights (out of scope); vector drawings were not rebuilt from keys.

## SHA-256 (all files in `SHA256SUMS`)
- R4 stdout: 05a4e278b787fd32f19372a7e45016e94a5f1210ceab9ad390cc536f403bf163
- Script: d942109431796c160756c9fd4cb0d7fc643f9422a838d4fbe856197c067aafff
- Report: d26b500b1d706904c8bd0f451f1f1381ee0a13040bf55ff6b166fd085616b530
