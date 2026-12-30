| control: unmodified P07 | accepted | accepted |  |
| tiny violation L+1e-12 (spectrum) P04/tet | rejected | rejected | negative pivot |
| tiny violation L+1e-12 (spectrum) P07/hour | rejected | rejected | negative pivot |
| tiny violation L+1e-12 (spectrum) H03/tri | rejected | rejected | negative pivot |
| tiny violation L+1e-12 (spectrum) F04/tet | rejected | rejected | negative pivot |
| tiny violation L+1e-12 (spectrum) S00/star | rejected | rejected | negative pivot |
| L+1e-12 on non-saturated P10 (still true; digest gate) | rejected | rejected | proof D |
| non-symmetry permutation generator (P10) | rejected | rejected | symmetry |
| 3-cycle (non-involution) split generator (P10) | rejected | rejected | symmetry |
| false bound + extra split [0, 1, 2, 3, 4, 6, 5] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 1, 2, 3, 5, 4, 6] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 1, 2, 3, 6, 5, 4] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 1, 3, 2, 4, 5, 6] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 1, 3, 2, 4, 6, 5] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 1, 3, 2, 5, 4, 6] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 1, 3, 2, 6, 5, 4] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 2, 1, 3, 4, 5, 6] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 2, 1, 3, 4, 6, 5] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 2, 1, 3, 5, 4, 6] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 2, 1, 3, 6, 5, 4] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 3, 2, 1, 4, 5, 6] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 3, 2, 1, 4, 6, 5] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 3, 2, 1, 5, 4, 6] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 3, 2, 1, 6, 5, 4] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 4, 5, 6, 1, 2, 3] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 4, 6, 5, 1, 3, 2] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 5, 4, 6, 2, 1, 3] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 5, 6, 4, 3, 1, 2] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 6, 4, 5, 2, 3, 1] (P07) | rejected | rejected | negative pivot |
| false bound + extra split [0, 6, 5, 4, 3, 2, 1] (P07) | rejected | rejected | negative pivot |
| false bound + non-commuting gens as split (P07) | rejected | rejected | negative pivot |
| ldl: zero pivot, nonzero trailing entry (row 0, col 2) | rejected | rejected | nonzero null row |
| ldl: Schur zero pivot with nonzero coupling | rejected | rejected | nonzero null row |
| ldl: negative pivot | rejected | rejected | negative pivot |
| ldl: PD control | accepted | accepted |  |
| breathing A<->B swap via inversion of cluster (B05 tree) | rejected | rejected | infinite cover |
| breathing coupling B=1/2 -> 1/5 in couplings (B05) | rejected | rejected | couplings |
| inactive J2 shell leak +1e-6 (P10) | rejected | rejected | infinite cover |
| image_weight metadata 1/12 -> 1/6 (P10) | rejected | rejected | cover metadata |
| all term weights doubled (multiplicity x2) | rejected | rejected | infinite cover |
| off-lattice cluster site (P04) | rejected | rejected | lattice site |
| ring amplitudes all zero (normalisation) | rejected | rejected | ring spin |
| ring amplitudes break spin-reversal (one-point != 0) | rejected | rejected | ring spin |
| ring amplitudes scaled x2 (same state; should pass) | accepted | accepted |  |
| upper endpoint lowered by 1e-12 | rejected | rejected | upper |
| dimer t = 2 (outside [0,1]) | rejected | rejected | trial |
| fcc trial pattern neel (wrong orientation) | rejected | rejected | fcc trial |
| lower raised above upper (H03) | rejected | rejected | sandwich |
| rational('+1/2') | rejected | rejected | rational syntax |
| rational('1/2 ') | rejected | rejected | rational syntax |
| rational('1_0') | rejected | rejected | rational syntax |
| rational('1/0') | rejected | rejected | rational syntax |
| rational('-0') | rejected | rejected | rational form |
| rational('2/4') | rejected | rejected | rational form |
| rational('0x10') | rejected | rejected | rational syntax |
| rational('١') | rejected | rejected | rational syntax |
| rational('-3/4') | accepted | accepted |  |
| JSON with -0.0 float | rejected | rejected | noninteger JSON number |
| JSON with 1e400 | rejected | rejected | noninteger JSON number |
| JSON with Infinity | rejected | rejected | noninteger JSON number |
| JSON BOM prefix | rejected | rejected | malformed JSON |
| JSON trailing whitespace | rejected | rejected | canonical JSON |
| JSON 5000-digit integer | crash | crash | ValueError: Exceeds the limit (4300 digits) for integer stri |
| R4.json tampered, manifest NOT resealed -> verify | rejected | rejected | {"error":"hash","status":"invalid"} |
| R4.json tampered + SHA256SUMS resealed -> verify | accepted | accepted | {"certificates":24,"largest":142,"pivots":15737,"proofs":40, |
| R4.json tampered + SHA256SUMS resealed -> replay | rejected | rejected | <run_path>.Invalid: R4 mismatch |
| 5000-digit integer certificate + resealed -> verify (program level) | rejected | rejected | {"error":"Exceeds the limit (4300 digits) for integer string |
| report decimal falsified + resealed -> verify | accepted | accepted | {"certificates":24,"largest":142,"pivots":15737,"proofs":40, |
