# Half-filled square-lattice Hubbard model, n = 1, t' = 0: certified energy curve and double occupancy

Scope: pure-lean track, search and exact Python verification phase. No `lean`, `lake` or `leanchecker` was run.

Convention: h_std = -sum_<xy>,s (c+_x c_y + h.c.) + U sum n_up n_dn, t = 1, energies per site of the infinite lattice. e_std = e_PH + U/4 at n = 1.

## 1. Energy lower bounds (exact rational; the table uses no stationarity)

| U | e_std(U) >= (decimal rounded down) | Han K=7 | gain over Han | AFQMC | gap to AFQMC | target | orbits (fermion + triplet) | Ward rows | mutations |
|---|---|---|---|---|---|---|---|---|---|
| 2 | -1.204774282739935 | -1.221 | 0.016225 | -1.1763 | 0.028475 | -1.208 met | 185 + 37 | 2759 | 79/79 |
| 4 | -0.899638009691354 | -0.913 | 0.013361 | -0.8603 | 0.039339 | -0.900 met | 218 + 32 | 3497 | 79/79 |
| 6 | -0.692575815277405 | -0.705 | 0.012424 | -0.6568 | 0.035776 | -0.692 NOT met | 218 + 50 | 4262 | 79/79 |
| 8 | -0.553795191452055 | -0.565 | 0.011204 | -0.5247 | 0.029096 | n/a | 150 + 39 | 2634 | 86/86 |
| 12 | -0.386473740088465 | none published | n/a | -0.3693 | 0.017174 | -0.390 met | 170 + 46 | 3131 | 79/79 |

Exact fractions:

- U = 2: e_std >= `-1456482737212002632486617/1208925819614629174706176`; e_PH >= `-2060945647019317219839705/1208925819614629174706176` = -1.704774282739935
- U = 4: e_std >= `-1087595618222593003201429/1208925819614629174706176`; e_PH >= `-2296521437837222177907605/1208925819614629174706176` = -1.899638009691354
- U = 6: e_std >= `-209318196282376467112217/302231454903657293676544`; e_PH >= `-662665378637862407627033/302231454903657293676544` = -2.192575815277405
- U = 8: e_std >= `-669497305724815777794505/1208925819614629174706176`; e_PH >= `-3087348944954074127206857/1208925819614629174706176` = -2.553795191452055
- U = 12: e_std >= `-467218082995978437538481/1208925819614629174706176`; e_PH >= `-4093995541839865961657009/1208925819614629174706176` = -3.386473740088465
- U = 0: e_std(0) = -16/pi^2 >= `-16000000000000000000000000000000/9869604401089357120529513782849` = -1.621138938277405 (from pi > 3141592653589793/10^15, proved with Machin's formula)

U = 8 is the earlier 150 + 39 orbit certificate (`cert_fF150.json.gz`), copied here byte for byte and checked again. U = 12: Han's Table 2 stops at U = 8 and the literature notes in this directory list no other bound; I made no independent literature search.

## 2. Continuous curve on [0, 12]

e_std is an infimum of functions affine in U, hence concave, so chords between certified points are lower bounds for every U in between.

| interval | L(U) (coefficients rounded down) |
|---|---|
| [0, 2] | -1.621138939 + 0.208182327 (U - 0) |
| [2, 4] | -1.204774283 + 0.152568136 (U - 2) |
| [4, 6] | -0.899638010 + 0.103531097 (U - 4) |
| [6, 8] | -0.692575816 + 0.069390311 (U - 6) |
| [8, 12] | -0.553795192 + 0.041830362 (U - 8) |

| U | L(U) | U | L(U) | U | L(U) |
|---|---|---|---|---|---|
| 0.0 | -1.621138939 | 4.5 | -0.847872462 | 9.0 | -0.511964829 |
| 0.5 | -1.517047775 | 5.0 | -0.796106913 | 9.5 | -0.491049648 |
| 1.0 | -1.412956611 | 5.5 | -0.744341364 | 10.0 | -0.470134466 |
| 1.5 | -1.308865447 | 6.0 | -0.692575816 | 10.5 | -0.449219285 |
| 2.0 | -1.204774283 | 6.5 | -0.657880660 | 11.0 | -0.428304103 |
| 2.5 | -1.128490215 | 7.0 | -0.623185504 | 11.5 | -0.407388922 |
| 3.0 | -1.052206147 | 7.5 | -0.588490348 | 12.0 | -0.386473741 |
| 3.5 | -0.975922078 | 8.0 | -0.553795192 |  |  |
| 4.0 | -0.899638010 | 8.5 | -0.532880011 |  |  |

## 3. Double occupancy D = <n_up n_dn>

With e(U) <= E: (L(V+) - E)/(V+ - U) <= D <= (E - L(V-))/(U - V-). Two kinds of L(V) are used:

- concavity only: the energy bounds of section 1;
- stationarity: separate certificates for hopping + V D in ground states at U, which also use rows <[H_U, X]> = 0. This is a constraint Han's bootstrap also imposes. These rows are not used in the table or the curve above.

### (a) Conditional on e_std(U) <= E_AFQMC + 2 sigma

| U | E used (rounded up) | concavity only | with stationarity | V+, V- | Han K=7 | sharper end than Han | AFQMC D |
|---|---|---|---|---|---|---|---|
| 2 | -1.175900000 | [0.138130, 0.222620] | [0.152831, 0.222620] | 5, 0 | [0.160, 0.224] | upper | 0.1923 |
| 4 | -0.859900000 | [0.083662, 0.172438] | [0.101907, 0.167856] | 8, 2 | [0.106, 0.169] | upper | 0.1262 |
| 6 | -0.656200000 | [0.051202, 0.121720] | [0.066768, 0.117684] | 12, 4 | [0.071, 0.117] | neither | 0.0810 |
| 8 | -0.524300000 | [0.034456, 0.084138] | [0.045592, 0.081022] | 16, 6 | [0.049, 0.079] | neither | 0.0540 |
| 12 | -0.368900000 | D <= 0.046224 | [0.024881, 0.039280] | 24, 9 | none | n/a | 0.0278 |

### (b) Unconditional: antiferromagnetic Slater determinant on the infinite lattice as upper bound

| U | E used (rounded up) | concavity only | with stationarity | V+, V- |
|---|---|---|---|---|
| 2 | -1.138855080 | [0.119608, 0.241142] | [0.140483, 0.241142] | 5, 0 |
| 4 | -0.797029049 | [0.060808, 0.203873] | [0.086189, 0.199292] | 8, 2 |
| 6 | -0.592695420 | [0.034370, 0.153020] | [0.056184, 0.149436] | 12, 4 |
| 8 | -0.465877058 | [0.019850, 0.108441] | [0.038289, 0.108441] | 16, 4 |
| 12 | -0.322471250 | D <= 0.057831 | [0.021012, 0.054756] | 24, 9 |

Han uses the DMRG energy itself as E_ub; (a) here uses the AFQMC energy plus two standard errors, which is slightly weaker as an input. Narrow offsets such as 1/4 or 1/2 were not computed: the slope error is (E - L)/offset, about 0.16 at offset 1/4 for U = 4, so wide offsets give tighter brackets.

Stationarity certificates:

| U | V | hopping + V D >= | exact | orbits | Ward rows | stationarity rows | mutations |
|---|---|---|---|---|---|---|---|
| 2 | 5 | -0.717406060491 | `-433645354837479192376135/604462909807314587353088` | 124 + 40 | 1869 | 135 | 84/84 |
| 4 | 2 | -1.195611646087 | `-1445405789185600903058715/1208925819614629174706176` | 110 + 40 | 1713 | 168 | 84/84 |
| 4 | 8 | -0.452271746080 | `-546762991318175260611721/1208925819614629174706176` | 110 + 40 | 1717 | 168 | 84/84 |
| 6 | 4 | -0.891566006660 | `-1077837165341307939507579/1208925819614629174706176` | 110 + 40 | 1718 | 168 | 84/84 |
| 6 | 12 | -0.255588488992 | `-77246880884585122710905/302231454903657293676544` | 110 + 40 | 1718 | 168 | 84/84 |
| 8 | 6 | -0.686342576706 | `-207434315520002337298891/302231454903657293676544` | 110 + 40 | 1718 | 90 | 84/84 |
| 8 | 16 | -0.159559020752 | `-96447509969695383592529/604462909807314587353088` | 110 + 40 | 1718 | 90 | 84/84 |
| 12 | 9 | -0.486737374190 | `-147107344757218992346363/302231454903657293676544` | 110 + 40 | 1717 | 90 | 84/84 |
| 12 | 24 | -0.070326667871 | `-2656866393639117728961/37778931862957161709568` | 110 + 40 | 1717 | 90 | 84/84 |

## 4. Verification receipts

- `python3 -I -B verify_mott_curve.py`: rc 0, stdout sha256 `121738535814caceb03f16adcd45e11eab60fcf95c6345719efcd9eab01c0d56`, stderr 0 bytes
- `python3 -I -O -B verify_mott_curve.py`: rc 0, stdout sha256 `121738535814caceb03f16adcd45e11eab60fcf95c6345719efcd9eab01c0d56`, stderr 0 bytes
- `python3 -I -B -W error verify_mott_curve.py`: rc 0, stdout sha256 `121738535814caceb03f16adcd45e11eab60fcf95c6345719efcd9eab01c0d56`, stderr 0 bytes
- `python3 -I -B ed_sanity.py`: rc 0, stdout sha256 `6975dab5d8658e713c87784125d5b287639ebbd51ee0577dfe4d70e60ef9fa60`
- `python3 -I -O -B ed_sanity.py`: rc 0, stdout sha256 `6975dab5d8658e713c87784125d5b287639ebbd51ee0577dfe4d70e60ef9fa60`
- `python3 -I -B -W error ed_sanity.py`: rc 0, stdout sha256 `6975dab5d8658e713c87784125d5b287639ebbd51ee0577dfe4d70e60ef9fa60`
- verifier: 14 certificates, 1196 mutations rejected, 0 survived (U=2 79/79, U=4 79/79, U=6 79/79, U=8 86/86, U=12 79/79, U=2,V=5 84/84, U=4,V=2 84/84, U=4,V=8 84/84, U=6,V=4 84/84, U=6,V=12 84/84, U=8,V=6 84/84, U=8,V=16 84/84, U=12,V=9 84/84, U=12,V=24 84/84, plus the mutations of the envelope and of the brackets)
- The mutation list is the same for every certificate, except that the entries which force a rebuild of every block run on U = 8 only, and 5 stationarity entries run where such rows exist.
- `verify_mott_curve.py` uses the standard library, integers and Fractions only, raises `ValueError` subclasses and has no `assert`.
- PSD check: each Gram matrix is given as L L^T with integer lower-triangular L and positive pivots, which is an exact LDL^T factorisation (pivots L_jj^2). Blocks of order at most 40 are additionally re-eliminated from the assembled Gram matrix. Larger blocks were not re-eliminated.

| certificate | sha256 |
|---|---|
| `cert_u2.json.gz` | `bdab27b99d692e4190428b27d08fe569191169cbad75206057f46baed3eaa1d2` |
| `cert_u4.json.gz` | `509e4896c55cd8a59204ae039a07b1c1d498b50702cef14cda4400b8cb456d17` |
| `cert_u6.json.gz` | `a973a531c378ff1bed6bc19e5f18ad4b07e3d423c23b90404051e1c0a9127f94` |
| `cert_u8.json.gz` | `67dead30efc432122778c254db9701e66857ec0d853867b2b7e1aea35c730a4a` |
| `cert_u12.json.gz` | `c4e8e30d46f333882c8fa651fa8fed10cccccc16652929c420feed153d198b2a` |
| `cert_docc_u2_v5.json.gz` | `3b614e85ea8c85e3febb08c821ea3f454c667270ffe27f2b958a88af7b82845a` |
| `cert_docc_u4_v2.json.gz` | `346113f6fc16c4ffeeda762fecc53c26505bceb64c2610ae02d85ac4332f5eee` |
| `cert_docc_u4_v8.json.gz` | `0c903795a4d4800fee8c022f56dd0b634cb1d4fe07d2f6421e4f8fb8091779b0` |
| `cert_docc_u6_v4.json.gz` | `ba3e9ea5855c66ab85d9b63550b9b10a05440a6f5043524cb579133a3515fbb1` |
| `cert_docc_u6_v12.json.gz` | `824f1af76e6d4f521adbde64a3b61ae90befe6484903f7c1b076bcd2d39efd5c` |
| `cert_docc_u8_v6.json.gz` | `cf81aadc28c2085622b71aa2b1954b47c4c175301d14e75a85f8ac539a5e1717` |
| `cert_docc_u8_v16.json.gz` | `fb44f36f8426fd5629efee44e9994cc46e51319cd6c2990aeb922656ca303ef1` |
| `cert_docc_u12_v9.json.gz` | `3f5bd69e2646953608f252c27208f8b0107a66208f0669ca51956e06b121ec1c` |
| `cert_docc_u12_v24.json.gz` | `85c9d2d95b0d4c2bf410f1718c1c95be64a0dad608b46fbda8e477434e81526f` |

## 5. Small-cluster check of the U/4 shift (`ed_sanity.py`, exact LDL^T bisection)

| U | cluster | E_std/N in | E_PH/N in | shift |
|---|---|---|---|---|
| 2 | open dimer | (-0.618033988892, -0.618033988640) | (-1.118033988787, -1.118033988550) | 1/2 |
| 2 | open 2x2 (4 bonds) | (-0.707106781278, -0.707106781150) | (-1.207106781190, -1.207106781070) | 1/2 |
| 2 | periodic 2x2 (8 bonds) | (-1.670423808708, -1.670423808584) | (-2.170423808679, -2.170423808558) | 1/2 |
| 4 | open dimer | (-0.414213562402, -0.414213562144) | (-1.414213562557, -1.414213562301) | 1 |
| 4 | open 2x2 (4 bonds) | (-0.525687120869, -0.525687120748) | (-1.525687120935, -1.525687120810) | 1 |
| 4 | periodic 2x2 (8 bonds) | (-1.414213562400, -1.414213562275) | (-2.414213562486, -2.414213562357) | 1 |
| 6 | open dimer | (-0.302775637765, -0.302775637512) | (-1.802775637794, -1.802775637539) | 3/2 |
| 6 | open 2x2 (4 bonds) | (-0.408650763783, -0.408650763656) | (-1.908650763806, -1.908650763680) | 3/2 |
| 6 | periodic 2x2 (8 bonds) | (-1.212214450523, -1.212214450397) | (-2.712214450480, -2.712214450358) | 3/2 |
| 8 | open dimer | (-0.236067977647, -0.236067977398) | (-2.236067977514, -2.236067977269) | 2 |
| 8 | open 2x2 (4 bonds) | (-0.330058739568, -0.330058739449) | (-2.330058739641, -2.330058739515) | 2 |
| 8 | periodic 2x2 (8 bonds) | (-1.051374241814, -1.051374241686) | (-3.051374241784, -3.051374241655) | 2 |
| 12 | open dimer | (-0.162277660201, -0.162277659961) | (-3.162277660216, -3.162277659963) | 3 |
| 12 | open 2x2 (4 bonds) | (-0.234766148745, -0.234766148622) | (-3.234766148737, -3.234766148614) | 3 |
| 12 | periodic 2x2 (8 bonds) | (-0.817301527571, -0.817301527445) | (-3.817301527463, -3.817301527342) | 3 |

Open clusters tile the plane, so their energies per site are upper bounds and lie above every certified lower bound. The periodic 2x2 cluster doubles its bonds, is smaller than the certificate windows, and only tests the convention.

## 6. Scope

- N0, exact arithmetic verified in Python (given the analytic steps listed below): the energy bounds of section 1, the curve of section 2 and the brackets (b). They apply to translation-invariant states of the infinite lattice with one electron per site, and to periodic L x L tori at least as large as the window printed for each certificate (energies: U=2: 21, U=4: 13, U=6: 11, U=8: 9, U=12: 9). The curve and the brackets also use -16/pi^2 at U = 0, which is an infinite-lattice value.
- N1, conditional: the brackets (a) assume the published AFQMC energies plus two standard errors are upper bounds.
- N1, analytic steps used but not machine-checked: concavity in U; -16/pi^2 as the free energy; the Slater-determinant formula; that energy-minimising translation-invariant states are stationary (particle-hole averaging, then Bratteli, Kishimoto and Robinson 1978; cited from memory, not looked up).
- N2, target missed: U = 6 reached -0.692576, short of -0.692. The largest basis tried for U = 6 did not finish in the time budget. A U = 6 run with stationarity rows gave -0.692358 (exact arithmetic of the search code, not in the verifier), also short.
- N2, not done: no Lean proof of any bound in this run. The U = 8 certificate used here (150 + 39 orbits) also has no Lean proof; the earlier Lean proof covers the weaker 130 + 37 orbit certificate.
- The operator bases came from floating-point searches. Nothing here shows that they are optimal.
