# Exact CFRP retrofit studies · 11 December 2026
Reviewed gh issue list and gh pr list on both, plus ancestry for every branch and PR tip. Open strengthening #7 diverged (+12/−17), truss #8 was +2/−0.
Both branches add files only, based directly on main. CPU only (CUDA_VISIBLE_DEVICES=""). No pushes, new PRs, Lean or Lake builds.
## Flexure
[REDACTED_SECRET:unix_home_path]/Projects/astra-w4b-cfrp-strengthening · feat/exact-aci440-retrofit-cert · 7219f09a391ae4a10bac35c8a7ac789ee74725c0
studies/exact-flexure/SHA256SUMS · 812129dd8ea07edcc7a3f02def6a71babc68e32efc9a26b2dbc72a7f11d105d3
107 sections plus balance point. Cubic/quadratic c brackets ≤0.001 mm. At c=187.5 mm, steel strain is 5‰ and φ=0.90. At c=300 mm, strain is 2‰ and φ=0.65.
Bonded 50 mm strip, As=2100 mm². Cap 9‰→IC at ply 2, leaves tension control at 5. One 20 mm strip reaches 10‰ only with both caps removed.
First false 400 kN·m pass ignoring IC at ply 13, [403.564,403.568] vs [293.986,293.988] kN·m. All positive predecessors checked.
First pre-yield IC at 35, steel ≤1.999818‰ vs ≥5.400866‰ without IC. Full width 340 mm, As=3500 mm², first pre-yield crushing at 26.
Two plies, As=2100 mm². w* ∈ (294.79842,294.79844) mm, ρ* ∈ (0.0006936433,0.0006936434). IC at 294, crushing at 295 mm.
The cusp maximizes simultaneous strain use. Width 340 mm gives more moment. Long-bond limit ε²=2Gc/(nEf tf) for rigid substrate, pure shear and one loaded end.
## Truss
[REDACTED_SECRET:unix_home_path]/Projects/astra-w4b-cfrp-truss · feat/exact-truss-anchor-cert · 74d02b0be972b791429dd7e98857f20754b9a945
studies/exact-anchor/SHA256SUMS · b5f16824dab092bad993483fa8f8ee51784694a0308cfa6e2e7285990c99f194
31 cases. Horizontal limit 97,634 N at uniform pitch and 107,569 N for graded pitch. At 107400 N equal sharing falsely passes the uniform layout.
At 4000 µε the last admissible integer Vs is 431,901 N. Confinement pressure first passes at 2 plies, strain exceeds 1% at 6 (5 for ideal two-bay restraint).
SNR ≥5 at 20 ppm first guaranteed at 125 µε. At 3200 µε the maximum noise is 512 ppm. Analytical assumptions only, no pull-out or sensing tests.
## Verification
Python and C11 each rejected 301/301 flexure and 216/216 truss mutants. All valid replays accepted with no bare assertions. Extra C ±1 field probes 4082/4082 and 982/982.
Python -I -B, -I -O -B, -I -B -W error, -I -O -B -W error. gcc -std=c11 -O3 -Wall -Wextra -Werror, ASan+UBSan clean.
Three byte-identical stdout runs per configuration, parity across languages. Regeneration and sha256sum -c SHA256SUMS passed on clean exports.
Peak process RSS 95,748 KiB across runs. Clean exports sampled at 99,552 KiB (flexure tree) and 112,812 KiB (truss tree), below 250 MiB.
Existing tests passed (10 strengthening, 14 truss). Run python3 -I -B test.py inside each study.
