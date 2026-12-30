# Door 59 replay guide

Read [the report](DOOR59_A380592_TORSQUAD_REPORT.md) first. All computations can be checked offline. Run commands from this directory on 64-bit Linux with Python 3.11 or later and GCC supporting C11 and unsigned 128-bit integers. Only the optional hunt rebuild requires GMP development headers. The exact verifier uses the Python standard library and compiles the labelled C backtracker. No Lean tools, GPU, PARI or network access are required for verification.

## Verify the staged data

```bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
sha256sum -c SHA256SUMS
work=$(mktemp -d)
python -I -B -W error verify_door59_exact.py > "$work/checked.txt"
cmp "$work/checked.txt" R4.txt
```

The default mode freshly runs the literal enumeration, labelled backtracking, both CRT reconstructions from the archived and hash-checked grid bins, the point and rank checks, and 20 semantic fault tests. It also reparses the frozen source inventory. For a from-scratch verification of the modular arithmetic, regenerate **every** grid in a temporary directory. The argument is the worker count, from 1 through 6.

```bash
python -I -B -W error verify_door59_exact.py --full 2 > "$work/full.txt"
cmp "$work/full.txt" R4.txt
```

A second full backtrack and grid computation is logged in [logs/replay.txt](logs/replay.txt). The three-mode check uses the default mode. The following repeats it in a copy, preserving the recorded timings. It scans for Python assertions, runs the three requested flag combinations and compares stdout as bytes. Only timings and digests go to the timing log.

```bash
mkdir "$work/recheck"
cut -c67- SHA256SUMS | tar -cf - -T - | tar -xf - -C "$work/recheck"
python -I -B "$work/recheck/run_r4.py"
cmp "$work/recheck/R4.txt" R4.txt
```

## Rebuild the integer answer and point certificates

```bash
gcc -std=c11 -O3 -march=native -Wall -Wextra tournament/orbit.c -o "$work/orbit"
"$work/orbit" 1 11 > "$work/scores.txt" 2> "$work/orbit.txt"
cmp "$work/scores.txt" tournament/scores.txt
python -I -B tournament/verify.py --emit > "$work/totals.json"
cmp "$work/totals.json" tournament/totals.json
python -I -B record_reductions.py > "$work/reductions.json"
cmp "$work/reductions.json" reductions.json
python -I -B -W error verify_torsquad_exact.py curves.json inventory/inventory_curves.json hunt/hunt_curves.json targeted/targeted.json targeted/extra212.json
```

The integer file columns are n, common score, count. The orbit log reports cumulative CPU seconds followed by league size and cumulative memo insertions / accepted star branches. Root calls bypass the memo. In the grid file each line contains prime, scale, n and 31 bins. [The derivation](tournament/PROOF.md) explains normalization. Use arbitrary precision integers when reading JSON.

## Optional rediscovery

[Hunt instructions](hunt/README.md) cover the ten-family search. [CURVES.md](CURVES.md) explains the reductions and auxiliary PARI/GP 2.19 scripts. [The inventory](inventory/README.md) includes URLs, access issues and transcriptions. The standalone commands below reproduce the supplementary C15 screen, whose embedded JSON lines are also checked by the integrated verifier, and the initial C2 × C10 triple. The C15 log ends with a variable runtime.

```bash
python -I -B -W error targeted/search15.py > "$work/extra15.txt"
diff <(head -n -1 logs/extra15.txt) <(head -n -1 "$work/extra15.txt")
python -I -B targeted/collect.py > "$work/targeted.json"
cmp targeted/targeted.json "$work/targeted.json"
```

The C2 × C10 scan used the discriminant square class \((2t-1)(4t^2-2t-1)\) from the rational Tate model. [C210.gp](targeted/C210.gp) and [its log](logs/C210.txt) give the rational triple at \(t=210/187\). The stronger four-point certificate is in curves.json. [The C2 × C12 note](targeted/extra212.md) describes the other targeted model. GP rank intervals are discovery information only.

The source snapshots were fetched on 2026-12-29 from [OEIS](https://oeis.org/A380592), [OEIS JSON](https://oeis.org/search?q=id:A380592&fmt=json), [A380592 b-file](https://oeis.org/A380592/b380592.txt), [A007080 b-file](https://oeis.org/A007080/b007080.txt) and [Dujella](https://web.math.pmf.unizg.hr/~duje/tors/torsquad.html). The manifest covers the staged files, excluding itself, the enclosing ZIP and the host's running session log. No external submission was made.
