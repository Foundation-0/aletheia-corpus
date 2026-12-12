# Six-speed input repair and distance graphs

[The proof](PACKING.md) treats multiple colourings and gives a local reformulation of Oravcová–Soták for every $k\ge5$. The missing implication is still open in general. The classification without a local assumption for $k=5,6,7,8$ uses the existing R5–R8 written theorems.

The independent fix is one local commit in `astra-w3o-solved-conjectures/repo`, branch `review/six-speed-field-input` at `062b7b1651b99c23750cc604243d19ff3424c28a`, based on `080f6dbb8651f7b48dcdc600b2a7ac0d657a94d5`. No push or PR. With no input the previous checker printed four ones. The new checker requires the positive row count from the prime manifest, exact widths, increasing order, range, absence of witnesses and minimal quotient before accepting. The driver checks the prime list independently. An error exits with status 2 and no flags. The initial prime 223 yields `1 0 0 0` on real input.

[Small replay](verify.py) checks the finite sum-free cases, tests both shortest interval claims, independently regenerates all 789 supports at 223 with Python integers and exercises the actual C++ consumer on a good stream, six invalid manifests and fourteen damaged streams. It extracts the required files from the pinned Git object, so the working tree can stay on another branch. Run from this directory.

```sh
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```

[Full replay](replay_fields.py) takes the review worktree and a cache directory. I compiled the unmodified shared enumerator with `c++ -std=c++20 -O3` and generated a separate stdout file for each of 145 primes, 233,125 rows altogether. [SHA-256 digests](supports.sha256) bind those outputs. The adapter supplies only that producer's stdout, regenerating it if absent. It runs the real compiler, field checker, plane gap computation, prime products, 15 projective covers, 78 disk searches and nine sporadic evaluations. This is a replay of the original mathematical method. The independent Python cross-check of the support enumeration is limited to 223. The stock command without caching is `python3 -I -B results/six-speed-spectrum/verify.py` from the review worktree.

```sh
python3 -I -B replay_fields.py /tmp/frontier4-speeds /tmp/sixspeeds-data
python3 -I -O -B replay_fields.py /tmp/frontier4-speeds /tmp/sixspeeds-data
python3 -I -B -W error replay_fields.py /tmp/frontier4-speeds /tmp/sixspeeds-data
```

[Documentation checks](docs.log) cover the README ranks, Markdown and site unit tests. They do not include full website rendering, hosted GitHub checks or a Lean replay.

Both [the small run](replay.log) and [the full cached run](full.log) produced byte-identical transcripts across the three modes. The manifest producer ran once for the full batch. No independent replay of the other entire spectra or priority determination is claimed.
