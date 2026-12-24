# Multi-bay stability and CFRP cutting orders
[PR #10](https://github.com/aska-physical/cfrp-truss/pull/10) · `8f5bf650ac20a45ddc372d5bf61892cd6305e451` · [GitHub CI passed](https://github.com/aska-physical/cfrp-truss/actions/runs/49013410234)
Branch `feat/multibay-buckling-and-fabrication` has one commit on main.

## Tangent stability
All 500 synthetic designs passed the local and single-bay checks at the 382 kN·m factored demand.
Single-bay screening missed 93/500 (18.6%) across both boundary conditions, with 80 pinned and 93 periodic failures.
The exact screen had 0/500 false-safe releases. Independent NumPy inertia matched 4,000/4,000 matrices.
Eight certificates per design took 4.169 ms median and 4.683 ms p95 CPU. Every Tcrit/k bracket was narrower than 10⁻⁹ mm.
Three periodic bays missed both even modes on 20 designs. At T = 101 kN, k = 10,000 N/mm, panel pitch = 500 mm,
restraint = 400 N/mm and joint stiffness = 100 N/mm, one and three periodic bays pass. Two and four have Tcrit/k = 10 mm.
Repeating (+1, −1) mm for 6 and 12 stations gives uᵀKu = −48 and −96 N·mm. Only four pinned bays fail in this example.
The model assumes separate tendon guidance and certifies local tangent stability only.

## Fabrication
Both implementations agreed with exact cover over 3,000 corners of 500 jobs. False invariant releases were 0/500.
All 98/98 invariant orders were released. Of 402 holds, 302 changed stock, 100 changed couplers and 31 changed kits (overlap allowed).
Kerf alone caused 201 stock jumps at nominal lengths. Both implementations detected 201/201.
For 1,000 identical endpoint plans, C11 via ctypes delivered 585,005 plans/s and Python 33,979 plans/s.

## Verification
`make check` passed in 23.395 s, peak 146.1 MiB, CPU only. All 36 tests passed per mode under `-I -B`, `-I -O -B` and `-I -B -W error`.
C11 passed `-O3 -Wall -Wextra -Werror -pedantic` and `-fsanitize=address,undefined` with no findings.
`aletheia audit-check --safety-scan .` passed with zero secrets, host paths, bare asserts, bytecode caches or safety findings. `WEIGHTS=0`.
