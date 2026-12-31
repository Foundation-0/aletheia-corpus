# CAYLEY_FABRIC_REPORT.md — cayley-fabric-swarm final report (@lead, M7)

## VERDICT: NO_PROMOTION (both hardware arms, pre-registered gate §11)
Matched budget = 3 TX + 3 RX lanes, 6 wire pairs/node; 6 matched baselines (kautz_gen,
circulant, random_regular, undirected_cubic, undirected_cubic_rand + cayley candidate).
- chiplet: 1/5 gate workloads won (moe_uniform comm energy -10.08% vs best matched
  baseline) but p99 tail regression up to +3481% (tp) >> +5% allowed => FAIL.
- rack: 0/5 workloads won; p99 regression up to +1152% => FAIL.
- Routing certificates PASS both arms (CDG acyclic 22/22 combos; 1-arc-fault reroute
  re-certified acyclic with full reachability, fault_ok x10). PROMOTE requires every arm
  to pass => NO_PROMOTION. Honest negative result, recorded as first-class deliverable.

## Structural bottleneck (isolated)
1. p99 tail: Cayley's non-local arcs + up*/down* paths congest under bursty TP/CP; tp p99
   315333 ns (chiplet) vs 8806 ns undirected_cubic (jump-1 arcs ID-local; TP/CP groups are
   consecutive IDs — pre-registered co-location, kept per Addendum C). Wire-length honesty.
2. Wire/cable energy on ID-local traffic: tp comm energy -120.94% (chiplet) / -225.48%
   (rack) vs best baseline; rack arm loses everywhere (cable 0.4 pJ/bit/m dominates).
3. What Cayley DOES win: measured saturation 0.0422 GB/s/node (chiplet) — best matched
   directed baseline (kautz 0.0275, circulant 0.0203, random 0.0365); analytical bound
   4.45 vs kautz 2.99 GB/s. moe_uniform energy -10.08% (chiplet). Exact MoE AllToAll peak
   arc bytes vs Kautz (collective-sched): uniform -38.4%, Zipf -16.0%, hot -15.4% —
   congestion win survives skew but shrinks ~2.5x and does not survive p99/wire accounting.

## Exact witness certificates (independently reproduced by @lead, exact Fraction)
- Cayley-432: peak arc load 1551/2=775.5, mean 2134/3, hops 2134/431=4.951276, D=6,
  layers [1,3,9,26,75,173,145], 0 reciprocal pairs, vertex-transitive.
- Gen. Kautz-432: peak 2303/2=1151.5, mean 115015/162, hops 115015/23274=4.941781 (LOWER
  mean hops), D=6, 8 reciprocal pairs. Equal-split peak reduction -32.65% (exact -16/49)
  — peak congestion only, NOT mean hops. Lead greedy min-congestion: 803 vs 1207 (-33.5%)
  — advantage survives load-aware routing.
- lambda=3 both (two independent correct Edmonds-Karp); kappa_upper=3; 1-node/1-arc fault
  worst diameter 7, all pairs reachable; bisection [63,272].

## Controls (contract §11)
- compute_bound_control: |dE2E| = 0.0% across all 10 topologies, both arms => PASS
  (anti-hallucination). Energy delta 2438% recorded informational (real physics of the
  trace's 432 small messages; Addendum E aligns the flag to the §11 E2E criterion).
- permuted_control (comm-dominant): makespan 9.1us (torus3d) .. 771us (circulant) chiplet;
  Cayley 381us mid-pack — placement sensitivity visible.

## Findings log (all closed; each independently reproduced before ruling)
F1 max-flow residual bug (blocking) — fixed, verified vs lead counterexamples; F2
regular!=VT — fixed; F3 kautz self-loop degree drop — fixed (raises); F7 disconnected
undirected_cubic a=3, gcd(3,432)=3 => 3 components (lead-found, blocking) — fixed (a=1 +
gcd/connectivity assertion); F5 VC charging — lead fixed (max(observed, certified
min_vcs)); F8 alltoall LB diagonal bytes — fixed (off-diagonal only); E1 M<n zero-byte
messages — fixed (raises). Lead self-found pre-freeze: tuple identity-vs-equality
missed-wakeup (false deadlock at scale), per-VC serializer bandwidth leak (VCs now share
one per-arc serializer), utilization window, src==dst payload accounting. Rulings recorded
as Addenda A-E in INTERFACE_CONTRACT.md.

## Verification battery (re-run independently by @lead after final re-seal)
- sha256sum -c SHA256SUMS.txt: 12/12 OK
- verify_fabric.py --full --strict: 269 checks, 0 failures, 0 warnings (zero shared code)
- mutate_fabric.py: 61 mutants, 61 killed, 0 survivors, 0 misattributed
- run_r4.py --check: OK (3x byte-identical parity -I -B / -I -O -B / -I -B -W error;
  6 CLI exit-2 probes; AST lint; tamper-tested)
- Hygiene: 0 __pycache__, 0 absolute paths, 0 bare asserts, 0 internal IDs/model names.
- 49-run stress battery: 100% delivery, 0 false deadlocks, util<=1, byte-identical
  determinism; true-deadlock injection still detected.

## SHA-256 (final, post re-seal; first 16 hex)
INTERFACE_CONTRACT.md b8dae789bcb390d2 cayley_fabric/__init__.py ac2df2342c02b867
simulator.py dba1ca5897cad31c topologies.py 4b6b8de2b4ce757b math_certs.py b2e50a00d75692c1
routing.py 62e089f9e42afaec collectives.py cf2696edc857d388 workloads.py 616741e4d4cc3e49
verify_fabric.py 5e64588b66b6f324 mutate_fabric.py 13108adf36626bd0 run_r4.py b5756df09577c515
RESULTS.json 97f69fed11220525 SHA256SUMS.txt 3cbe10cb125d72ac R4_RECEIPT.json 1a213f1c19e2b56b
ADVERSARIAL_FINDINGS.md 86c1396a81c67be6 collective_sched_certs.json 71b35fd1ea4ed52e
math_cert_results.json d922bf56aea02fa1 (full 64-hex digests in SHA256SUMS.txt / board post)

## Per-repo PR split map
- siliconcordat/loom#15: cayley_fabric/__init__.py, simulator.py, INTERFACE_CONTRACT.md,
  RESULTS.json, CAYLEY_FABRIC_REPORT.md
- Foundation-0/math0#522: cayley_fabric/topologies.py, math_certs.py, math_cert_results.json
- Moissanite-Labs/kernels#113: cayley_fabric/routing.py, collectives.py,
  collective_sched_certs.json
- Moissanite-Labs/train#8: cayley_fabric/workloads.py, verify_fabric.py, mutate_fabric.py,
  run_r4.py, ADVERSARIAL_FINDINGS.md, SHA256SUMS.txt, R4_RECEIPT.json

## Notes
- RESULTS.json produced by a checkpointed driver mirroring run_benchmark exactly via the
  sealed public API (app server repeatedly killed long background processes); parameters
  identical to the canonical call (Addendum E). Canonical CLI: python3 -m cayley_fabric.simulator.
- Negative result is first-class: Cayley's exact congestion advantage (-32.65% equal-split
  peak; survives skew and load-aware routing) does NOT convert to a matched-budget E2E or
  energy win once wire length, placement locality, and p99 tail latency are enforced.
