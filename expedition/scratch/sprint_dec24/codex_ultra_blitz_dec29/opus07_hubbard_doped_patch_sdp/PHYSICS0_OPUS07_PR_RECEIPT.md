# PHYSICS0 OPUS07 PR RECEIPT

Date: 2026-12-29. Ship of the exact SOS lower bound for the doped 2D Hubbard model
(U=8, n=7/8) to Foundation-0/physics0.

## Live PR

- URL: https://github.com/Foundation-0/physics0/pull/31 (OPEN)
- Branch `feat/hubbard-doped-u8-n7-8-sos`, commit `ef031202d1940a1c7d1c2be7f70d1180676a3fec`
- Study dir `studies/hubbard-doped-u8-n7-8-sos/` (25 files)

## Certified result

- **e(U=8, n=7/8) >= -5521/6250 = -0.88336** per site (units of t).
- +0.1891284625 over previous certified -1.0724884625 (physics0#28); +0.083176 over
  the floating-point 3x3 cluster SOS -0.966536; 0.01636 below Han's float K=7
  bootstrap -0.867 (arXiv:2006.06002); 0.03385 below the 8-site twisted-torus
  ceiling -0.84950807. Small certificate (Lean kernel-evaluated): -6147/6250 = -0.98352.

## Lean (4.37.1, under flock on the shared lean.lock)

- `HubbardDopedLowerBound.lean`: `import Init` only, 32 theorems, zero
  `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`partial`.
- `lake build` rc=0; `leanchecker --fresh HubbardDopedLowerBound` rc=0 (86 s staging,
  70 s fresh clone; GPU 2 MiB and MemAvailable >= 15 GiB, lock held both times).
- `#print axioms`: propext, Classical.choice, Quot.sound only; `moment_nonneg` axiom-free.
- Scope limit (in README and PR body): Lean kernel-evaluates the small certificate to
  -0.98352; the headline -0.88336 rests on the Python checker.

## Exact checker (R4 parity, staging dir and fresh clone)

- `verify_hubbard_doped_sos.py` (renamed from the internal name; `run_r4.py` updated):
  0 bare `assert`s, 0 float literals/`float()` calls.
- Modes `-I -B`, `-I -O -B`, `-I -B -W error`: all rc=0, empty stderr, byte-identical
  stdout SHA-256 `4cfa4d5553108ea7714fcff56746ce249d02128d933706f8f2622056fbb13e5e`.
  PARITY PASS. Main certificate: 30 blocks, 1125 positive pivots, 1499 operators,
  exact value -0.883358888161664 >= claim. Mutations: 40 of 40 rejected.

## Checksums and prose gate

- `SHA256SUMS` covers all 24 other files; `sha256sum -c` all OK on a fresh clone of
  the pushed commit.
- `verify_apros_gate.py --dupes --strict`: README.md PASS 0/0; staged PR body PASS 0/0;
  live PR body (fetched via `gh pr view 31 --json body`) PASS 0/0. Zero em dashes,
  @-mentions, internal IDs or host paths; full-directory leak scan clean.

## Incidents (disclosed for the record)

1. One fresh-clone Lean run was launched while the GPU showed 301 MiB (above the
   200 MiB K-06 threshold; no compute apps active). It completed rc=0 and the whole
   fresh-clone Lean check was re-run under compliant conditions: all rc=0.
2. Another session on this host ran `leanchecker --version` (the known 15+ GiB leak
   trigger). The runaway process was killed to protect the host; MemAvailable
   recovered 10 -> 16.5 GiB. This session never ran `--help`/`--version`.

## Cleanup

Both staging dirs (`~/.cache/pr_stage/physics0_hubbard_doped_sos{,_verify}`) and
auxiliary scripts/logs deleted after verification.
