# Hasse–Weil zeros and real-axis staging receipt

- Branch: `feat/hasse-weil-zeros-critical-strip`
- Commit: `72f074a8adf9baf7d68b401473b5d741647efe00`
- Base: `4fdfc2be41b05b609a6ebdbedb185af6d6e83d57`
- Changed files:
  - `.github/workflows/bsd-further-transfers-ci.yml`
  - `studies/bsd-further-transfers/hasse-weil/CheckFE.lean`
  - `studies/bsd-further-transfers/hasse-weil/HasseWeilRealAxis.lean`
  - `studies/bsd-further-transfers/hasse-weil/HasseWeilZeros.lean`
  - `studies/bsd-further-transfers/hasse-weil/README.md`
  - `studies/bsd-further-transfers/hasse-weil/lakefile.toml`
- `leanchecker -v HasseWeilZeros`: RC=0; `leanchecker -v HasseWeilRealAxis`: RC=0.
- Cached requested `lake build`: RC=0, zero warnings; `CheckFE` output replayed.
- `#print axioms`: 52/52 match `[propext, Classical.choice, Quot.sound]`.
- Modified/new file scan: `RG_EXIT=1` (zero hits); `git diff --check`: RC=0.
- `.lake/` is ignored and untracked; working tree clean; not pushed.
