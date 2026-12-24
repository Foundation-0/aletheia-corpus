# Hasse–Weil global parity staging receipt (pending)

- Branch: `feat/hasse-weil-global-parity`
- Current HEAD (base; changes staged, not committed): `72f074a8adf9baf7d68b401473b5d741647efe00`
- Current HEAD Author: Ahraz Arifuddin <ahraz.arifuddin@gmail.com>
- Current HEAD Commit: Ahraz Arifuddin <ahraz.arifuddin@gmail.com>
- `lake build`: exit 0; zero warnings on HasseWeilGlobalParity and CheckFE.
- `lake env lean CheckFE.lean`: exit 0; 66/66 sets equal {propext, Classical.choice, Quot.sound}; zero proper subsets.
- `leanchecker -v HasseWeilGlobalParity`: exit 0.
- Literal hygiene scan: `RG_EXIT=0` (77 matches of `axiom` in checks, CI, and documentation).
- Scan excluding `axiom`: exit 1; no other pattern hits.
- Commit pending clarification of the proper-subset and literal hygiene requirements.
- Staged files:
  - `.github/workflows/bsd-further-transfers-ci.yml`
  - `studies/bsd-further-transfers/hasse-weil/CheckFE.lean`
  - `studies/bsd-further-transfers/hasse-weil/HasseWeilGlobalParity.lean`
  - `studies/bsd-further-transfers/hasse-weil/README.md`
  - `studies/bsd-further-transfers/hasse-weil/lakefile.toml`
