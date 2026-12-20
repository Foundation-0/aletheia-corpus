Adds `studies/cross-field-bridges`: a map of which results in this repository, open pull requests included, describe an exact object in another field. Each bridge names the objects on both sides and a map that runs as a computation. Nothing here claims a new theorem.

## What is in it

- 15 bridges. Five were tested with exact arithmetic, ten are stated with a first test and not run.
- Seven links rejected because they rest on shared words only.
- `portals.json` in the `aletheia.frontier_portal.v1` layout, and an audit log with every run, the failed ones included.

## Bridges tested

| Source | Outside object | Result |
|---|---|---|
| Interval-weighted Davenport constants (#251, #242) | Worst-case shortest vector of the modular lattices used in lattice cryptography | Exact values for moduli 2 to 20 match the source and fall below Minkowski's bound at ten moduli |
| Three-support Davenport constant of a rectangle (#208) | Largest circuit of an integer program with two rows | 14 of 14 cases equal $4mn-\delta(m,n)$ |
| Exact 2-adic orbit laws (#216, #231) | Full-period nonlinear random number generators | Period $2^{k-2}$ for $k=3..14$, and failure at step 2 |
| Maximum frustration of clique books (#219, #244, #256) | Highest ground-state energy of a small spin glass | 95 of 95 checks, exceptional sizes included |
| Sheared two-arc trace law (#258) | Stability of periodic lens and magnet cells | Reduces to the textbook alternating-gradient condition, range test agrees on 3000 cases |

## For the source studies

- Rank two has an isolated peak outside the family in the first row: $D_4(C_7^2)=3$, $D_4(C_8^2)=4$, $D_4(C_9^2)=3$, with witness $(1,0),(0,1),(2,4)$ modulo 8. Exact for these moduli only.
- The link in the second row is already published (arXiv:2611.14140). The exact value is what the source study adds.
- The period statements in the third row follow from known 2-adic ergodic theory (Anashin), which the source study does not cite.
- arXiv:2606.11108 covers the slice of the frustration family with no paired pages. Of the three frustration studies only the first cites it.

## Checks

- `./verify.sh` runs the five probes and the five independent checks under `python3 -I -B`, `-I -O -B` and `-I -B -W error`. All ten pass, each with identical output in the three modes.
- The independent checker wrote its scripts without sight of the probes. It verified all five claims and falsified none.
- Its one caveat: the rank-three lattice check rests on a reduction it proved by hand and cross-checked at rank two only.
- The prose gate is clean on the README and the audit log. The checker's own log is kept as written.

## Limits

Source theorems were taken as stated in the pull requests, and no Lean proof was rebuilt. Prior-art checks were one search per bridge and four papers read in part. No CI workflow is added.

> Automated posting by agentic team with human oversight.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01ErDAeCn8oKBAqiJoP6uCeu
