# Plasma-AI/Erdos Submission Summary — 2026-12-18
## CONTRIBUTING.md rule
"For anything larger, open an issue first." New claim pages = issue-first (PR #72 closes issue #71).
`erdos gate --strict` on `main`: 15 legs, 1 failed — pre-commit `check-json` on pre-existing
corrupted JSON in `wiki/research/erdos_699/computations/` (not from this work).
## Statement-fidelity
| Problem | Lean theorem | Scope | Conditional? |
|---------|-------------|-------|--------------|
| E0936 | 4 theorems: all `.Finite` | **full** | Yes (abc); uncond. via lsernau/abc-lean |
| E0364 | `finite_of_abc`: set `.Finite` | **partial** | Yes (abc); finiteness ≠ non-existence |
| E0367 | `parts_i_of_abc`; `parts.ii` (uncond. no) | **partial** | Part i cond.; part ii uncond. |
| E0935 | `parts_i_of_abc`, `parts_iii_of_abc`; `parts.ii` (uncond.) | **partial** | Part ii uncond.; i, iii cond. |
| E0393 | `luca`: `Tendsto f atTop atTop` | **partial** | Yes (abc); formalizes Luca 2002 |
## Issues opened
| Problem | Issue | URL |
|---------|-------|-----|
| E0936 | #76 | https://github.com/plasma-ai/erdos/issues/76 |
| E0364 | #77 | https://github.com/plasma-ai/erdos/issues/77 |
| E0367 | #78 | https://github.com/plasma-ai/erdos/issues/78 |
| E0935 | #79 | https://github.com/plasma-ai/erdos/issues/79 |
| E0393 | #80 | https://github.com/plasma-ai/erdos/issues/80 |
No PRs (issue-first rule). Claim pages follow maintainer response.
## Source PRs (external, open)
- Foundation-0/math0#190 (`e5a2b33`) — E0936, E0977, E0367, E0935
- facebookresearch/atlas-lean#59229 — E0936, E0977, E0364
- facebookresearch/atlas-lean#59231 — E0367, E0935, E0393
- google-deepmind/formal-conjectures#10793 — E0936
- lsernau/abc-lean `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` — abc (pending audit)
## Next candidates
E0195, E0600, E0616, E0644, E0361 — check for existing claims/issues first.
