# Formal Conjectures review fixes, 21 December 2026

All three fork heads were rebased on upstream main `280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6`.
Counts compare each PR with its base. Proof lines count the body after `:= by`, including comments.
Local builds ran sequentially. All changed files passed the copyright check and `git diff --check`.

GitHub reports `action_required` for the hosted Lean workflows. They await upstream approval.
The writing gate passed before posting and on the published PR bodies and replies.

## #10793 · Erdős 936
- Old head `783733803f0135c2d4ab5a5507b0b7de85dd5e17`
- Pushed head `0aecc43b67941e8e073299f0eea66cfc66980d72`
- +158/−0 became +46/−1. Three tagged statements remain, with no inline proof development.

- `lake --wfail build 'FormalConjectures.ErdosProblems.«936»'` passed (9218 jobs, 0 warnings, 0 errors).

- [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000038&version=1) registers unconditional conclusions. Its [pinned source](https://github.com/max-otc/crx-erdos-936/blob/bc8f84e5f5aa38826af2c1759cad6a37704e4c2f/Derivations.lean#L209-L296) proves all three exact implications.

- [math0 branch proof](https://github.com/Foundation-0/math0/blob/485f78d707f79ef441d615a58d84e31c1727c9d7/studies/abc-erdos-closures/lean/Erdos936FromAbc.lean#L157-L187) adds 33 lines adapting the existing proofs to the PR's abc hypothesis.

- `lake --wfail build Erdos936FromAbc` passed (6393 jobs, 0 warnings, 0 errors).

- [Reply](https://github.com/google-deepmind/formal-conjectures/pull/10793#issuecomment-7903682255) · [Hosted build](https://github.com/google-deepmind/formal-conjectures/actions/runs/50742757340)

## #10794 · Fermat–Catalan
- Old head `95faaf90a770d6758c97a3638635e8727700114e`
- Pushed head `393b9fa536e57f41aaf0c9a462454dceb3b52091`
- +90/−0 became +54/−0. The complete 45-line proof uses `ABC.abc` at ε = 1/84.

- `lake --wfail build FormalConjectures.Wikipedia.FermatCatalanConjecture` passed (9219 jobs, 0 warnings, 0 errors).

- [Reply](https://github.com/google-deepmind/formal-conjectures/pull/10794#issuecomment-7903684208) · [Hosted build](https://github.com/google-deepmind/formal-conjectures/actions/runs/50742754257)

## #10795 · Beal
- Old head `93f55b2578a9f0167cfe156238ba71ec29c061c1`
- Pushed head `72595f2c78662b8891e7fe082e8ebc65226ad4c4`
- +94/−0 became +59/−0. The complete 45-line proof in `BealConjecture.lean` uses `ABC.abc` at ε = 1/12.

- `lake --wfail build FormalConjectures.Wikipedia.BealConjecture` passed (9219 jobs, 0 warnings, 0 errors).

- [Reply](https://github.com/google-deepmind/formal-conjectures/pull/10795#issuecomment-7903686200) · [Hosted build](https://github.com/google-deepmind/formal-conjectures/actions/runs/50742756018)

Lean checked both inline proofs and both sets of external implications with only `propext`, `Classical.choice` and `Quot.sound`.
