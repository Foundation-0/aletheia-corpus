# RECON SUMMARY — lsernau/abc-lean (SOP-9/10/18, read-only, no clone)

## Repo metadata
- `lsernau/abc-lean` — "A Lean 4 proof of the ABC conjecture and several related conjectures"
- Default branch `main`; public; Apache-2.0; language Lean; 2 stars, 0 forks
- Created 2026-12-18T20:50:08Z; last push 2026-12-18T20:51:58Z; no topics, no homepage

## What it claims to prove (README)
- Lean 4 formalization of abc conjecture (explicit constant) + ~35 related results: Riemann hypothesis
  (and GRH for Dirichlet/Artin L-functions), Szpiro, Fermat–Catalan/FLT-large-exponents, Pillai, Mordell,
  Siegel, Shafarevich, Vojta, Bombieri–Lang, Faltings, Zilber–Pink, Erdős–Szemerédi, Skolem, etc.
- Proof by Alpöge et al.; simplification by Luke Sernau; **Lean text/comments written by Claude (AI)**. "Research artifact, not maintained".
- Claims: single tree on Mathlib, axioms only `propext`, `Classical.choice`, `Quot.sound`; Lean v4.36.0 pinned.
- Limits: hand-defined objects (Shimura, Faltings height) not proven equal to textbook definitions; no human full read; no priority claimed.

## File tree (2996 blobs, 2515 `.lean`, not truncated)
- Root: `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `Check.lean`, `Challenge.lean` (only `sorry`s),
  `Statements.lean`, `comparator.json`, `LICENSE`, `NOTICE`, `ATTRIBUTION.md`, `README.md`
- `src/Theorems/` — 39 theorem files (Abc, Riemann, Vojta, Mordell, …) + 27 in `src/Theorems/Bridge/`
- `src/Definitions/` — hand-built notions: Shimura, AbelianVariety (FaltingsHeight), Curve, Variety, NumberField, Size
- `src/New/` — the argument, steps 1–16: Seed, Model, ModP, Lift, WittVanishing, Zeta, Vojta, GeneralType, Abelian, Shimura, Period
- `src/Lib/` — bulk of code (~2000+ files): Algebra, Complex, Hermitian, BDivisor, Valuation, Height, Curve, etc.

## Branches / tags / PRs / issues / commits (SOP-9)
- Branches: `main` only. Tags: none. PRs: none. Issues: none.
- Commits: single commit `6b1a33c` "Initial release" (2026-12-18) — repo is a one-shot drop.

## User lsernau (SOP-10)
- Profile: no name/bio/company/twitter; blog empty; 96 followers; public_repos=2; account since 2013-05-27.
- Public repos (both Lean):
  - `abc-lean` — this repo (2 stars, pushed 2026-12-18)
  - `grh-lean` — "A short Lean 4 proof of the Generalized Riemann Hypothesis" (1364 stars, pushed 2026-11-25)

## Outbound URLs (SOP-18 link DAG seeds)
- https://math.mit.edu/~drew/alpoge-anon-claude/ (Alpöge et al. release — proof source)
- https://github.com/leanprover/elan (toolchain installer)
- https://github.com/lsernau/abc-lean (self, lake dependency rev)
- License attributions: Copyright 2026 Anthropic PBC (see LICENSE/NOTICE/ATTRIBUTION.md)
