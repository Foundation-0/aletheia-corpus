# ATLAS + MATH0 CHECK (read-only)

## 1. atlas-lean #977 — **UNSOLVED (Wanted, not proved on main)**
- `library/WantedExt/NumberTheory/MersenneGreatestPrimeFactorErdosProblem977Wanted.lean` exists on main.
- Has `def mersenneGreatestPrimeFactorOverN : Prop` + `public theorem_wanted mersenneGreatestPrimeFactorOverN_holds` — a wanted/open statement, no proof.
- Open PRs (100 open, titles scanned): only **#59229 (our own PR)** touches #977. No other PR attempts this file.

## 2. formal-conjectures #977 — **SOLVED (category research solved)**
- `ErdosProblems/977.lean`: `@[category research solved ... formal_proof using lean4 at "https://github.com/plby/lean-proofs/.../Erdos977.lean#L4271"]` on `theorem erdos_977`.
- Proof is a **Lean 4 proof** (plby/lean-proofs); math: Stewart 2013, P(2^n-1) >> n^{1+1/(104 log log n)}.

## 3. Foundation-0/math0 GitHub Pages
- URL: **https://foundation-0.github.io/math0/** (public, HTTPS, no custom domain).
- Pages source: **branch `main`, path `/`** (repo root, build_type workflow).
- **`site/` folder**: `index.html`, `style.css`, `js/`, `og/`, `og.jpg`, `apple-touch-icon.png`, `repo/`.
- Stack: **plain static HTML + CSS + vanilla JS** (canvas bg), **KaTeX 0.16.11 via jsDelivr CDN**, dark theme `#07060f`. No Astro/Jekyll.
- Local clones: `[REDACTED_SECRET:unix_home_path]/Projects/math0` (has `site/`) + several math0-* variants.
- For Opus 5.5: new blog subpage = static HTML matching `site/style.css` + KaTeX, served from repo root.
