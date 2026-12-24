# INDEX — atlas-lean PR scout (2026-12-19)
3 open PRs by ahrazzle, all CHANGES_REQUESTED by zibo-yang (static AI review); CI green; feedback in review bodies; raw JSON in `raw/`.
Local repo: `[REDACTED_SECRET:unix_home_path]/.cache/atlas-lean-mirror` (upstream origin, main only, HEAD c9960fc97 @ 2026-12-01, STALE). No ahrazzle fork clone.
Pin: leanprover/lean4:v4.36.0 (elan-installed; default lean 4.37.1). `.lake/` absent — no prebuilt Mathlib; first build from-scratch.
## #59233 "Fermat–Catalan and Beal finiteness from abc" — feat/fermat-catalan-beal-from-abc, head ed30eb09
File: `library/MathlibExt/NumberTheory/FermatCatalanBealFromAbc.lean` (new, +144). CI: pass. Nature: statement formalization + source credit +
sharing; proofs check out.
- Share one abc hypothesis across all 3 PRs: bridge positive-natural / finite-exception / signed-integer wanted formulations in MathlibExt; wanted
  target stays in WantedExt; hypothesis, not imported proof.
- Description must match the proof Lean uses (Beal triples inside Fermat–Catalan set, eps=1/84 route, not eps=1/12); precise source locators; name
  adapted Formal Conjectures source or use original-file header.
- Supply `Graph:` + `Place:` (verified planned pages only; abc does not prove the abc target; no generated graph files).
## #59231 "Erdős #367, #935, #393 consecutive-block powerful-part bounds from abc" — feat/erdos-367-935-393-from-abc, head 2198b75a
File: `library/MathlibExt/NumberTheory/ErdosPowerfulBlocksFromAbc.lean` (new, +730). CI: pass. Nature: API duplication/reuse + conventions + metadata;
conditional arguments check out.
- Reuse `Nat.powerfulPart`/`Nat.powerfulPart_factorization` instead of new `fullPart 2` + valuation lemma; extend for general r if needed, keep
  squareful names.
- Use `Nat.ascFactorial` or local interval notation instead of a second public `blockProduct`; explain relation to the existing signed constant-form
  wanted statement.
- Supply `Graph:` + `Place:` (block results and factorial-width result fit different topics); pin the adapted Formal Conjectures revision; distinguish
  adapted statements from proofs supplied here.
- Explicit quantifiers/boundaries: threshold may depend on block length and exponent slack; width-divergence assumes abc; finiteness per minimum-width
  fibre; check full prime exponents, shared primes, zero-width sentinel at n = 0, 1.
## #59229 "Erdős #936, #977, #364 powerful-number finiteness from abc" — feat/erdos-936-977-364-from-abc, head 229d79fd
File: `library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean` (new, +362). CI: pass. Review on older head 117f2f70 — possibly stale. Nature:
statement formalization (set definitions, zero edge cases) + sharing + credit.
- Reuse `Nat.IsKFull 2` to exclude zero: `IsPowerful` via `primeFactors` (empty at 0) wrongly includes 2^0-1, 0!-1, 1!-1 in minus families; exclude
  those, keep 1; use n, n+1, n+2 indexing to avoid truncated subtraction at centre zero.
- Docstrings must distinguish conditional conclusions from original questions: #977 here is the factorial variant (ratio -> infinity; main #977 is
  about 2^n - 1); #364 proves conditional finiteness, not nonexistence or the stronger gap claim; precise locators + exact Formal Conjectures
  revision.
- Share one abc proposition (bridge positive-natural and signed-integer formulations); preserve the existing abc graph node; conjecture stays a
  hypothesis, not a proved result.
- Supply `Graph:` and `Place:` metadata; no generated graph files.
Cross-cutting: signed CLA required to merge; repo needs Meta copyright header + `Graph:`/`Place:` + `Source:` citations (REPO_RULES.md).
