VERDICT: PASS
Commit: c91688eb47a7bd80dc3ef6ac96bfe4ee5dbbf7f5 (on PR head 229d79fd83; base 90a31f4930; clean tree, 1 ahead of origin, not pushed); merges cleanly onto upstream/main d4319fc763
Diff: 3 files — docs/references.bib (+34), MathlibExt/NumberTheory/AbcConjecture.lean (+254), MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean (+410)
Bridge sha256: d7dc2b8d84904e29e6a541e2b49e7bf8187402e494a8db8d14b1ccdaf0def599 (worktree == SHARED_ABC_BRIDGE.lean == contract, byte-identical)

## Independent receipts (Lean v4.36.0, Mathlib v4.36.0, repo leanOptions, fresh into /tmp/atlas_review_59229_r2)
- lean KFull / AbcConjecture / ErdosPowerfulFromAbc: EXIT 0 each, 0 lines of output (no warnings, no errors)
- leanchecker -v MathlibExt.NumberTheory.AbcConjecture: EXIT 0; leanchecker -v MathlibExt.NumberTheory.ErdosPowerfulFromAbc: EXIT 0
- #print axioms on all 20 public theorems/aliases (8 bridge + 12 module, incl. erdos_936_x4, erdos_977_*, erdos_364_*): [propext, Classical.choice, Quot.sound] only
- grep sorry/admit/axiom/native_decide/unsafe/sorryAx/implemented_by/extern: 0 hits; tmp dir removed afterwards
- Repo scripts (unchanged vs base): check_copyright ok; import_policy ok (61730 files); check_quoted_passages --base 90a31f4 --enforce ok;
  check_public_references --base 90a31f4 --head c91688e: findings [] EXIT 0; check_duplicate_defs: no hit on new decls

## Maintainer comments (zibo-yang, CHANGES_REQUESTED)
1. Nat.IsKFull 2 reuse — ADDRESSED. Local IsPowerful deleted; all 5 statements use Nat.IsKFull 2 (def: n ≠ 0 ∧ ∀ p prime, p ∣ n → p^2 ∣ n),
   so 2^0−1, 0!−1, 1!−1 (=0) excluded and 1 included (Nat.isKFull_one). #364 indexed n, n+1, n+2 (no truncated subtraction); docstrings say so.
2. Conditional framing — ADDRESSED. #977 docstring: factorial variant, ratio → ∞, main question is 2^n−1, conditional on abc; credits Murty–Wong
   [murty2002abc] as in FC erdos_977.variants.factorial_of_abc. #364 docstring: conditional finiteness, not nonexistence; separates the
   stronger n_{k+2}−n_k > n_k^c gap conjecture (FC erdos_364.variants.strong; upstream WantedExt def
   MathlibExt.NumberTheory.ErdosProblem364StrongWanted.powerful_second_successor_gap_lower_bound — verified to exist on upstream/main).
   FC revision pinned (052e41081fc7…) in header + #977 Source; Apache-2.0 "Portions … adapted from" block present.
3. Shared abc proposition — ADDRESSED. No local def; hypothesis is (h_abc : MetaMathlibExt.AbcConjecture) via .nat; bridge statement is
   verbatim the WantedExt abc_conjecture statement (checked against upstream/main); no WantedExt import; abc stays a hypothesis.
4. Graph:/Place: — ADDRESSED. Body has `Graph: new` + plain-line Place: for both new modules; bridge Place: matches contract rule 5 verbatim.

## Statement integrity
- #936: {n | IsKFull 2 (2^n±1)}.Finite, {n | IsKFull 2 (n!±1)}.Finite ⇔ FC EventuallyNotPowerful for the four variants. Faithful.
- #977: Tendsto (maxPrimeFac (n!+1) / n) atTop atTop, hyp AbcConjecture — identical conclusion to FC erdos_977.variants.factorial(_of_abc).
- #364: {n | IsKFull 2 n ∧ … (n+1) ∧ … (n+2)}.Finite under abc — honest weakening of FC erdos_364 (¬∃), stated as such. No vacuous hyps.
- Bib: chan2023powerful, granville2002abc verbatim per contract positions; murty2002abc added sorted; all cited keys resolve.

## Hygiene / leak audit
- No .lake/.olean/.ilean tracked; no /home, /tmp, scratch, internal labels, or AI model/CLI/vendor names in diff, commit msgs, or PR_59229_BODY.md
  (body has only generic "Written with AI assistance", matching the original PR). Author/committer: Ahraz Arifuddin; no AI trailers.

## Blocking defects: NONE
## Non-blocking notes
- FC pin 052e41081fc7… matches the local FC-watch watermark (latest_main_sha, 2026-12-19), but that object is absent from every local FC clone,
  so file contents at that exact SHA were not byte-verified offline; a 2026-12-18 FC snapshot does contain factorial_of_abc and variants.strong.
- Nit: erdos_936_two_pow_sub_one docstring "the values `n = 0` … are not counted" — singular ("the value n = 0 is not counted").
- Nit: helpers radical_sq_le / not_powerful_two / radical_factorial_le are public in the file namespace; could be private or Nat.IsKFull lemmas.
- Body says "health" check passes; this review did not run check_health.sh. Bridge line 96 is 139 chars (URL line, exempt; frozen file).
