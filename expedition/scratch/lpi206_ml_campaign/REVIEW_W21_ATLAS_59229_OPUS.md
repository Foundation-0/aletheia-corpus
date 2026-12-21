VERDICT: CHANGES_REQUESTED

Scope: read-only review of `atlas-clean-59229` (two new Lean modules and three `.bib` files), the fixer report and the draft reply. The Lean is sound and fully answers review points 1-3. The blocking items are all in the PR metadata and the draft. Bash was unusable (the /tmp quota is full), so I ran no `lake build`, `git diff`, `sha256sum` or repo checks. File contents were compared by full reading.

## Blocking
1. `DRAFT_ATLAS_59229_REPLY.md:13-15`: the two `Place:` lines come before `Graph: new`. `docs/contributing/working.md:44` requires `Place:` lines on plain lines *after* the `Graph:` line. Put `Graph: new` first.
2. `DRAFT_ATLAS_59229_REPLY.md:13` conflicts with the sibling PR. #59231 places the shared module as `MathlibExt/NumberTheory/AbcConjecture -> NumberTheory/diophantine-equations/higher-degree-equations | abc conjecture` (`DRAFT_ATLAS_59231_REPLY.md:10`). That topic matches `graph/taxonomy/WantedExt/NumberTheory/AbcConjectureWanted.json` ("abc conjecture"). #59229 omits the `| abc conjecture` topic. The placement comes from whichever PR merges first, so the module would land in a different folder depending on merge order. Use the identical line in #59229, #59231 and #59233.
3. The draft is a review reply, not a PR description. `working.md:23-27` says the batch reads `Graph:`/`Place:` only from the description of the PR that merges the module, never from comments. The reply also asserts at line 9 that "The PR description carries `Graph: new`". Supply a separate proposed body, as the #59231 draft does: summary, the two `Place:` lines after `Graph: new`, and a Checks section (build, `#print axioms`, preflight, `fragments.py check`, `check_public_references.py` with title and body). Post the reply without those lines, or with them, but the body must also have them.

## Verified OK
- **Item 1.** `Nat.IsKFull 2` is used throughout, with no local `IsPowerful`. It is defined as `n ≠ 0 ∧ ∀ p prime, p ∣ n → p^k ∣ n` (`KFull.lean:41-42`), so `0` is excluded and `1` is included; `tests/MathlibExtTest/NumberTheory/KFull.lean:35,39` already test both. #364 is indexed `n, n+1, n+2` (`ErdosPowerfulFromAbc.lean:322`), and `n = 0` is handled by `not_powerful_two` (`:331-335`).
- **Item 2.** At the pinned Formal Conjectures commit `052e4108…`, all three referenced statements exist: `erdos_977.variants.factorial_of_abc` (statement identical to `:236`; FC credits Murty and Wong [MuWo02]), main #977 on `2^n - 1`, and `erdos_364.variants.strong`. The #364 docstring (`:301-312`) correctly says this is conditional finiteness, not nonexistence and not the gap conjecture. Its cross-references resolve: `ErdosProblem364StrongWanted.lean:64` (a `def`) and `WalkerPowerfulPairs.lean:84` (which proves a stronger result: pairs where neither is a square).
- **Item 3.** Neither module imports `WantedExt`. `def AbcConjecture` (`AbcConjecture.lean:67-70`) matches `AbcConjectureWanted.lean:36-39` token for token. abc is used only as the hypothesis `h_abc` and unpacked via `.nat`. `goormaghtigh_primes_finite_of_abc`, cited at `:39`, exists (`GoormaghtighPrimes.lean:192`).
- **Siblings.** Against `atlas-wt-59231`, `AbcConjecture.lean` (255 lines), `chan2023powerful.bib` and `granville2002abc.bib` are identical line for line. Each `.bib` file has one entry, and its key matches the filename. `murty2002abc.bib` is present for the `[murty2002abc]` link. `docs/references.bib` is gone on main.
- **Proofs**, checked by hand:
  - `neighbor_bound`: ε = 1/3 gives c³ ≤ K³·rad(x)⁴·rad(y)⁴, and rad(y)² ≤ y ≤ c.
  - `both`: covers the `f n - 1` case, since `hx : 1 < f n` holds.
  - `factorials`: rad(n!) ≤ 4ⁿ and 256ⁿ/n! → 0.
  - #977: rad(n!(n!+1)) ≤ (4·4ᵇ)ⁿ.
  - #364: (n+1)⁸ ≤ 64K⁴(n+1)⁷. This matches the docstring sketch.
  - No `sorry`, `axiom` or `native_decide` appears. `Set.mem_ofPred_eq` exists in the pinned Mathlib (`Data/Set/Operations.lean:74`).
- **Draft hygiene.** The draft has no em dashes, no CLA mentions, no internal IDs and no `/home/` paths. Its prose matches the Lean.

## Non-blocking
- Consider placing `ErdosPowerfulFromAbc` at `NumberTheory/arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers | Powerful and k-full numbers`. That matches `KFull.json` and #59231's `ErdosPowerfulBlocksFromAbc`. The current higher-degree-equations field is valid but is an outlier for #936 and #364.
- The fixer report cites `docs/contributing/graph-in-pull-requests.md`, which does not exist; the rule is in `docs/contributing/working.md` under "Say how a pull request touches the graph". Before pushing, run `cmp` on the three shared files against #59231 and #59233, since I could not hash them, and re-run `fragments.py check`, `check_public_references.py` with the final title and body, and the quoted-passage check.
- `ErdosPowerfulFromAbc.lean:182-183` says "the values `n = 0` … are not counted"; "the value `n = 0`" reads better. Optional: a small test module for `erdos_936_two_pow_sub_one` showing `0 ∉` the set.
- FC's 364 header notes an unrefereed December 2026 preprint claiming nonexistence. The docstring's "does not prove nonexistence" stays accurate; no change is needed.
