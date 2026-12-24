# Upstream return report · 18 December 2026

Two PRs opened from ahrazzle, both open and mergeable at the final read. GitHub confirmed one commit apiece by Ahraz Arifuddin <shahid@askaconsult.com>. Neither PR edits Lean or replaces a frozen release. No public change to the Rényi project.

## Preflight

Before editing, I read the research matrix, collaborator sweep, polynomial calculation, local sign table and writing guidance. For each live repository I inspected main, the complete tree, all open PRs with gh pr list (limit 10,000), paginated branches, code and documentation licenses, contribution rules and workflows. Each had **only main and zero open PRs**, Apache-2.0 code and CC BY 4.0 documentation. Only Barker had CONTRIBUTING.md. Its instructions and four workflows cover CI, release, Pages and registry preflight. Both other repositories use verify.yml. Main heads were unchanged on recheck.

| Repository | Base | Head | Exact change |
| --- | --- | --- | --- |
| [Progressions PR 1](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard/pull/1) | 4a2fc1396add84a07c68af23e4446991467c6341 | c1650bc134077f68bb9f1b57f45864f4051e6ce8 | [z4.patch](z4.patch) · paper/main.tex +84 −8, scripts/verify_fiber_bound.py +85, CHECKSUMS.sha256 +2 −1 |
| [Barker PR 1](https://github.com/0thernes/barker-hadamard-frontier/pull/1) | 4687b1576e90bd730573c4665d6f1958940a7f67 | 060e401839d5fa35a0dc419d3f24be0975251179 | [barker.patch](barker.patch) · examples/hadamard16.py +103, examples/README.md +15, tests/test_all.py +4 |
| [Rényi atlas](https://github.com/0thernes/erdos142-exact-renyi-entanglement/blob/53284809a1ef24f88f77af17c3a5502e19c7783e/paper/main.tex#L283-L291) | 53284809a1ef24f88f77af17c3a5502e19c7783e | skipped | Both labels and multiplication laws already correct |

## Findings and checks

**Progressions.** The two-point set {0,2} accepts the repeated tuple (0,2,0,2) under the old step condition. The corrected condition 2d ≠ 0 agrees with the Lean predicate on distinct terms. [Elsholtz and Pach](https://arxiv.org/pdf/1903.08266) already proved the criterion and the value 128. The general bound gives 33/64 at n = 5 and 55/112 at n = 6. The sharper argument gives **at most 476** in dimension five, or 474 if a fiber exceeds 16. Two searches exclude 12 anchored indices in dimension four. The independent graph search found 616 size-11 witnesses among 76,856 rooted maximal cliques. No claim of an exact dimension-five maximum or priority.

The existing oracle passed on 61,440 ordered progressions, the fiber frontier, rank five and the 13-normal SAT refutation. I supplied local executable paths in memory for CaDiCaL 2.1.2 and drat-trim 2e3b2dc. All 18 checksums and the workflow source scan passed. Tectonic compiled the paper with the same three underfull boxes as the base. [GitHub Actions](https://github.com/0thernes/erdos142-z4-4-exact128-hadamard/actions/runs/50238044728) reported action_required with zero jobs started. See [local log](z4-tests.log).

**Barker.** Fixed-order minima for [Sloane’s catalogue](https://neilsloane.com/hadamard/) follow. All indices start at zero. The last column is the negative peak on S = (0,1,2,4,8,15) after deleting row zero.

| Had.16 | All best rows | E | Merit factor | Fourth moment / 256 | −peak(S) |
| --- | --- | ---: | ---: | ---: | ---: |
| .0 | 14, 15 | 248 | 16/31 | 47/16 | −1/3 |
| .1 | 11, 13 | 200 | 16/25 | 41/16 | −3/7 |
| .2 | 10, 11 | 120 | 16/15 | 31/16 | −3/7 |
| .3 | 10, 13, 15 | 120 | 16/15 | 31/16 | −3/7 |
| .4 | 5 | 88 | 16/11 | 27/16 | −1/2 |

Had.16.3 matches the local sign table entry for entry. Its best row gains 31/15 in merit factor over Sylvester. Row energy depends on ordering. [Wu](https://github.com/KenWuqianghao/kenwu-lab/blob/colt-hadamard-boosting-gap-v1/results/colt-hadamard-boosting-gap/NUMBERS.md) gives the prior six-column comparison. The matching certificate covers all 40,040 restrictions. The independent implementation checked coefficient convolution, sign masks, pair-product invariants, primal weights and signed-row covers. All 448 optimal Sylvester supports work under XOR shifts, zero under cyclic shifts. Only the **circulant** binary count vanishes. The fourth moments are finite lower bounds for sup norms. No asymptotic claim follows.

[15 pytest tests](pytest.log), quickstart, [Clippy and five Rust tests](rust.log), exhaustive Rust replay through 24/20, [C11, sanitizers and 25,000 + 100,000 fuzz iterations](c11.log), [lint, types, axiom parity, blueprint, manifests and timestamp tampering](barker-static.log), [live citations](live_citations.log) and [71/71 applicable audit checks](barker-audit.log) passed. The branch-name audit requires main, so I committed on local main and pushed only the review branch to the fork. The manuscript and clean-room archive compiled. Figure regeneration ran in a separate checkout, leaving release artifacts untouched. No PR-triggered Actions workflow. The optional review bot skipped both PRs.

**Rényi.** The [dossier correction](https://github.com/0thernes/erdos-142-frontier-dossier/blob/93ada7e2f0a01f9f6caaf2d5dfedfc6d0055539e/paper/CORRECTIONS-2026-12-17.md) concerns a different implementation. Both groups here have centre order four, exponent four, derived subgroup C₂ and character degrees eight 1s and two 2s. The centres are C₂² and C₄, respectively, and the abelianizations are C₄ × C₂ and C₂³. Independent (maximum, maximizers, cuts) counts are (12,8,3) for (16,3) and (10,768,7) for (16,13). The [atlas oracle](renyi.log) passed all 14 groups and 68 cuts.

## Reproduction and accounting

[Proofs and extensions](SOP27_WHY_PEEL_0THERNES_CROSS.md) include the full matching argument and all 80 row normalizations. The two patches replayed onto clean base indices with identical [Git trees](replay-trees.txt). The adjacent .github.json, .remote, .ci.json, .body and .screen files preserve remote receipts, exact text and scan results.

[Parity](parity.log) compares byte-identical stdout in isolated Python with bytecode disabled, default, optimized and warnings-as-errors. Run python3 -I -B replay.py check_fibers.py check_rows.py check_groups.py check_spectra.py and supply the two public script paths to replay those too. The count is **88,855** explicit independent checks once each (165 + 80,397 + 8,208 + 85), excluding repetitions, upstream tests and mutants. [12 fiber](mutants-fiber.log) and [18 matrix](mutants-rows.log) mutations failed explicitly under optimization. New core code has zero floating literals, float calls or bare assertions. Upstream unmodified scripts retain their own assertions and timing output.

Git diff checks, automated exclusion greps and Gitleaks 8.30.1 passed on both full patches, titles, bodies and commit messages. No weights, GPU runs or local Lake builds. The requested build exclusion applies to both Lean suites. Temporary review and fork clones and disposable tools were removed with shutil.rmtree. No bytecode caches remain in the supplied files.
