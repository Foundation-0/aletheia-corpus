# Blood source audit

**N0** · Read-only inspection of [anomalyco/blood at dev](https://github.com/anomalyco/blood/tree/84fd4b063bcdd97e1305e833da76d99f8473705e), shallow commit `84fd4b063bcdd97e1305e833da76d99f8473705e`. Source paths start at `sources/blood/`. Receipt paths are relative to the workspace. No compiler execution or independent soundness claim. The maintainers warn of ownership gaps in `README.md:19-21`.

## Operators on dev · N0

| Input → result | Implementation | Source |
|---|---|---|
| Type and function tables → typed control-flow graph | Binders distinguish view, mutation and move. Types include array, slice, buffer, SIMD, view and mutable reference. BIR functions carry typed registers, slots, blocks, service needs, failure and mutation records. Instructions can carry ownership annotations. Shared CFG data index SSA definitions, dominators and reachability. | `compiler/ir/ty.blood:14,65-90`, `compiler/bir/types.blood:37-44,740-757,837-839,892-899`, `compiler/prove/verify_bir.blood:55-80` |
| Callee effects → admissible call | `needs` resolves services via the innermost eligible provider. A layer's dependencies look below its own slot. Failure-row inclusion checks nominal identity, with a matching tail required for forwarded callback errors. The signature summary unions host capability bits and propagates possible interruption. | `compiler/ir/sig.blood:560-574`, `compiler/check/service.blood:15-44`, `compiler/check/fails.blood:4-20,46-76`, `compiler/own/sig/summary.blood:1001-1016` |
| Place projections and loans → admissible access | A nominal declaration selects affine, copy or linear use. For a common root, only distinguished field or variant-field steps at first divergence establish disjointness. Index register identity is erased for aliasing. A live arena loan at leave raises a region error. The BIR layer checks lender kills, writes through views, uninitialized use and linear obligations at exit. | `compiler/def.blood:605-612`, `compiler/ir/place_overlap.blood:36-68`, `compiler/own/check.blood:259-263`, `compiler/prove/verify_bir_own.blood:1-8,3040-3047,6628-6651,7018` |
| Integer facts → bounds | For unsigned closed spans, meet takes intersection and join takes hull. Strict division requires a positive divisor lower bound. A separate transfer can exclude trapping paths. `Aff` denotes a single root times a positive integer scale plus an offset. Difference edges bound `a-b` or `sa*a-sb*b`. Predecessor joins weaken a shared upper bound by maximum and discard unsupported candidates. | `compiler/prove/kernel.blood:55-60,104-114,133-175,339-355`, `compiler/prove/domain/join.blood:226-241` |
| Candidate proof → checked unit | `Infer` can strengthen proven arithmetic operations. A failed existing proof claim raises `ProofInvalid`. The direct verifier checks structure, numeric obligations and ownership before wrapping the unit. The separate test oracle replays a difference-edge chain by checking its endpoints, every link, integer sum and claimed bound. | `compiler/prove/domain/check.blood:13-42,373-392`, `compiler/prove/verify_bir.blood:82-91,200-224,373-401`, `compiler/prove/witness_tests.blood:52-109` |
| Finite transition model → safety verdict | The separate verify library enumerates initial states, actions, successors and broken invariants. Breadth-first search distinguishes exhaustion from a depth or state budget stop. | `pkg/verify/model.blood:601-615`, `pkg/verify/space.blood:669-709` |

**OBSTRUCTION** · Effect rows and scoped providers support a transfer to declared operation sets. The inspected code supplies no general resumable algebraic handler rule. Affine ownership limits resource use. A one-root arithmetic fact provides no independent noise symbols. Rational zonotopes, interval Newton, conservation identities and tensor information-flow claims therefore need separate semantics and evidence in the Python prototype. IEEE rounding requires a separate model.

## Branches and open pull requests

**N0** · Git advertised 466 heads (`receipts/blood-heads.txt:1-466`). Four additional depth-one refs were inspected with `git show`. Their pins are in `receipts/blood-inspected-refs.txt:3-6`. The following are observations on those commits only.

| Ref after `origin/` | Source and observation |
|---|---|
| `feat/formal-verify` | `compiler/drive/prove_cic.blood:1-28,528-538` lowers BIR contracts to pCIC obligations and invokes a solver. The driver explicitly limits the trust boundary to BIR. This path is absent from the pinned dev tree. |
| `feat/gov-g2-pr2-range-ops` | `compiler/check/cfg_passes/range.blood:697-722` copies the loop cursor into a snapshot binder for range queries. |
| [PR 11968](https://github.com/anomalyco/blood/pull/11968) · `perf/own-flow-rpo-worklist` | `compiler/own/flow/solve.blood:1144-1165` orders borrow-origin propagation by contiguous loops. Open head matched `receipts/blood-prs.tsv:39`. |
| [PR 5864](https://github.com/anomalyco/blood/pull/5864) · `refactor/sig-effect-reach` | `compiler/own/sig/reach.blood:3-18` combines external origin, host capability bits and interruption by componentwise join. Open head matched `receipts/blood-prs.tsv:141`. |

**UNREACHABLE** · GitHub's public open-PR endpoint returned HTTP 200 on pages 1 and 2 and HTTP 403 on page 3 on 2026-12-29 UTC. The body indicated an API rate limit, with zero remaining requests. Pagination stopped. The receipt records 200 distinct open PRs, a partial inventory (`receipts/blood-pr-http.json:1-34`, `receipts/blood-prs.tsv:2-201`).
