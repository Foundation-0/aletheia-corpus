# Upstream PR Eligibility Summary (read-only check, 2026-12-18)

| Repo | Archived/Disabled | License | Toolchain | CLA / Policy | External PRs | Target-file collision | Fork (ahrazzle) | Ready? |
|---|---|---|---|---|---|---|---|---|
| lsernau/abc-lean | no/no | Apache-2.0 | v4.36.0 | No CONTRIBUTING.md, no CLA, no AI policy | 0 PRs ever | n/a (abc challenge repo, no Erdos files) | No fork | Fork needed; maintainer-discretion, no written rules |
| google-deepmind/formal-conjectures | no/no | Apache-2.0 | v4.34.1 | Google CLA required; issue-first; `category` tags; formal_proof must link Palomar; solved-only additions banned in Arxiv/OEIS/Mathoverflow; proofs ≤25-50 lines | Active externally (30 open on latest page, 1000+ merged) | All 7 files + Wikipedia/ABC.lean exist; 977/935/373 already have merged `of_abc` solved variants; open PRs on 936 (#10594), 367 (#8117), 373 (#9603,#10390), 393 (#10405), ABC (many) | **Fork EXISTS** (PR #10780 already open) | Branch-ready now; pick unclaimed variants (936 factorial, 208, 393 main) |
| facebookresearch/atlas-lean | no/no | Apache-2.0 + "no ML training" header (NOASSERTION) | v4.36.0 | **Meta CLA required** (code.facebook.com/cla, `guard` check); Mathlib style + copyright header on every Lean file; contributions under repo LICENSE | Active externally (680 erdos PRs) | No nodes for 936/977/367/935/373/393/208 or abc — zero collision, zero scaffold | No fork | Fork + Meta CLA required first; net-new area |

## Key findings
- All three repos: active, not archived, forking allowed, default branch `main`.
- Only **formal-conjectures** has an existing ahrazzle fork — fastest path, but heavily collided on abc-related variants.
- **atlas-lean** has a hard Meta CLA gate and none of the target problems present.
- **abc-lean** has zero contribution policy and zero PR history.
- No forks or PRs were created; all queries read-only.
