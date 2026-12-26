# EXEC SUMMARY — Wave 3B (2026-12-18, read-only, 0 PRs/issues opened)
## LPI-147 — formal-conjectures (Apache-2.0, Lean v4.34.1, Google CLA)
- 7 ErdosProblems files fetched → `fc_statements/`. PR #10780 style studied.
- Toolchain gap: FC=v4.34.1, math0=v4.36.0. Per-candidate re-check required.

### 5 staged candidates (zero collisions)
| # | Candidate | FC target | Status |
|---|-----------|-----------|--------|
| 1 | OEIS A357583 Kurkov/Bell row polynomials (144 LoC) | New `OEIS/357583.lean` | READY |
| 2 | Erdős #616/#644 regime closures (2330 LoC, 13 thms) | Variants in `616.lean`/`644.lean` | READY |
| 3 | All-r Fuss–Catalan A355350/A355360 (~800KB) | New `OEIS/{355350,355360}.lean` | READY |
| 4 | Weierstrass–Eisenstein p² cusp congruence (8247 LoC) | New OEIS file | READY |
| 5 | Erdős #936 all-4-parts `of_abc` | New variants in `936.lean` | NEEDS_PROOF |

- 4 draft PR bodies (apros-voiced, zero internal IDs/host paths) in full report.
- Gate: CLA + v4.34.1 compat + Palomar + PI sign-off, THEN `gh pr create`.
## LPI-146B — cops (license: null → QUARANTINED)
- Inspected: cmds 27/28/29 (Python AST), ID registry, compact pytest. Issue #16: +17.8–45.3% token regression.
- **(a)** License-clarification issue drafted. NOT submitted.
- **(b)** Lean 4 prototype in `cops_contrib/`: cmd 100 `lean-outline`, 101 `lean-read`, 102 `lean-slice`, 103 `lake-build` (JSON: 600-603). Zero cops code copied.
## LPI-146A — roam-code (Apache-2.0, 518★, v14.4.0)
- **Lean NOT supported**: `.lean` absent from EXTENSION_MAP, no extractor/grammar.
- 28 languages, 288 CLI cmds, 259 MCP tools (17 `core`), zero API keys.
- **Plan**: `core` preset → Aletheia SOP-20 symbol navigation on Python/C++/Rust repos. Replaces `rg` with `roam_uses`/`roam_impact`.
## License compliance
| Repo | License | Status |
|------|---------|--------|
| formal-conjectures | Apache-2.0 | Clean — stage for PI |
| roam-code | Apache-2.0 | Clean — plan ready |
| cops | **null** | **Quarantined** — license issue first |
| atlas-lean | NOASSERTION | **Permanently quarantined** |

Full: `UPSTREAM_STAGING_REPORT.md`. Prototype: `cops_contrib/`.
