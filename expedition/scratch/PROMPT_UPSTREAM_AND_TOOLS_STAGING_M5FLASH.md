You are executing Wave 3B (Mistral-5 Flash PRIMARY) for LPI-146 & LPI-147: Preparing concrete, zero-collision upstream contribution packages (`google-deepmind/formal-conjectures` & `1337isnot1337/cops`) and an Aletheia integration plan for `Cranot/roam-code`.

CRITICAL CONSTRAINTS:
- READ-ONLY against ALL remote repos (`ZERO` `git push`, `ZERO` `gh pr create`, `ZERO` `gh issue create`! All 3rd-party contributions MUST be staged locally for PI sign-off per SOP-23!).
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` (if present) before drafting ANY external prose (issue/PR body/README). Zero internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `PQ-*`, `AUDIT-*`) and zero `[REDACTED_SECRET:unix_home_path]` host paths in ANY drafted external text!
- Remember license rules: `1337isnot1337/cops` has `license: null` (ZERO code copied into Aletheia!), `facebookresearch/atlas-lean` is permanently quarantined (`NOASSERTION` No-ML-training rider), `Cranot/roam-code` and `google-deepmind/formal-conjectures` are clean `Apache-2.0`.

Tasks:
1. **`google-deepmind/formal-conjectures` Upstream Staging Pack (`LPI-147`):**
   - Inspect exact verbatim files via `gh api` (read-only) for `FormalConjectures/ErdosProblems/{936,373,935,977,393,367,208}.lean` (save copies to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/fc_statements/` so Astra & local build can match FC's exact signatures!).
   - Inspect our 4 already-verified ready candidates in `[REDACTED_SECRET:unix_home_path]/Projects/math0/` (and check `gh pr view` on our existing `google-deepmind/formal-conjectures#10780` to match accepted style & Google CLA conventions!):
     1. OEIS `A357583` Kurkov/Bell row polynomials
     2. Erdős `#616` & `#644` regime closures (`math0#188`)
     3. All-$r$ Fuss–Catalan quasimodular `A355350`/`A355360`
     4. Weierstrass–Eisenstein all-primes $p^2$ cusp congruence (`math0 @98cc62a`)
     PLUS #5: **Erdős `#936` (all 4 parts `of_abc`)** (pure conditional `AbcConjecture → Erdos936`!).
   - Verify exact compatibility requirements for Lean `v4.34.1` (FC's pinned toolchain) and draft concise, `apros`-voiced PR proposals + exact file paths for PI sign-off.
2. **`1337isnot1337/cops` Cross-Pollination & Contribution Drafts (`LPI-146B`):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/cops_repo/src/` (especially cmds `27/28/29` Python AST readers, compact pytest reporter, and issue `#16` token regression).
   - Draft two clean, high-signal, `apros`-voiced proposals for PI sign-off:
     (a) A short, friendly license-clarification issue on `1337isnot1337/cops` (noting we'd love to contribute Lean 4 / `lake build` support and evaluate weaving it into our tooling, and asking which license she intends).
     (b) A concrete technical design + clean-room prototype patch (stored ONLY in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/cops_contrib/`) adding **Lean 4 declaration/symbol outline & bounded slice reading (`theorem`/`lemma`/`def`/`structure`/`inductive`)** + **`lake build` quiet/compact error reporter** matching `cops`'s exact single-token command conventions!
3. **`Cranot/roam-code` Aletheia Weaving Blueprint (`LPI-146A`):**
   - Check `Cranot/roam-code`'s supported language list (specifically whether tree-sitter `lean` is supported or only Python/TS/Rust/C++/etc.), installation requirements, and exact MCP `core` (17-tool) vs CLI command footprint.
   - Produce a crisp integration plan showing how `roam-code` (Apache-2.0) can slot into `aletheia-research` for `SOP-20` symbol/impact navigation across Python/C++/Rust repos (`expedition`, `siliquant`, `transverse-interp`, `optifab`) without bloating coordinator context.

Deliverables:
- Full staging & design report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/UPSTREAM_STAGING_REPORT.md`
- Compact executive summary (`<=36` lines!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/UPSTREAM_SUMMARY.md`
