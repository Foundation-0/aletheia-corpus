# Continuation: Compile, `leanchecker`-Verify, and Receipt `HasseWeilParityDraft.lean` & `ModularityRatDraft.lean`

**STRICT RULES:** Do NOT push, do NOT run `gh`, NEVER modify `$HOME/Projects/expedition/scratch/portals/bsd_further_1337/repo` or its `.lake/`.

Both `$HOME/Projects/expedition/scratch/portals/math0_pr291/HasseWeilParityDraft.lean` (5.3 KB) and `$HOME/Projects/expedition/scratch/portals/math0_pr291/ModularityRatDraft.lean` (10.9 KB) are ALREADY written, and the `pr291_repo` build cache is ALREADY warm!

Execute ONLY these steps:
1. Compile BOTH `HasseWeilParityDraft.lean` and `ModularityRatDraft.lean` against the warm `pr291_repo` Lean 4.34.1 cache (fixing any type/proof errors cleanly — zero `sorry`, zero custom axioms, zero warnings).
2. Run `leanchecker` on BOTH compiled `.olean` modules (must exit 0).
3. Run `#print axioms` on EVERY main exported theorem (`Math0.HasseWeilParity.analyticParity`, forced central vanishing `w = -1 → L 1 = 0`, `Math0.ModularityRat.modularity_rat`, and good-reduction projective point-count agreement) — verify strictly `[propext, Classical.choice, Quot.sound]`.
4. Confirm zero OAI modules imported outside `math0#291`'s 1,405-module closure.
5. Write a concise `<=30` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_HW_PARITY_AND_MODULARITY.md` with exact theorem signatures, `#print axioms`, `leanchecker` exit codes, module count, and honest scope notes.
