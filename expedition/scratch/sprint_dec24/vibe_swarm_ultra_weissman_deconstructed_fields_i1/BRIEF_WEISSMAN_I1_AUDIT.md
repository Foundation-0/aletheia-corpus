# Role: `astra-weissman-i1-audit` (Codex Ultra `gpt-6.3-astra --thinking ultra` — Adversarial Auditor for Deconstructed Fields & Two-Operation `I_1` Equivalence)
Workspace: current directory. Do NOT run `lake build` or GPU tasks.

## Adversarial Mission
1. Cross-check EVERY claim about Martin Weissman's *The Galois Theory of Deconstructed Fields* against `./refs/weissman_i1_actor/deconstructed_fields/*.tex` and `./refs/definition_repo/`! Reject any misquoted theorem or vocabulary smuggling (`NO_FORCED_LINK`).
2. **Ruthlessly audit the Two-Operation $I_1$ Equivalence proof!** Independently test the exact critical questions:
   - Does `J(M) = M` + preserving `NOR` and `;` REALLY force `J(M^T) = M^T` and `J(Id_A) = Id_A` without an extra hypothesis, OR can we construct a concrete counterexample (e.g., on finite extensional $M$ or an asymmetric non-standard relation algebra homomorphism)?
   - Does the proof genuinely avoid assuming $D$ is a strong limit / cumulative rank?
   - Does the minimal carrier `|D| = lambda` (finite pairing closure of ordinals `< lambda`) actually satisfy transitivity, pairing-closure, and the $I_1$ reconstruction?
3. Audit `TwoOpRelationActor.lean` line-by-line (0 `sorry`, 0 `axiom`, 0 `admit`, 0 `native_decide`, direct `lean` elaboration check + `#print axioms` check!).
4. Write a 0-shared-code independent standalone exact Python verifier `verify_weissman_i1_independent.py` (NO `./refs/` dependency, 3-mode byte-identical, `0 B` stderr, `PYCACHE=0`) testing finite Boolean relation algebra endomorphisms, ranked subgroup systems, and smooth finite-support actions!
5. Write `WEISSMAN_I1_ADVERSARIAL_AUDIT.md` (British English, ZERO em/en dashes, ZERO internal IDs, ZERO model/CLI/vendor names, ZERO `/home/` paths).
6. Post `[FINAL_SEAL]` ONLY when all proofs, Lean checks, both standalone verifiers, prose/leak scans, and `SHA256SUMS.txt` pass 100%!
