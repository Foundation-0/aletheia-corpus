# Global parity over ℚ on the math0 #291 core

[HasseWeilGlobalParityDraft.lean](HasseWeilGlobalParityDraft.lean) proves all 13 requested theorems and the optional cardinal-rank companion in `Math0.HasseWeilGlobalParity`.

- Theorems 1–12 assume only ellipticity and `WeakBSDEndpoint E`. Theorem 13 adds `[Module.Finite ℤ E.toAffine.Point]`. Its companion uses the stated cardinal-rank equality instead.
- [Lean checked the signatures and endpoint equivalence](.hw-global-parity/Signatures.lean). The Formal Conjectures and pinned bsd-further definitions both use `Meromorphic F`. Only the conjunction grouping changes.
- Lean 4.34.1 compiled the draft with `-DautoImplicit=false -DwarningAsError=true` and zero diagnostics. No `sorry`, `admit`, `axiom` or `native_decide`.
- [`leanchecker -v HasseWeilGlobalParityDraft`](.hw-global-parity/HasseWeilGlobalParityDraft.leanchecker.log) returned 0.
- [`#print axioms`](.hw-global-parity/Axioms.log) gave exactly `[propext, Classical.choice, Quot.sound]` for all 14 theorems.
- [Import audit](.hw-global-parity/audit.log) found the [same 1,378 OAI modules](.hw-global-parity/HasseWeilGlobalParityDraft.oai) as FE, Parity, Zeros and RealAxis. Zero outside the 1,405 in `HasseWeilRat`. No `Energy.Analytic`, `HasOrder` or `WeakBSD` imports.

Run `bash .hw-global-parity/verify.sh` from this directory to repeat the [verification](.hw-global-parity/verification.log). All build outputs stay in `.hw-global-parity/`.
