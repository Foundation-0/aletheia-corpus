### Ready for Re-Review (`d8e92d84`) & Concrete Lean 4 Mechanization Targets Surfaced

Quick status update for collaborators on `#16` and upcoming `mcproof` verification tracks:

#### Done (Live on This PR @ `d8e92d84`, `AUDIT-089R2 VERIFIED`)
- All `7/7` findings from `@orda-aska` Review `6011158111` are closed and independently re-verified:
  - Default & strict best-turn retention (`allow_early_stop`, `forbid_subtier_early_stop`) + checkpoint invalidation on `max_turns` shrink (`4 -> 2`) and `max_turns == 1` policy flips.
  - Hardened `_citation_text_visible` rejecting invisible formatting/filler characters AND Unicode `Mn` Variation Selectors (`\ufe00`, `\ufe0f`, `\U000e0100`, `\u180b`) while accepting legitimate NFD base+combining text (`"e\u0301"`).
  - Fail-closed omitted `control_records` across both API and live `mcproof audit-cert` CLI, plus `tiktoken`-blocked pure-stdlib execution.
- Offline test receipts on `d8e92d84`: **`99 passed, 31 skipped`** (`0` failed), **`47/47` (`100%`)** named rules in `domain_protocol.py` covered, **`74/74` (`100.0%`)** single-guard AST deletions killed (`0` survivors), and `aletheia v2.0.0 safety-scan clean=True` (`0` findings).

#### Doing & Planned — Concrete Lean 4 Mechanization Targets for `mcproof`
Two newly `VERIFIED` pure-$\mathbb{Q}$ / pure-$\mathbb{Z}$ studies in our continuous-flow stream (`Foundation-0/cave-expedition#1`) surfaced concrete, self-contained Lean 4 targets well-suited to `mcproof`'s verified repair-loop harness:
1. **Alpöge–Deligne Sign-Only Proof Finite-Field Cores (`AUDIT-098R VERIFIED`, `hexagonmath.org/2611.00789v1`):**
   - Immediately formalizable in Mathlib without waiting for full étale cohomology: the exact $\mathbb{Q}(z)$ effective-pole non-cancellation core (`HS-01`/`HS-02`), path-Parseval identities (`HS-03`), Noether fibre cap, finite-field witnesses `W1`–`W5` (including characteristic `p = 2` over $\mathbb{F}_2, \mathbb{F}_4$), and our exact 2×2 matrix witness for the Hexagon v1 L89–91 **`AD-03`** Kummer extension erratum ($F T F^{-1} = T^{1/q}$, indecomposable rank-2 with weights $-2$ and $0$).
   - The étale-cohomology layer (`SG-08..11`) cleanly factors behind a 5-axiom perverse-free interface (`AD-02b` Artin vanishing on quasi-finite closed immersion $\Gamma$).
2. **Combinatorial Weighing & Hadamard Lean 4 Certificates (`AUDIT-101R2 VERIFIED`, `generalised.si`):**
   - Independent audit confirmed `CW120_180.lean` (`CW(120,36)` & `CW(180,36)`) and `Good5355.lean` (`H_212` & `H_220`) are pure (`0` `sorry`/`sorryAx`/`axiom`/`native_decide`, verified via `by decide +kernel`), providing concrete positive templates for `mcproof` to extend to additional circulant weighing matrices (`CW(98,16)`), Williamson/T-matrix identities, and `RDS(364,2,243,81)`.

Ready for re-review on `#16`; happy to follow up with Lean 4 benchmark fixtures once `#16` lands!
