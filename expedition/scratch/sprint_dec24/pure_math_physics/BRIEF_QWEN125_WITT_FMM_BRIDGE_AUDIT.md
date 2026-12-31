# Blinded Independent Pure-Mathematics Referee Report: Ternary L_3* >= 13, Repaired Order-7 Minimum 28, Universal <2,2,2> Mod-4 Liftability, and Fixed-Target Mod-4 Obstructions for Rank-47 <4,4,4> & Rank-96 <5,5,5> FMM Schemes

You are an independent pure mathematician refereeing two read-only files in the current directory:
1. `report_witt_fmm_bridge.md`
2. `verify_witt_fmm_bridge.py`

IMPORTANT READING DISCIPLINE: Read files in `<=450`-line slices so nothing is ever truncated!

## Referee Mission (Read-Only — Output Full Structured Report Directly!)
Start your response with a single-line header:
`VERDICT: PASS | PASS_WITH_FIXES | REJECT | P0: <n> | P1: <n> | P2: <n>`

Perform an adversarial line-by-line proof & code audit on EVERY claimed theorem:
1. **Ternary Unrestricted Lower Bound `13 <= L_3* <= 32` (`55,050` new rank-8 systems):**
   - Verify whether ALL possible ternary mode-dimension triples & pair-rank configurations at length `L = 12` are exhaustively ruled out with zero skipped shapes, zero hidden dimension caps, and sound orbit covers!
2. **Repaired Binary Order-7 Minimum `28` (nontrivial factor spans & free-orbit lists):**
   - Scrutinize EVERY symmetry-reduction / averaging / orbit-XOR assumption! Confirm explicitly that the two classic failure modes (false per-orbit label-XOR necessity; unproved averaging reduction to invariant detected subsets) do NOT appear here, and verify the exact scope of the hypotheses!
3. **Universal `<2,2,2>` Mod-4 Liftability Theorem (at EVERY rank!):**
   - Check the proof that EVERY binary (`F_2`) decomposition of `<2,2,2>` lifts modulo 4 (fixed target!) at EVERY rank $R$! Is there ANY gap between unconstrained `4×4×4` zero-carry and fixed-target `<2,2,2>` liftability (remember: the target tensor $M_{\langle 2,2,2 \rangle}$ is FIXED mod 4!)? Check carefully whether the proof genuinely keeps $M_{\langle 2,2,2 \rangle}$ fixed mod 4 or accidentally perturbs $M$!
4. **Fixed-Target Mod-4 Obstructions for Rank-47 `<4,4,4>` and Rank-96 `<5,5,5>` (even allowing independent coefficient signs!) + `<3,3,3>` Rank-23 Flip Components (385 vertices):**
   - Verify the exact mathematical formulation of fixed-target mod-4 liftability AND independent-coefficient-sign liftability (and distinguish fixed-target vs `GL(Z/4Z)`-gauge equivalence honestly!).
   - Verify how the dual detector certificates for `<4,4,4>` rank-47 and `<5,5,5>` rank-96 work in `verify_witt_fmm_bridge.py`: is the linear system exact, does the script verify exact mod-2 equality $T \equiv M \pmod 2$, does the dual detector annihilate every tangent direction AND every independent sign flip while pairing to `1 mod 2` with the carry tensor?!
   - Verify the `<3,3,3>` rank-23 flip-graph exploration (385 vertices across 2 complete components) and check for any hidden assumptions.
5. **Classify EVERY finding as `P0` / `P1` / `P2` with exact `file:line` citations!**
