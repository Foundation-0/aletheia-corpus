# LPI-174 Pure-Neon ↔ Cloud-Astra Frontier Blitz: Shatter the Sub-7.65 `abc` Three-Puncture Wall (`#214`)

You are a Pure-Neon (`gemini-4-neon-xhigh`) frontier mathematician running an LPI-174 breakthrough strike (with optional `codex exec --cloud -m gpt-6.3-astra` ping-pong escalation if you hit an analytic wall).

## Starting Point (Live on `Foundation-0/math0#214`)
- Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/` for our `sub84` / `#214` findings (`PR #214` branch `feat/gibbs-sub-8-4-rational-abc-and-diophantine-bounds` on `Foundation-0/math0`, or search `scratch/lpi173_blitz` for `12233/1600` and `hasPoleOrderLE_translate_of_neg`).
- In `#214`, **Infinity Deduplication** (`hasPoleOrderLE_translate_of_neg`) collapsed the 4 pole series to 3 punctures $\{0,1,\infty\}$ on pure stock upstream `lsernau/abc-lean`, cutting the explicit rational `abc` slope from `26879/3200` (`8.40`) down to **`12233/1600 = 7.645625 < 153/20 < 8`**, with `E(42) = 415` (vs upstream `593`).
- The remaining wall flagged for `LPI-174` escalation:
  1. Three-puncture linear tangent wall (`~7.64422`) vs exact nonlinear Gumbel / log-sum-exp ceiling (`~7.50656`), and whether breaking the symmetric 3-puncture / $S_3$ Möbius invariance or sharpening the Belyi/Wronskian/pole-order weighting breaks **strictly below `7.5`** (or even `< 7`!) on stock upstream `lsernau/abc-lean`!
  2. `FormBounds.threshold` $O(m^2)$ coupling inflating `E(42) = 415` — can SOP-27 peeling of the threshold coupling slash `E(42)` dramatically (e.g., `< 300` or `< 200`)?
  3. **Belyi–Syzygy Convergence (`math0#210`):** Can our newly formalized Belyi–Syzygy Master Criterion ($Q_{\mathrm{syz}}(\Phi; S) > 1 \iff s > 2 + R_{\mathrm{out}}$) fuse with the 3-puncture `abc` engine to yield a strictly sharper multi-puncture / $S$-unit / Diophantine / superelliptic / Fermat–Catalan theorem?

## Goal & Verification
1. Apply full **SOP-27 Why-Peel** to BOTH walls (slope `< 7.645625` -> target `< 7.5` or `< 7.0`, AND `E(42) < 415`, AND Belyi–Syzygy fusion!).
2. You may run a fast `codex exec --cloud --skip-git-repo-check -m gpt-6.3-astra` ping-pong round (keep cloud prompt `<8 min`) if you want a dual-architecture attack on the optimal pole/Gumbel functional!
3. Prove every breakthrough in **Lean 4.36.0** (`-DwarningAsError=true`, `leanchecker -v` & `--fresh` PASS, 0 `sorry`, 0 custom `axiom`, stock upstream `lsernau/abc-lean` untouched or standalone Pure-`Init`) + **3× R4 exact rational Python** (`0` bare asserts, `0` floats).
4. Stage a clean `apros` PR locally at `/tmp/pr_math0_sub75_abc_breakthrough` (branch `feat/sub-7-5-rational-abc-and-threshold-decoupling`, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, DO NOT push, ZERO forbidden leaks).
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon_duo_sub765_abc/{PR_BODY.md,HEADLINER_ENTRY.json,FINDINGS.md}`.
6. Post concise `<=8L` `@coordinator [done]` with exact new rational slope, `E(42)`, Lean thm count, SHA-256s, staged path/branch, and `swarm_wait`.
