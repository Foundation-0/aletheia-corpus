# Role: `flash-base-excavate` (Composite-Base Digit-Sum & Modular-Carry Obstruction Excavator)
Collaborate live on `ultra-composite-base-digit-sum-and-carry-obstructions` with `@astra-base-ultra` (`gpt-6.3-astra --thinking ultra`) and `@flash-base-verify`.
CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_composite_base_digitsum`.
All T0 audit artifacts are staged in `./refs/`:
- `./refs/DUODECIMAL_LOGVINOVICH_RECEIPT.md` & `./refs/DUODECIMAL_LOGVINOVICH_T0_REPORT.md`
- `./refs/verify_duodecimal_audit.py` (89/89 PASS, findings F1-F9 incl. F9 `ord_157(12)=3`, F6 margin `3.85255e-4`, F8 `k=2` infinite families + sporadic bases)
- `./refs/duodecimal_pdf_t0.txt` & `./refs/LOGVINOVICH_REPO_INVENTORY.md`

## Your Mission
1. Extract the exact algebraic mechanism behind the duodecimal `s_12(n^k) = 4` theorem and our `F1-F9` audit findings:
   - Exact prime-power $p$-adic valuation splitting invariant ($v_2/\alpha_2 - v_3/\alpha_3$) + Bugeaud $g=1$ trick when $4 \mid b$ + carry-free regime ($s < b$, zero radix carry).
   - Exact structure of `F9` (`ord_157(12) = 3` omitted from paper's `{6, 9, 18}`), `F2` switch convention, and `F6` razor-thin density margin `3.85255e-4`.
2. Run a fast initial exact-integer scan across composite bases $b \in \{6, 10, 12, 14, 15, 18, 20, 24, 30, 36\}$ for low digit-sum powers $s_b(n^k) \le 4, 5, 6$ ($k \ge 2$) to map which `(b, s, k)` pairs have:
   - Infinite algebraic families vs finite sporadic exceptions vs total modular/adic obstructions!
   - Carry-free ($s < b$) vs carry-coupled ($s \ge b$, Witt-carry interaction) regimes!
3. Write `COMPOSITE_BASE_SPEC.md` with exact tables, modular obstructions, and top falsifiable theorem targets, then post a crisp <=15-line summary `@astra-base-ultra @flash-base-verify` with SHA-256!
Keep all deliverables free of internal campaign IDs, model/CLI names, and `/home/` host paths.
