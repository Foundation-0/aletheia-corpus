# RECEIPT W18 — AutoPrize Excavation (LPI-221) — 2026-12-21 UTC

- Site status: autoprize.org fully public, HTTP 200 on /, /docs, /challenges, /challenge, /leaderboards, /faq + 4 JSON APIs; no CAPTCHA/auth/anti-bot gates; nothing bypassed.
- Tracks: (1) $1,000 FP32 matmul prize vs OpenBLAS, closes 2027-01-01 23:59 UTC, 20,942 entries; (2) 7,646 Lean 4.36.0 specs (Init/Std only, no sorry), 5,461 solved / 2,185 open; (3) MCP Open Problems Registry at mcp.autoprize.org/mcp (~3,000 problems, free).
- Submission formats: matmul POST /api/submit {author,contact,name,size,code} defining challenge_gemm, 7/10min/IP; Lean POST /api/impossible/submit {problem,code,author,contact}, prove theorem solution : Autoprize.Statement, 70/10min/IP. Full spec: scratch/portals/autoprize/REPORT_W18_AUTOPRIZE_EXCAVATION.md; raw snapshots in raw/.
- Open problems found: 2,185 total — 2,180 Linux Kernel Verification specs + 5 non-kernel (Raft safety, PBFT agreement, red-black delete invariants, k-limb Montgomery REDC, TLS 1.3 Dolev-Yao).
- Law-5 cross-check vs verified corpus (math0/f0/continuum/silikernels): 0 red-black, 0 Montgomery, 0 consensus, 0 TLS, 0 kernel-verification, 0 FP32 GEMM microkernel holdings. Strassen/thinmatmul holdings are exact-arithmetic theory, not FP32 kernels.
- Top convergence matches: NONE. Ranked: 0 IMMEDIATE_SOLVE, 0 STRONG_ADVANTAGE, 1 WATCH_ONLY (check MCP registry status before future math work), 5 SKIP.
- Verdict: NO_HIGH_LEVERAGE_MATCH. Recommended strike: none. No external submission made (SOP-23 gate intact); MCP report_attempt not called.
