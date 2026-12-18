# Cogentic Executive Summary — LPI-145 Wave 2
**Source:** Google Research blog (Dec 18, 2026) + arXiv:2609.40324 + nested repos
## System
Cogentic = multi-agent proof-discovery harness (natural language, not Lean-first). 9 roles: orchestrator, provers, 2x adversarial verifiers, literature reviewers, summarizers, record, ledger, process advisor, consolidation. O(100)-O(1000) calls/problem. Provers get *direction* not *method*; orchestrator/advisor forbidden from math opinions. Dead-end ledger prevents revisiting excluded bounds.
## 19 Exact Operators Broken (prior → Cogentic)
**Number theory:** 5-torsion avg O_ε(X^{1/4+ε})→**exactly 2** (Lean: 4,534 files); 3-torsion 2nd moment unbounded→**bounded** (Lean: 279 files); factoring proven L_N[1/2]→**L_N[1/3]**; factoring deterministic none→**L_N[3/4]**; discrete log n^O(log n)→**n^o(log n)** (12-yr barrier).
**Game theory:** approx Nash 1/3→**1/5** (20-yr record); fictitious play T^{-1/3}→**T^{-Θ(1/√N)}**; CE in convex games →**intractable**.
**Combinatorics/complexity:** Erdős–Hajnal P_5→**all P_k**+spiders/birds/brooms (Lean: 24 files); edge reconstruction Ω(n log n)→**1000n**; log-rank √r→**r^{1/2-ε}**; sample compression exp(O(d))→**O(d² log² d)**.
**Learning/auctions:** online inverse opt O(d ln T)→**O(d)**; Bulow–Klemperer 20,000+/side→**+2**; anytime regret √(t ln n)→**(1+o(1))√(t ln n/2)**; revenue 5.2→**3.52**; autobidding PoA 1.8→**1.5 (tight)** / 2-4/(n+4)→**2-1/(4n+1)**; prophet→**O(log log log m)**.
## Repos
- `google-deepmind/superhuman` (Lean, 855★): FutureMath/Erdos-Hajnal (24 Lean files), cohen_lenstra/ (2 PDFs + 2 Lean tarballs), aletheia/ (GD's Aletheia, arXiv:2602.10177)
- `google-research/.../cogentic_research_papers/` (12 subdirs, all 19 results)
- `1337isnot1337/integer-factoring` (5,940 files): deterministic exp(O(n/√log n)). **Cogentic's L_N[1/3] and L_N[3/4] strictly dominate this bound.**
## Cross-Pollination (Zero Smuggling)
- **lsernau/abc-lean**: GENUINE overlap — `NumberFields.lean` proves class group l-torsion ≤ C·|disc|^ε + Malle's upper bound. Complementary to Cogentic's exact 5-torsion avg=2. Shared infra: ArakelovClassGroup, discriminant bounds.
- **Foundation-0/math0**: WEAK — Ramsey/Erdős certs exist but no Erdős–Hajnal work.
- **integer-factoring**: COMPETITIVE — Cogentic strictly stronger. Repo's verification infra could independently replicate Cogentic's factoring results. No collaboration yet.
- **GD's Aletheia (arXiv:2602.10177)**: NOT Foundation-0/aletheia. "Aletheia 2" guided Cogentic on Cohen–Lenstra — meta-orchestration layer pattern.
## 5 Lightweight Aletheia Upgrades (no AGENTS.md bloat)
1. Dead-end ledger (JSONL: direction, attempt, obstruction, verdict)
2. Dual verification: individual + cross-draft blind-spot review
3. Verified fragment extraction from rejected proofs → reusable lemma ledger
4. Process advisor: cheap log summarization → pattern warnings in next prompts
5. Direction-without-method constraint (one-line prompt template)
## Concurrent External (attribution)
- Tung H. Nguyen (arXiv:2610.24887) FIRST on all P_k; Cogentic independent + Lean
- Abernethy–Lazarsfeld–Wibisono (arXiv:2610.08768): Θ(t^{-1/k}) all k, concurrent
- Li & Li (arXiv:2610.05317): ~0.31 Nash, surpassed by Cogentic's 1/5
