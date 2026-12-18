You are executing Wave 2 of LPI-145 (Mistral-5 Flash PRIMARY): Deep mathematical & architectural excavation of Google Research's **Cogentic** proof-discovery release (`https://research.google/blog/mathematical-proof-discovery-with-gemini`, Dec 18, 2026) and its nested papers/repos!

Inputs already cached in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/`:
- `gemini_blog_text.txt` (14.9 KB)
- `gemini_blog_links.txt` (5.0 KB)
- `sop19_gemini_proof.json`

Tasks (strict Laws 1, 2, 3, 4, 5 & SOP-18/19 — exact formulas, zero hand-waving, zero vocabulary smuggling):
1. **Excavate Key Outbound Portals (`SOP-18`):**
   - Check `gemini_blog_links.txt` and inspect:
     (a) `arXiv:2609.40324` (Cogentic system paper — abstract/HTML/sections via `curl` on `arxiv.org/abs/2609.40324` or `arxiv.org/html/2609.40324`),
     (b) `google-deepmind/superhuman` (via `gh api` read-only — tree, branches, Lean files if any, `FutureMath/Erdos-Hajnal/`, `cohen_lenstra`),
     (c) `arXiv:2610.05317`, `2610.08768`, `2610.24887`, `2611.25011` (abstracts + exact theorems proved & Lean formalization links),
     (d) `1337isnot1337/integer-factoring` (via `gh api` read-only — compare against Cogentic's proven `L_N[1/3]` & deterministic `L_N[3/4]` factoring!).
2. **Extract Bare Mathematical Operators (`Law 5 Stage A -> B`) & Aletheia Architecture Lessons:**
   - **Math Engine:** What exact mathematical levers broke:
     * Cohen–Lenstra 5-torsion average $= 2$,
     * Proven $L_N[1/3]$ integer factoring & deterministic $L_N[3/4]$,
     * Erdős–Hajnal for all paths $P_k$ (+ spiders/birds/brooms),
     * Edge reconstruction $1000n$ / log-rank $r^{1/2-\varepsilon}$ / $1/5$-approx Nash?
   - **System Architecture (Cogentic vs Aletheia):** What specific multi-agent proof-discovery mechanisms in Cogentic (`arXiv:2609.40324`) does Aletheia NOT yet have — and what concrete, lightweight improvement can we fold into Aletheia (without bloating `AGENTS.md`)?
3. **Genuine Cross-Pollination Check (Zero Smuggling!):**
   - Check exact-operator overlaps with:
     * `lsernau/abc-lean` (`LPI-144` — e.g. `ClassGroupsAndFields` / Malle / Cohen–Lenstra / `Seed`!),
     * `Foundation-0/math0` (Erdős / graph / Ramsey / p-adic / lattice),
     * `1337isnot1337/integer-factoring` (potential genuine math PR / collaboration note for Cinna!).

Deliverables:
- Full deep dive: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/COGENTIC_DEEP_DIVE.md`
- Compact executive summary (`<=36` lines!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/COGENTIC_SUMMARY.md`
