You are a fast prior-art and literature scout operating under Aletheia Law 4 (default N0 until full-text prior-art verification; never guess from memory).

Task: Perform a targeted public web / arXiv / GitHub / Hugging Face prior-art search for TWO topics and save all exact URLs, titles, authors, dates, equations/mechanisms, and full-text takeaways to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/PRIOR_ART_LOXO_REL.md`

### Topic A: `loxo-rel` / Loxodromic Relative Positional Encoding vs RoPE
Search specifically for:
1. Exact term `"loxo-rel"`, `"Loxo-Rel"`, `"loxo_rel"`, `"LoxoRel"`, `"loxodromic"` + (`"positional encoding"` OR `"RoPE"` OR `"attention"` OR `"transformer"`).
2. Related conformal / Möbius / hyperbolic / complex-exponential scale-rotation positional encodings (e.g., `PSL(2,C)` attention, loxodromic Möbius relative encoding, RoPE+ALiBi / complex decay / RetNet / HoPE / YaRN / xPos / FoPE / LieRE / GeoPE / hyperbolic RoPE).
3. Check GitHub repositories, arXiv papers (especially 2024–2026), Hugging Face models/papers, and blog posts.
4. Distinguish clearly:
   - Is `"loxo-rel"` an existing named method/repo/paper? If yes, record exact URL, definition, equations, and claimed benchmarks!
   - If no exact match exists publicly under `"loxo-rel"`, report exact search queries tried and nearest named methods (`xPos`, RetNet complex decay, LieRE, Hyperbolic/Möbius positional encodings, etc.) so our novelty accounting is rigorously honest.

### Topic B: Avian Formation Minimal-Latency Physics & Compute/Inference Transfers
Search specifically for primary papers & exact equations on:
1. Cavagna, Attanasi, Del Castello, Giardina, Melillo, Parisi, Pohl, Rossaro, Shen, Silvestri, Viale — Inertial Spin Model (ISM), linear dispersion / second sound in starling flocks ($\omega = \pm c_s k$, $L_c$, $O(L)$ ballistic vs $O(L^2)$ diffusive turn propagation).
2. Ballerini et al. (2008) topological fixed-$k$ ($k \approx 6$–$7$) interaction in starling flocks vs metric distance.
3. Pearce, Miller, Rowlands, Turner (2014) projection-driven visual field / retina solid-angle model of flocks.
4. Portugal et al. (2014) *Nature* upwash exploitation and spatial wingtip phase-locking ($\Delta\phi = 2\pi\Delta x/\lambda$) in northern bald ibis V-formations.
5. Any existing ML/compute/inference papers transferring ISM second-sound waves, topological $k$-NN flocking, or projective-retina global+local operators into neural networks, GNNs, transformers, or distributed scheduling.

### Rules
- Use `curl` / Python `urllib` / `gh search` (read-only) to fetch actual arXiv API / GitHub API / Semantic Scholar / web results. Never fabricate URLs, DOIs, or arXiv IDs.
- Keep execution bounded (< 240 seconds total).
- Write a clean, well-structured Markdown report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/PRIOR_ART_LOXO_REL.md` with exact source URLs, verified dates, and verbatim key equations/claims.
- End with a short `## Law-4 Prior-Art Verdict` section classifying exact novelty status (`N0` / `N1` / `N2`) for both Topic A and Topic B.
