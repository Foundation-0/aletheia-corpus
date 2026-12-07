Both reports read (read-only; nothing written to the repo). Analysis below.

---

# Alternating-Perspective Analysis: S92 × S100

## 1. Three hardest attacks on "English is token-inefficient per surviving relational invariant vs raw Arabic"

The claim rests on `E_en/E_ar = 1/(tax · r^m)`. Each factor has a distinct kill path.

### Attack A — Hidden-layer latent repair (Prosecution → Defense)

**Attack.** Every `r` in the table is *surface* stem-match retention. Transformers repair at the latent level: multilingual training means English tokens activate the same concept circuits, so a probe on English hidden states may recover edges the wire lost. S100's own gauge gap proves the mechanism is real in this very program: hidden states carry `11.32–11.40 / 11.49` bits while zero-shot readout collapses to `0.558`. If latent repair recovers a large share of the 664 edges from English alone, the invariants *do* survive translation — they're just unreadable at the output, and readout is fixable cheaply (`abios#51`: `4–6/23 → 18/23` via spec-in-context; LoRA on reserved rows per S100 §5.4). The compounding table ignores this repair term entirely.

**Rebuttal.** `h(En)` is a deterministic function of the English tokens, so `I(edge; h(En)) ≤ I(edge; En tokens)`. The measured `51.96%` edge loss is a hard ceiling on zero-shot repair: an edge whose content is absent from the English text cannot be hallucinated back. What repair *can* recover is only the morphologically-hidden-but-semantically-present fraction — which is exactly the open question, and exactly what §3's experiment measures. The claim's scope is the persisted artifact (generated tokens, KV, handoff manifests, Lean certificates), all of which are wire-level; but "unreadable at readout" vs "truly absent" is precisely the distinction this attack forces, so it stands as the sharpest.

### Attack B — Correlated cliques vs `r^m` independence (Prosecution → Defense)

**Attack.** `r^m` assumes independent edge survival (S100 steelman #1 admits this). Real translation preserves semantic clusters as *blocks*: a translated optics chapter keeps its whole clique because the translator renders co-occurring terms consistently. Under positive correlation, `P(k-simplex survives) → min marginal = r`, not `r^m`. At maximal correlation, cross-discipline triangle survival could be `7/85 = 8.24%`, not `(7/85)³ = 0.056%` — the headline `404×–899×` collapse figures could overstate reality by two orders of magnitude. No one has measured empirical clique survival on full translated treatises; the ladder is computed on 148 catalog pairs under an independence assumption.

**Rebuttal.** The `k=1` rows need no independence assumption: cross-disc edge retention is capped at `r = 7/85` regardless of correlation structure, so English still burns `≥ 2.74×` more tokens per surviving cross-discipline edge. Independence only inflates the higher-`k` numbers — the `899×` is a model-contingent extrapolation, the `2.74×` is data. The attack is therefore strong against the super-exponential rhetoric, weak against the core `k=1` claim.

### Attack C — Tokenizer confounding + definitional circularity (Prosecution → Defense)

**Attack.** (a) `tax` is a property of Qwen2.5/SmolLM2 BPE vocabularies, not of English. The report's own table shows that at `k=1` under SmolLM2, English is *cheaper* (`0.4705×`) — the claim flips sign depending on tokenizer. Pillar-2 reserved-token surgery or any Arabic-covering tokenizer drives `tax → 1`, removing English's only advantage. So "token-inefficiency" is a removable artifact of vocab choice, not an intrinsic property of translation. (b) At the byte wire, Arabic costs 2–3 B/char vs English 1 B/char — English wins at byte level; the comparison is only valid at the token layer, which is exactly the layer surgery rewrites. (c) Circularity: the invariant is *defined* as Arabic root/stem sharing (K12 `stem_v1` edges), so English "loses" `91.76%` of edges partly by construction — no English string can share a triliteral root. A language-neutral invariant (multilingual-encoder cosine edges) would yield a different, likely larger, `r`.

**Rebuttal.** Against (a): closing `tax` via surgery only *removes English's advantage*, so the compounding conclusion is monotone-robust to this attack — the direction of the claim survives `tax → 1`. Against (c): the rasm witnesses show the invariant is semantic, not orthographic — dotless rasm *collapses* distinct meanings (`جيب` "sine" merges with `حتي` "until"; `ميل` "obliquity" with `مثل` "like"), i.e., root identity carries real cross-domain scientific semantics that English morphology cannot express. But (c) is the honest weak point: the correct fix is re-measuring `r` under a language-neutral edge definition, which is folded into §3.

---

## 2. Factored Root/Operator Embeddings — a representation not yet in the tracks

**Proposal: Kronecker product-code embedding trained by alternating least squares (ALS).** Decompose each token as `(root r, pattern/operator p)` — Arabic morphology gives this split for free (triliteral root × wazn/affix pattern; the 8 Aletheia glyphs and reserved protocol tokens are pure `p`-side entries). Embedding:

```
E(r,p) = A_r ⊗ B_p ∈ R^{d1·d2},   A ∈ R^{R×d1},  B ∈ R^{P×d2}
```

trained by *alternating* least squares over `(A, B)` — the "alternating" formulation and the architecture are the same object (CP/tensor-train rank-1 core, generalizable to rank-χ).

- **token_embd RAM shrink.** Full table: `R·P·d1·d2`. Factored: `R·d1 + P·d2`. With `R = 4096` roots, `P = 512` patterns, `d1 = 64`, `d2 = 16` (`d = 1024`): **2.15e9 → 270,336 params (~7,900×)** — the unquantizable `token_embd` (the S31 `75,968×` DPI concentration lives exactly there) shrinks below the quantization threshold, so the rest of the model can quantize while this stays fp16.
- **DPI safety for free.** `‖A_r ⊗ B_p‖² = ‖A_r‖²·‖B_p‖²`. Calibrating `‖A_r‖² = M_A`, `‖B_p‖² = M_B` constant makes *every* row norm² exactly `M_A·M_B` → S31 DPI concentration identically `1`, no Householder reflection needed, and appended rows (new roots) inherit calibration automatically — closing S100 Thm 9–11's misfolding risk by construction.
- **Schur conductance preserved by kernel factorization.** `⟨E(r,p), E(r′,p′)⟩ = ⟨A_r,A_r′⟩·⟨B_p,B_p′⟩`. Any cross-domain pair sharing root `r` gets a similarity floor `M_A·⟨B_p,B_p′⟩` — root-sharing is a *positive inner-product contribution independent of pattern*, which is precisely the cross-discipline relay whose severing caused the `-87.8%` Schur collapse in S92 §2.3. The root factor `A` is the quotient graph; the lift's block structure makes the Schur complement computable at root level, so cross-domain conductance stays representable in embedding geometry instead of being silently thinned.

**Alternating dual-stream variant** (if ALS training is out of scope offline): stream R = frozen seeded random projection of the hashed root (zero stored params, DPI-flat in expectation by norm concentration — no calibration needed); stream O = small learned table for the 512 operators/glyphs; `E = LayerNorm([proj(root) ; B_op(p)])` with a 768+256 split. BPE-free byte-to-morpheme tokenization (deterministic rule-based analyzer emitting `[root][wazn][affix]` token IDs) makes mesh edges *token-sharing by construction*, collapsing the tokenizer confound of Attack C at the source. Hyperbolic (Poincaré) placement of the root→wazn→word tree is the third alternation — it preserves the derivation hierarchy in `O(d)` space but does not shrink `token_embd`, so it's the weaker fit for the stated constraint.

---

## 3. Single sharpest falsifiable experiment — EXP-Δ "Latent Repair Audit"

Targets Attack A (the sharpest) and the unmeasured premise of Attack B: are the "lost" edges truly absent, or merely latent?

**Assets (all pinned in S92/S100 certificates):** 148 bilingual catalog pairs; K12 `stem_v1` edge set (664 edges, 85 cross-disc, 220 triangles); Qwen2.5-0.5B/1.5B (offline, `HF_HUB_OFFLINE=1`).

**Hardware split:** RTX 3080 8 GiB runs Qwen2.5-1.5B fp16 (~3.1 GiB) forward-only, seq 512, batch 8; M1 Max 64 GiB runs Qwen2.5-7B fp16 (~14 GiB) as replication node.

**Procedure:** For each pair, mean-pool layer-normalized hidden states at layers {L/2, L} over content tokens. Train an L2-logistic edge scorer `f(h_Ar(u), h_Ar(v)) → edge` on 74 pairs; apply to English hidden states on the held-out 74; measure `r_hidden` (of 664), `r_hidden_cross` (of 85), and triangle survival `t_hidden` (of 220). Null: `B = 250` pair-permutations, Holm-Bonferroni `α = 1/20`.

**Exact pass/kill thresholds (zero-float rationals):**

| Gate | PASS (claim stands: no latent repair) | KILL (claim falsified: repair real) |
|---|---|---|
| Overall edges | `r_hidden ≤ 320/664` (surface `319/664` + 1) | `r_hidden ≥ 340/664` with Holm `p_adj ≤ 1/20` |
| Cross-disc edges | `r_hidden_cross ≤ 8/85` (surface `7/85` + 1) | `r_hidden_cross ≥ 14/85` (≥ 2× surface) with `p_adj ≤ 1/20` |
| Triangles | `t_hidden ≤ 24/220` (surface retention `r³ = 0.1109`) | `t_hidden ≥ 44/220` (≥ 2× surface) |
| Cross-node determinism | `\|r_hidden(1.5B) − r_hidden(7B)\| ≤ 2/664` | else abstain, fail closed |
| Resources (3080) | peak VRAM ≤ 7.5 GiB; wall ≤ 600 s for 296 forwards | any OOM / timeout = kill |
| Resources (M1 Max) | RAM ≤ 20 GiB; wall ≤ 1800 s | same |

**Interpretation:** KILL on the cross-disc row means English hidden states recover ≥ 2× the surface retention — translation loss is a readout artifact, not relational loss, and the compounding table's premise dies. PASS on all rows confirms the edges are genuinely absent from English, upgrading S92's `r` from "surface proxy" to "information-theoretic ceiling" (`I(edge; h(En)) ≤ I(edge; En)`), which simultaneously bounds Attack B: even perfect latent repair cannot exceed what the English surface contains, and the `k=1` `2.74×` English token tax per surviving cross-disc edge is correlation-free.

Runner-up (one line): a 40-question 2AFC cross-discipline root-bridge task from the 8 disclosed roots at a 128-token generation cap — PASS if `acc_Ar − acc_En ≥ 6/40` (McNemar `p ≤ 1/20`), KILL if `acc_En ≥ acc_Ar − 1/40`.
