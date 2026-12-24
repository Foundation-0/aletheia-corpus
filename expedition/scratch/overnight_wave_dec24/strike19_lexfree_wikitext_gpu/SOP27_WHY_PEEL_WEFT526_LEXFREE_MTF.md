# SOP-27 Recursive Why-Peel: 26x Iso-BPB Scaling Win of Lexer-Free Layer-2 Tokenization (`Moissanite-Labs/weft#526`)

- **Target artifact:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike19_lexfree_wikitext_gpu/SUMMARY_STRIKE19_GPU.md`
- **Shipped PR:** `https://github.com/Moissanite-Labs/weft/pull/526` (`13/13` CI checks pass, `894/894` docs exact recovery, `34/34` planted faults caught, 4/5 preregistered checks PASS).

## Surface Breakthrough & Honest Single-Check Fail
1. **Breakthrough:** A 100% lexer-free, syntax-blind `T_2 o MTF_Tier(8, 256) o T_1` codec beat `4x`-vocab static BPE (`Static 2,048`) by **`-0.4238 BPB`** on natural English prose (`WikiText-2`, `1.51M`, `p = 0.000435`) and **`-0.5501 BPB`** on zero-lexer CPython (`1.51M`, `p = 1.58e-5`). A `171k`-parameter merged model beat a `4.49M`-parameter static model (`26.19x` params, `23.23x` dense training FLOPs) on BOTH modalities; `60/60` individual Wikipedia test articles improved.
2. **Honest single-check fail (Check 2):** On English at `1.51M` (5 seeds), `Recency with merges` (`2.2793`) beat `Shuffled` (`2.3354`) by `0.0561 BPB`, but paired `p = 0.0201` exceeded the strict preregistered `0.01` threshold (at `171k` the gap was `0.1434 BPB`).

## Recursive "Why?" Peeling — Isolating the Exact Causal Mechanism (T1-T4 Sieve)
Why does a `171k` model beat a `26.2x` larger `4.49M` static BPE model on natural English prose? Three distinct mechanisms could be superposed inside the `-0.42 BPB` gain:
1. **Horizon mechanism (`Delta_horizon`):** Per-document MTF persists across an entire Wikipedia article (potentially longer than the Transformer's finite context window `L`), acting as an O(1) beyond-window symbolic memory.
2. **Within-window symbolic compression (`Delta_symbolic`):** Even strictly inside the Transformer's own context window `L`, replacing repeated multi-subword rare words with 3-8 bit recency slots removes the burden on small attention heads to memorize and copy arbitrary open-class spellings.
3. **Layer-2 structural merging (`Delta_L2_merge`):** Merging closed-class syntax with `<HOT_0..7>` registers shortens credit-assignment depth (`-0.0426 BPB` English, `-0.0245 BPB` CPython over `Recency alone`).

## T4 Adversarial Falsifier & Unlock (`Strike 20`)
An honest referee will immediately ask: *"How much of the `26x` gain survives if MTF is strictly windowed to the EXACT SAME `L`-token context horizon as the Transformer (zero beyond-window memory) AND compared against `8,192`-vocab static BPE?"*
Strike 20 runs this exact **Horizon-Matched Windowed-MTF Decomposition** (`L1_Static_2048`, `L1_Static_8192`, `Windowed_MTF_NoL2(L)`, `Windowed_MTF_L2(L)`, `Windowed_MTF_Shuffled(L)`, `DocScope_MTF_L2`) across `10` paired seeds at `1.51M` (`L = 256` and `L = 512`), cleanly separating `Delta_symbolic`, `Delta_L2_merge`, and `Delta_horizon` while resolving Check 2's statistical power on English prose.
