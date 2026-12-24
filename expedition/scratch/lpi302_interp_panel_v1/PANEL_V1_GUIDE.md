# Interpretability panel v1: reviewer guide

The panel replays measurements already captured from six models. It does not run a model.

## Open it

```
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_interp_panel_v1
./launch_panel.sh
```

This serves the panel on this computer only and prints `http://127.0.0.1:8765`. Open that address in a browser with WebGL2. Ctrl-C stops the server. The script never opens a browser itself.

**It has not been opened in a visible browser yet.** It has only been tested in headless Chromium with software graphics, so your graphics card, frame rate and taste are all untested.

## First five things to look at

The five buttons along the top are guided stories. Each step sets every view for you; use Next and Back.

1. **Backup circuit recovery.** At layer 28, SmolLM2 completes "The capital of France is" with "Paris" (68%). Remove head 10 in layer 26 and the best guess there becomes "the". By layer 31 "Paris" is back on top, though narrowly: even the intact model ends with "Paris" and "the" both near 20%.
2. **MLP resonance and the hidden scratchpad.** The MLP reacts 1.29× as strongly to a real attention write as to noise of the same size, but only 1.01× as strongly as to another word's write. Across the five decoders, 42% to 59% of the eight largest channels lies in the tenth of directions the output reads least (chance is 10%).
3. **First-word shield.** Running attention and MLP side by side in layer 1 of Qwen2.5-0.5B gives a divergence of 2.941. Leaving only the first word in normal order cuts it to 0.356.
4. **One-way, two-way and encoder flow.** Real content spreads 6.65× as widely as noise in the encoder, but 0.82× in SmolLM2. The last three steps cover the diffusion model, including revealing a hidden ending.
5. **Base against Instruct.** On instruction prompts, attention survival in layers 15 to 20 rises by 1.37. It also rises by 0.81 on plain prose, so the effect is not specific to instructions.

## The controls

| Control | What it does |
|---|---|
| Model | Switches between all six: SmolLM2-360M, Qwen2.5-0.5B, Qwen3-0.6B-diffusion (BD3LM), me5-small, Qwen2.5-1.5B Base and Instruct |
| Prompt | SmolLM2 only: the 16-word sentence, France, Algebra or Horse |
| Layer, Word, Play, Speed | Move through the capture. Space plays or pauses; left and right arrows step layers. Word is available for the sentence and France |
| Detail 0 to 3 | SmolLM2 only: overview, heads, neurons, then the head-removal overlay |
| 3D view | Drag to orbit, scroll to zoom, right-drag to pan, click a node to select it |
| Charts and maps | Click to jump to that layer; the word map also selects the word |

Model, layer and word are shared by the views. The exception is **Tuning and ablation evidence**, which has its own model and layer-count buttons because those studies cover only some models.

## The five views

| View | What it shows |
|---|---|
| **Flow chamber** | SmolLM2 word paths in 3D, over a cloud of its MLP neurons and heads. The other five models show one ring per layer, sized by a measured value |
| **Order and interaction atlas** | *Order swap*: how much changes if attention and MLP trade places. *MLP sensitivity*: the resonance ratio. *Two-word curvature*: the live interaction plaquettes. Word by layer for SmolLM2, per layer for the others |
| **Influence scope** | *Spread*: who feels a nudge to one word. *Route*: the three-way derivative (JVP) split into the word itself, changed content (V) and changed attention (QK). *Direction*: forward or backward lean in the diffusion model, with rotary, masking and five-step reveal controls |
| **Write and erase ledger** | *Writes*: which writes survive to the end. *Head removal*: best guess per layer with and without one head. *Hidden scratchpad*: massive channels against what the output reads |
| **Tuning and ablation evidence** | *Base vs Instruct*: live and weight changes. *Parallel layers* and *One-way cuts*: ablations against matched-depth controls |

## What is measured and what is drawn

**Copied from measurements.** All 35,188 copied values match 11 hashed source files. Nothing is simulated or filled in, and missing values are shown as not measured.

**Calculated in the browser.** State size and turning come from the captured write sizes and cosines. Medians, ratios and win counts are calculated from the copied values.

**The default "Size and turn" layout is a drawing, not a projection.** Distance from the axis is state size on a log scale, and twist is accumulated turning. Each word's starting angle only separates the lines. Two words being close together means nothing.

**"Captured 3D basis" is a real projection, but a rough one.**
- `var3` = **0.7473**: the three axes hold 74.7% of the energy in attention and MLP writes. This is uncentred and excludes the first word and the embeddings.
- For the first word, the stored data suggests only about 55% is held.
- Coordinates were captured in 8 bits with a step of 76.7, set by the very large first word. About 91% of them round to zero, so small moves are lost.

**The neuron and head clouds** use each layer's own three main axes. They cannot be compared between layers or with the word paths. Their variance explained was not saved, so no figure is given.

| Stored data | Precision |
|---|---|
| Head coordinates | Exact 32-bit |
| 81,920 neurons (245,760 coordinates) | 8-bit on a square-root scale, within half a step |
| Write cosines | 8-bit, about ±0.004 |
| Write sizes | 8-bit on a log scale, about ±4% |

## Limits of v1

- **No live prompts.** You cannot type text or remove a different head. That needs a streaming backend.
- **Word-level detail exists only for SmolLM2.** One 16-word sentence has the word maps; three short prompts have the head-removal replay.
- **The three-way split is per layer, not per word.**
- **Order swap has no control run**, and the panel says so.
- **The diffusion model's rotary and masking settings were tested separately**, never together.
- **The parallel-layer result is about output drift only.** Nothing was retrained and speed was not measured.
- **The 21-layer one-way cut failed.** It stays in the panel as a negative result.
- "Data needed" is a benchmark average for a future stream, not current traffic.

## Questions for you

**Layout**
1. Is the 3D view worth the most space, or should the atlas or ledger lead?
2. Are five views at once useful, or would you rather have one large view with the others as tabs?

**Visual encoding**

3. Does "Size and turn" help, given that closeness between words has no meaning? Should the real projection be the default?
4. Should the first word be hidden or scaled separately, since it dominates the 3D basis?
5. Do the plain names work ("two-word curvature", "changed attention"), or do you want the technical terms alongside?

**Version 2**

6. Which matters most: live prompts, removing any head you click, or word-level capture for the other five models?
7. Should Base and Instruct appear side by side in 3D? That needs a new capture.
8. Should we recapture the 3D basis at 16 bits with the first word stored separately?
