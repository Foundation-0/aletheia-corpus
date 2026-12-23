// Guided stories. Each step sets the whole panel. Every number in the text is read from the bundle.
import { num, pct, signed, signedPct, word } from './charts.js';
import { median, tuningShift, parallelWins } from './data.js';

const DECODERS = ['smollm2-360m', 'qwen2.5-0.5b', 'qwen3-0.6b-bd3lm', 'qwen2.5-1.5b', 'qwen2.5-1.5b-instruct'];
const spectrum = (D, m) => D.models[m].spectrum ?? D.models[m].suites.prose.spectrum;
const span = (xs) => `${pct(Math.min(...xs), 0)} to ${pct(Math.max(...xs), 0)}`;
/** Mean of a per-layer list over layers a..b. */
export const meanOver = (xs, a, b) => xs.slice(a, b + 1).reduce((s, v) => s + v, 0) / (b - a + 1);

const FRANCE = { model: 'smollm2-360m', scene: 'france', token: 4, layout: 'state', knock: true, tab: 'lens' };
const DIFF = 'qwen3-0.6b-bd3lm';

export const STORIES = [
  {
    id: 'recovery', title: 'Backup circuit recovery', sub: 'Remove one head, watch “Paris” go and return', focus: 'ledger',
    steps: [
      { set: { ...FRANCE, layer: 28, zoom: 1, channel: 'depth' }, text: (D) => { const f = D.replay.france, L = f.layers; return `“The capital of France is…” At layer 28 the model’s best guess becomes “${word(f.text[L.top[28][0][0]])}”, at ${pct(L.prob[28][0][0], 0)}.`; } },
      { set: { ...FRANCE, layer: 28, zoom: 3, channel: 'shift' }, text: (D) => { const f = D.replay.france; return `Remove head ${f.ablation[1]} in layer ${f.ablation[0]} and the best guess at layer 28 is “${word(f.text[f.layers.altTop[28][0]])}” instead.`; } },
      { set: { ...FRANCE, layer: 31, zoom: 3, channel: 'shift' }, text: (D) => { const f = D.replay.france, L = f.layers; return `By layer 31 “${word(f.text[L.altTop[31][0]])}” is back on top without that head. It is a narrow finish: even the intact model gives “Paris” ${pct(L.prob[31][0][0], 0)} and “${word(f.text[L.top[31][0][1]])}” ${pct(L.prob[31][0][1], 0)}. Later layers made up the loss; which ones was not tested.`; } },
    ],
  },
  {
    id: 'scratchpad', title: 'MLP resonance and the hidden scratchpad', sub: 'Large channels the output barely reads', focus: 'atlas',
    steps: [
      { set: { ...FRANCE, scene: 'sentence', token: 8, layer: 2, zoom: 1, channel: 'order', metric: 'sensitivity', against: 'random', tab: 'spectrum' }, text: (D) => { const s = D.models['smollm2-360m'].order_summary; return `The MLP reacts ${num(s.median_mlp_vs_random_multi, 2)}× as strongly to what attention really wrote as to random noise of the same size. A purely linear reading predicts only ${num(s.median_lin_mlp_in_gain_with_ln, 2)}×.`; } },
      { set: { ...FRANCE, scene: 'sentence', token: 8, layer: 2, zoom: 1, channel: 'order', metric: 'sensitivity', against: 'swapped', tab: 'spectrum' }, text: (D) => `Swap in another word’s attention write and most of the effect stays: the ratio drops to ${num(median(D.models['smollm2-360m'].order.mlp_vs_swapped), 2)}×. The MLP responds to the shared shape of attention writes more than to the particular word.` },
      { set: { ...FRANCE, layer: 26, zoom: 2, channel: 'gain', tab: 'spectrum' }, focus: 'ledger', text: (D) => `Across the five decoders, ${span(DECODERS.map((m) => spectrum(D, m).top8_in_bot10pct_unemb))} of the eight largest channels lies in the tenth of directions the output reads least. Chance would be 10%.` },
    ],
  },
  {
    id: 'shield', title: 'First-word shield', sub: 'One protected position rescues layer 1', focus: 'tuning',
    steps: [
      { set: { model: 'qwen2.5-0.5b', layer: 1, channel: 'order', study: 'parallel', studyModel: 'qwen2.5-0.5b', studySize: '12', protect: false }, text: (D) => { const e = D.parallel['qwen2.5-0.5b'].endpoints.only_L1.bos_unprotected; return `Run attention and MLP side by side in layer 1 of Qwen2.5-0.5B and the output falls apart: divergence ${num(e.mean_kl)}, with the same top word only ${pct(e.mean_top1, 0)} of the time.`; } },
      { set: { model: 'qwen2.5-0.5b', layer: 1, channel: 'order', study: 'parallel', studyModel: 'qwen2.5-0.5b', studySize: '12', protect: true }, text: (D) => { const e = D.parallel['qwen2.5-0.5b'].endpoints.only_L1; return `Leave just the first word in its normal order and divergence falls to ${num(e.bos_protected.mean_kl)}, which is ${num(e.bos_unprotected.mean_kl / e.bos_protected.mean_kl, 2)}× lower.`; } },
      { set: { model: 'qwen2.5-0.5b', layer: 6, channel: 'order', study: 'parallel', studyModel: 'qwen2.5-0.5b', studySize: '6', protect: true }, text: (D) => { const a = parallelWins(D, 'bos_protected'), b = parallelWins(D); return `Choose the layers carefully and they beat ${a.wins} of ${a.total} control sets at matched depth. Those sets leave out layer 1, so they win ${b.wins} of ${b.total} without the shield too.`; } },
    ],
  },
  {
    id: 'cones', title: 'One-way, two-way and encoder flow', sub: 'How a word’s influence spreads', focus: 'cone',
    steps: [
      { set: { model: 'me5-small', layer: 4, channel: 'spread', coneChart: 'spread', tab: 'ledger' }, text: (D) => { const m = D.models['me5-small']; return `The encoder spreads real content ${num(m.cone_summary.ratio_of_medians_lateral, 2)}× as widely as noise, its words interact ${num(m.plaq_summary.median_content_to_random_ratio, 2)}× as strongly, and ${pct(m.cone_summary.median_content_qk_share)} of the spread comes from changing where attention looks.`; } },
      { set: { model: 'smollm2-360m', scene: 'sentence', token: 3, layer: 12, zoom: 1, channel: 'curvature', metric: 'curvature', coneChart: 'spread' }, text: (D) => { const m = D.models['smollm2-360m']; return `A causal decoder does the opposite: real content spreads ${num(m.cone_summary.ratio_of_medians_lateral, 2)}× as widely as noise, and influence only runs forward. Click any word to see whom it reaches.`; } },
      { set: { model: DIFF, layer: 16, channel: 'spread', coneChart: 'arrow', alpha: '1', mask: 'p00' }, text: (D) => `The diffusion model reads both ways, with a slight forward lean of ${signed(D.diffusion.mask.p00.median_arrow_content, 2)} (log₂ of forward over backward). Layer 16 leans backward.` },
      { set: { model: DIFF, layer: 16, channel: 'spread', coneChart: 'arrow', alpha: '0' }, text: (D) => `Switch off the rotary position signal and the lean changes sign, to ${signed(D.models[DIFF].cone_summary.median_alpha0_content_arrow, 2)}. In this model, position supplies the sense of direction.` },
      { set: { model: DIFF, layer: 1, channel: 'spread', coneChart: 'arrow', mask: 'p75', unmask: 4 }, text: (D) => { const u = D.diffusion.unmask; return `Hide 75% of the words and layer 1 loses its lean (${signed(D.diffusion.mask.p75.layer1_arrow, 2)}). Reveal a hidden ending step by step and it returns, from ${signed(u[0].layer1_arrow, 2)} to ${signed(u[4].layer1_arrow, 2)}.`; } },
    ],
  },
  {
    id: 'ignition', title: 'Base against Instruct', sub: 'What tuning changes in layers 15 to 20', focus: 'tuning',
    steps: [
      { set: { model: 'qwen2.5-1.5b-instruct', suite: 'prose', shift: 'spread', layer: 18, channel: 'tuning', study: 'tuning' }, text: (D) => { const t = tuningShift(D, 'prose'); return `On plain prose the typical layer barely moves after tuning: spread ${signedPct(t.spread)}, attention survival ${signed(t.attn)}.`; } },
      { set: { model: 'qwen2.5-1.5b-instruct', suite: 'instruct', shift: 'spread', layer: 20, channel: 'tuning', study: 'tuning' }, text: (D) => { const t = tuningShift(D, 'instruct'); return `On instruction prompts the typical layer moves more: spread ${signedPct(t.spread)}, two-word curvature ${signedPct(t.curvature)}, attention survival ${signed(t.attn)}. These are medians over all layers.`; } },
      { set: { model: 'qwen2.5-1.5b-instruct', suite: 'instruct', shift: 'attn', layer: 16, channel: 'tuning', study: 'tuning' }, text: (D) => { const m = (s) => meanOver(D.tuning.live[s].per_layer_shifts.delta_attn_survival, 15, 20); return `Look closer at layers 15 to 20: attention survival rises by ${num(m('instruct'), 2)} on instructions, and by ${num(m('prose'), 2)} on prose as well. The change is stronger on instructions, but it is not absent on prose.`; } },
      { set: { model: 'qwen2.5-1.5b-instruct', suite: 'instruct', shift: 'weights', layer: 17, channel: 'weights', study: 'tuning' }, text: (D) => { const c = D.tuning.components; const mlp = Object.entries(c).filter(([k]) => k.startsWith('mlp')).reduce((s, [, v]) => s + v.share_of_total_layer_delta_energy, 0); return `${pct(mlp)} of the weight change inside the layers sits in the MLPs, spread over many directions. The word embeddings moved by ${pct(D.tuning.embed.rel_frob, 2)}, along only about ${num(D.tuning.embed.delta_erank_pr, 1)} directions.`; } },
    ],
  },
];
