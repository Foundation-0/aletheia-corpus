// One shared state object. Views read it, controls patch it, and every patch reaches every view.
import { FLOW_MODEL, scenes } from './data.js';

export const DEFAULTS = {
  model: FLOW_MODEL,
  scene: 'france',
  layer: 28,
  token: 4,
  hover: null, // { layer, token } under the pointer in the order map
  channel: 'depth',
  layout: 'state',
  zoom: 1,
  speed: 1,
  playing: false,
  tab: 'ledger',
  metric: 'order',
  against: 'random', // control for the sensitivity map: random noise or another word's write
  fade: true,
  alpha: '1',
  mask: 'p00',
  unmask: 0,
  coneChart: 'spread',
  knock: true,
  lensRange: 'late',
  encoderSplit: true,
  suite: 'prose',
  shift: 'attn',
  study: 'parallel',
  studyModel: 'qwen2.5-0.5b',
  studySize: '6',
  protect: false,
  story: null,
  step: 0,
  focus: null,
};

export function createStore(D) {
  const S = scenes(D);
  let state = { ...DEFAULTS };
  const listeners = new Set();
  let queued = false;
  let changed = new Set();

  function normalise(next, patch) {
    const scene = S[next.scene];
    if (next.model !== FLOW_MODEL) {
      const L = D.models[next.model].L;
      next.layer = Math.min(next.layer, L - 1);
    }
    if (!scene.paths) next.token = scene.tokens.length - 1; // replays without paths follow the last word only
    next.token = Math.max(0, Math.min(next.token, scene.tokens.length - 1));
    next.layer = Math.max(0, Math.min(next.layer, D.models[next.model].L - 1));
    // Rotary scaling and masking were measured one at a time, never together.
    if ('alpha' in patch && patch.alpha !== '1') next.mask = 'p00';
    if ('mask' in patch && patch.mask !== 'p00') next.alpha = '1';
    return next;
  }

  return {
    scenes: S,
    get: () => state,
    scene: () => S[state.scene],
    layerCount: () => D.models[state.model].L,
    set(patch) {
      const next = normalise({ ...state, ...patch }, patch);
      for (const k of Object.keys(next)) if (next[k] !== state[k]) changed.add(k);
      state = next;
      if (!changed.size || queued) return;
      queued = true;
      requestAnimationFrame(() => {
        queued = false;
        const c = changed;
        changed = new Set();
        for (const f of listeners) f(state, c);
      });
    },
    subscribe(f) { listeners.add(f); },
  };
}
