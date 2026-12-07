export function windows(tokenCount, size, stride) {
  if (tokenCount <= 0 || size <= 0) return [];
  if (tokenCount <= size) return [[0, tokenCount]];
  const overlap = Math.min(Math.max(stride, 0), size - 1);
  const step = size - overlap;
  const result = [];
  let start = 0;
  for (;;) {
    const end = Math.min(start + size, tokenCount);
    result.push([start, end]);
    if (end === tokenCount) break;
    start += step;
  }
  return result;
}

// Each token is predicted by exactly one window: overlap regions split at
// their midpoint, so every token comes from the window it sits deepest in,
// where attention context is strongest on both sides.
export function ownerRanges(wins) {
  const ranges = [];
  for (let k = 0; k < wins.length; k += 1) {
    const [start, end] = wins[k];
    const ownStart = k === 0 ? start : ranges[k - 1][1];
    const ownEnd = k === wins.length - 1 ? end : wins[k + 1][0] + Math.floor((end - wins[k + 1][0]) / 2);
    ranges.push([ownStart, ownEnd]);
  }
  return ranges;
}

export async function runWindowed(tokenCount, { size, stride }, runWindow) {
  const wins = windows(tokenCount, size, stride);
  const merged = {};
  if (wins.length === 0) return { merged, windows: 0 };
  const owners = ownerRanges(wins);
  let heads = null;
  for (let k = 0; k < wins.length; k += 1) {
    const [start, end] = wins[k];
    const preds = await runWindow(start, end);
    if (!heads) {
      heads = Object.keys(preds);
      for (const head of heads) merged[head] = new Array(tokenCount).fill(0);
    }
    const [ownStart, ownEnd] = owners[k];
    for (let pos = ownStart; pos < ownEnd; pos += 1) {
      for (const head of heads) merged[head][pos] = preds[head][pos - start];
    }
  }
  return { merged, windows: wins.length };
}
