export function argmaxRows(logits, seqLength, classCount) {
  const rows = new Array(seqLength);
  for (let pos = 0; pos < seqLength; pos += 1) {
    const base = pos * classCount;
    let best = 0;
    for (let c = 1; c < classCount; c += 1) {
      if (logits[base + c] > logits[base + best]) best = c;
    }
    rows[pos] = best;
  }
  return rows;
}

export function argmaxHeads(outputs, seqLength, heads, { outputName = (head) => `logits_${head}` } = {}) {
  const preds = {};
  for (const [head, labels] of Object.entries(heads)) {
    const classCount = typeof labels === "number" ? labels : labels.length;
    const tensor = outputs[outputName(head)];
    if (!tensor) throw new Error(`missing model output "${outputName(head)}"`);
    preds[head] = argmaxRows(tensor.data, seqLength, classCount);
  }
  return preds;
}
