const METASPACE = "▁";
const UNK_PENALTY = 10.0;

export class UnigramTokenizer {
  constructor(tokenizerJSON) {
    const model = tokenizerJSON.model;
    if (!model || model.type !== "Unigram") {
      throw new Error(`expected a Unigram tokenizer, got ${model && model.type}`);
    }
    this.unkId = model.unk_id;
    this.pieces = new Map();
    this.maxPieceLength = 1;
    let minScore = 0;
    for (let id = 0; id < model.vocab.length; id += 1) {
      const [piece, score] = model.vocab[id];
      this.pieces.set(piece, { id, score });
      if (piece.length > this.maxPieceLength) this.maxPieceLength = piece.length;
      if (score < minScore) minScore = score;
    }
    this.unkScore = minScore - UNK_PENALTY;
    this.clsId = this.pieces.get("<s>").id;
    this.sepId = this.pieces.get("</s>").id;
    this.padId = this.pieces.get("<pad>").id;
    this.cache = new Map();
  }

  encodeWord(word) {
    const cached = this.cache.get(word);
    if (cached) return cached;
    const ids = this.viterbi(METASPACE + word.normalize("NFKC"));
    this.cache.set(word, ids);
    return ids;
  }

  viterbi(text) {
    const n = text.length;
    const bestScore = new Float64Array(n + 1).fill(-Infinity);
    const bestPiece = new Array(n + 1).fill(null);
    const bestStart = new Int32Array(n + 1).fill(-1);
    bestScore[0] = 0;
    for (let start = 0; start < n; start += 1) {
      if (bestScore[start] === -Infinity) continue;
      const limit = Math.min(n, start + this.maxPieceLength);
      for (let end = start + 1; end <= limit; end += 1) {
        const entry = this.pieces.get(text.slice(start, end));
        if (!entry) continue;
        const score = bestScore[start] + entry.score;
        if (score > bestScore[end]) {
          bestScore[end] = score;
          bestPiece[end] = entry.id;
          bestStart[end] = start;
        }
      }
      const codePoint = String.fromCodePoint(text.codePointAt(start));
      const unkEnd = start + codePoint.length;
      const unkScore = bestScore[start] + this.unkScore;
      if (unkScore > bestScore[unkEnd]) {
        bestScore[unkEnd] = unkScore;
        bestPiece[unkEnd] = this.unkId;
        bestStart[unkEnd] = start;
      }
    }
    const reversed = [];
    let pos = n;
    while (pos > 0) {
      reversed.push(bestPiece[pos]);
      pos = bestStart[pos];
    }
    return reversed.reverse();
  }
}
