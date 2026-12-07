import { runWindowed } from "../kit/js/runner.js";
import { argmaxHeads } from "../kit/js/tags.js";
import { HEADS } from "./applier.js";
import { UnigramTokenizer } from "./tokenizer.js";

export const MAX_LENGTH = 256;
export const WINDOW_SIZE = MAX_LENGTH - 2;
export const WINDOW_STRIDE = 64;

const HEAD_NAMES = Object.keys(HEADS);

export class ReadableModel {
  constructor({ ort, session, tokenizerJSON }) {
    this.ort = ort;
    this.session = session;
    this.tokenizer = new UnigramTokenizer(tokenizerJSON);
  }

  buildFeeds(inputIds) {
    const length = inputIds.length;
    const ids = new BigInt64Array(length);
    const mask = new BigInt64Array(length);
    for (let i = 0; i < length; i += 1) {
      ids[i] = BigInt(inputIds[i]);
      mask[i] = 1n;
    }
    return {
      input_ids: new this.ort.Tensor("int64", ids, [1, length]),
      attention_mask: new this.ort.Tensor("int64", mask, [1, length]),
    };
  }

  async runWindow(flat, start, end) {
    const inputIds = [this.tokenizer.clsId, ...flat.slice(start, end), this.tokenizer.sepId];
    const outputs = await this.session.run(this.buildFeeds(inputIds));
    const preds = argmaxHeads(outputs, inputIds.length, HEADS);
    for (const head of HEAD_NAMES) preds[head] = preds[head].slice(1, inputIds.length - 1);
    return preds;
  }

  async predictTags(words) {
    const firstSubword = new Array(words.length);
    const flat = [];
    for (let w = 0; w < words.length; w += 1) {
      const ids = this.tokenizer.encodeWord(words[w]);
      firstSubword[w] = flat.length;
      for (const id of ids) flat.push(id);
    }
    const { merged, windows } = await runWindowed(
      flat.length,
      { size: WINDOW_SIZE, stride: WINDOW_STRIDE },
      (start, end) => this.runWindow(flat, start, end),
    );
    const tags = {};
    for (const head of HEAD_NAMES) {
      const rows = merged[head] ?? [];
      tags[head] = firstSubword.map((f) => rows[f] ?? 0);
    }
    return { tags, subwords: flat.length, windows };
  }
}
