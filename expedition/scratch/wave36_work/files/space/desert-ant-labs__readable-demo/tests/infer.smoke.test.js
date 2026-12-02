import { test } from "node:test";
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

import { applyTags, HEADS } from "../js/applier.js";
import { ReadableModel, WINDOW_SIZE, WINDOW_STRIDE } from "../js/infer.js";
import { windows, ownerRanges } from "../kit/js/runner.js";
import { createSession } from "../kit/js/session.js";

const modelPath = fileURLToPath(new URL("../models/model_int8.onnx", import.meta.url));
const tokenizerPath = fileURLToPath(new URL("../models/tokenizer.json", import.meta.url));
const ortPath = new URL("../kit/vendor/onnxruntime-web/ort.wasm.min.mjs", import.meta.url).href;
const haveModel = existsSync(modelPath) && existsSync(tokenizerPath);

test("windows cover every position with stride overlap", () => {
  assert.deepEqual(windows(500, 256, 64), [[0, 256], [192, 448], [384, 500]]);
  assert.deepEqual(windows(200, 256, 64), [[0, 200]]);
  assert.deepEqual(windows(0, WINDOW_SIZE, WINDOW_STRIDE), []);
  const wins = windows(700, WINDOW_SIZE, WINDOW_STRIDE);
  const owners = ownerRanges(wins);
  assert.equal(owners[0][0], 0);
  assert.equal(owners.at(-1)[1], 700);
  for (let k = 1; k < owners.length; k += 1) {
    assert.equal(owners[k][0], owners[k - 1][1]);
    assert.ok(owners[k][0] >= wins[k][0] && owners[k][1] <= wins[k][1]);
  }
});

test("node smoke inference on the int8 export", { skip: !haveModel && "site/models/ is empty; see site/models/README.md" }, async () => {
  const runtime = await import(ortPath);
  runtime.env.wasm.numThreads = 1;
  const { ort, session } = await createSession({
    runtime,
    model: new Uint8Array(readFileSync(modelPath)),
  });
  const model = new ReadableModel({
    ort,
    session,
    tokenizerJSON: JSON.parse(readFileSync(tokenizerPath, "utf8")),
  });

  const short = "so um how did it go yesterday i i think we sh- we shipped the new build".split(" ");
  const shortRun = await model.predictTags(short);
  assert.equal(shortRun.windows, 1);
  for (const head of Object.keys(HEADS)) {
    assert.equal(shortRun.tags[head].length, short.length);
    assert.ok(shortRun.tags[head].every((v) => v >= 0 && v < HEADS[head].length));
  }
  const { text, spans } = applyTags(short, shortRun.tags);
  assert.ok(text.length > 0);
  assert.ok(spans.length <= short.length);

  const long = [];
  while (long.length < 600) long.push(...short);
  const longRun = await model.predictTags(long);
  assert.ok(longRun.windows > 1, "long input must span multiple windows");
  for (const head of Object.keys(HEADS)) {
    assert.equal(longRun.tags[head].length, long.length);
  }

  const spanish = "eh bueno la reunión de mañana este se movió al jueves porque o sea la sala estaba ocupada".split(" ");
  const spanishRun = await model.predictTags(spanish);
  const spanishOut = applyTags(spanish, spanishRun.tags);
  assert.ok(spanishOut.text.length > 0);
});
