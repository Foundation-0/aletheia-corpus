import { test } from "node:test";
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";

import { defineParityTests, loadCorpus } from "../kit/testing/parity.js";
import * as applier from "../js/applier.js";

const corpusPath = fileURLToPath(
  new URL("../../Tests/ReadableTests/Fixtures/parity_corpus.json", import.meta.url),
);

defineParityTests({
  name: "format applier",
  applier,
  corpusPath,
  expectedCount: 118,
});

test("missing punct_before defaults to no before-marks", () => {
  const record = loadCorpus(corpusPath)[0];
  const tags = { ...record.tags };
  delete tags.punct_before;
  const { text, spans } = applier.applyTags(record.tokens, tags);
  assert.equal(text, record.expected_text);
  assert.deepEqual(spans, record.expected_spans);
});
