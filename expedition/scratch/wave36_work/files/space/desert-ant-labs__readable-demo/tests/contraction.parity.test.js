import { test } from "node:test";
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";

import { defineParityTests, loadCorpus } from "../kit/testing/parity.js";
import * as applier from "../js/applier.js";

const corpusPath = fileURLToPath(new URL("./contraction_parity.json", import.meta.url));

defineParityTests({
  name: "contraction applier",
  applier,
  corpusPath,
  expectedCount: 30,
});

test("contraction corpus exercises the contract head", () => {
  const records = loadCorpus(corpusPath);
  const restored = records.filter((r) => (r.tags.contract || []).some((v) => v === 1));
  assert.ok(restored.length >= 20, `expected many restorations, got ${restored.length}`);
});

test("case is applied on top of the restored contraction form", () => {
  const records = loadCorpus(corpusPath);
  let sawInitial = false;
  for (const record of records) {
    const { contract, case: caseTags } = record.tags;
    for (let i = 0; i < record.tokens.length; i += 1) {
      if (contract[i] !== 1) continue;
      const base = applier.CONTRACTION_MAP[record.tokens[i]];
      assert.ok(base != null, `token ${record.tokens[i]} missing from CONTRACTION_MAP`);
      const rendered = applier.renderWord(record.tokens, record.tags, i);
      assert.ok(
        record.expected_text.includes(applier.renderCase(base, caseTags[i])),
        `restored form not found in expected text for ${record.tokens[i]}`,
      );
      assert.ok(rendered.includes(applier.renderCase(base, caseTags[i])));
      if (caseTags[i] === 1) sawInitial = true;
    }
  }
  assert.ok(sawInitial, "expected at least one initial-cased restoration (e.g. We're)");
});
