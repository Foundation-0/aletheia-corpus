---
title: "Toxic: hate speech triage, on device"
emoji: "\U0001F9EF"
colorFrom: red
colorTo: gray
sdk: static
pinned: false
license: other
short_description: Catch hate speech, before posting. In your browser.
custom_headers:
  cross-origin-opener-policy: same-origin
  cross-origin-embedder-policy: credentialless
  cross-origin-resource-policy: cross-origin
---

# Toxic, in your browser

Write a message and Toxic scores it for hate speech, abuse and threats, in 35
languages, on this device. Nothing you type leaves the page.

**Content warning:** the samples hold hateful and threatening language. They are
not our views; they are here only to show what the model catches.

**Triage, not a verdict.** Send what Toxic flags to a person or a heavier check,
not straight to removal. The [model card](https://huggingface.co/desert-ant-labs/toxic)
lists what it gets wrong.

- Three scores, each with the threshold the model ships with. Tap a gauge to move it.
- The targets of hate speech when the hate score fires: race, religion, national or
  ethnic origin, sexual orientation, gender, disability, age, other.
- The same package you would install: [`@desert-ant-labs/toxic`](https://www.npmjs.com/package/@desert-ant-labs/toxic)
  4.3.0 on LiteRT.js, with weights v0.2.2 fetched once from the Hub and cached.

Docs: [desertant.com/docs/toxic](https://desertant.com/docs/toxic/). Model page:
[desertant.com/models/toxic](https://desertant.com/models/toxic/).
