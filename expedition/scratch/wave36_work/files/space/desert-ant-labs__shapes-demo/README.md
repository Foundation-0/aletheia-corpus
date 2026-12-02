---
title: "Shapes: Shape Recognizer"
emoji: ✏️
colorFrom: blue
colorTo: yellow
sdk: static
pinned: false
license: other
short_description: On-device shape recognition
---

# Shapes

On-device single-stroke shape recognition. Draw a line, rectangle, triangle,
ellipse, star, or any other single stroke, and get a clean fitted shape or a
rejection.

The model runs entirely in your browser via
[`@desert-ant-labs/shapes`](https://github.com/Desert-Ant-Labs/shapes) (a local
WebAssembly pipeline with [LiteRT.js](https://www.npmjs.com/package/@litertjs/core)
inference), with no server and no tracking. The SDK and LiteRT.js runtime are
self-hosted under `lib/`; model files are downloaded from the Hugging Face Hub on
first use and cached by the browser. Built on
[`desert-ant-labs/shapes`](https://huggingface.co/desert-ant-labs/shapes).
