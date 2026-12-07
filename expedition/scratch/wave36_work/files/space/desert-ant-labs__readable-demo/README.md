---
title: readable demo
emoji: 🐜
colorFrom: blue
colorTo: gray
sdk: static
pinned: false
---

# readable — on-device transcript cleanup

A small model that cleans up a speech transcript: strips the ums and false
starts, restores dropped apostrophes, fixes casing, adds paragraphs — and does
it entirely in your browser, on device, without changing a single word.

Type or load a transcript and hit Format. Everything runs client-side; nothing
is uploaded. What Whisper already punctuates, this leaves alone; what it adds is
the cleanup and structure Whisper does not do.

Model: MiniLM encoder + 6 tag heads, vocab-trimmed to 8 Latin-script languages,
int8 ONNX (~28 MB), running via onnxruntime-web.
