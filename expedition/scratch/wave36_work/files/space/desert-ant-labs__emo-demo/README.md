---
title: "Emo: Emoji Suggester"
emoji: 🙂
colorFrom: blue
colorTo: yellow
sdk: static
pinned: false
license: other
short_description: On-device emoji suggestions
---

# Emo

On-device emoji suggestions. Type a calendar entry, a text message, or any short
phrase in any of 23 languages, and get the emojis that match.

The model runs entirely in your browser via
[`@desert-ant-labs/emo`](https://github.com/Desert-Ant-Labs/emo), with no server
and no tracking. The SDK and LiteRT.js runtime are self-hosted under `lib/`;
model files are downloaded from the Hugging Face Hub on first use and cached by
the browser. Built on [`desert-ant-labs/emo`](https://huggingface.co/desert-ant-labs/emo).
