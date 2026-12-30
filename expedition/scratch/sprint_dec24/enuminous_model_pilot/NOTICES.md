# Attribution and release boundary

The proposed attention model uses the trailing detrend and recurrence equations from Matthew C. Wright / Monolithic, [MOTH v1.0.0, Multiscale Oscillation and Temporal Harmonics](https://github.com/enuminous/Moth/blob/af1fe45498a4e363441443e3b01aa162977f1bb1/features.py). The tensor implementation, successor attention bias, shifted placebo, language task, study designs and decision rules are original here. Wright did not train or endorse these models. No upstream model weights were imported into the pilot.

Design A draws on Matthew Chenoweth Wright, [RSI](https://github.com/enuminous/RSI/blob/a306a7b14051dbb2e2cb6b2c0077c185e070bad8/rsi/experiment.py). Its base is Qwen Team's Qwen2.5-1.5B-Instruct at 989aa7980e4cf806f80c7fef2b1adb7bc71aa306. Keep its Apache-2.0 license, any applicable upstream notices, modification record, revision and tokenizer mapping with an adapter release. Base and license byte pins are in alternatives.json.
Design C draws on Matthew Chenoweth Wright / Monolithic LLC, [Rotation](https://github.com/enuminous/Rotation/blob/5028a6751e389916daef0bcc6ad3fbae7f06121c/rotation/lab.py), and the local SphereMap study in [Moissanite-Labs/kernels #82](https://github.com/Moissanite-Labs/kernels/pull/82). Reimplement the math independently. No LFM weights, runtime or Liquid license grant is assumed.
The external [Zoo arithmetic](https://github.com/enuminous/EFMW_Post156_Zoo_Audit/tree/12907c58c851b70be7a4d9c62547b9feacfb6bfe/research_engine) stays in its own checkout. Inputs and numeric decisions can accompany results. Its embedded Zoo notice does not license all engine files. No MMP, EFMW, Turtle or Zoo source is vendored in the runner. See source_scan.json for the pinned analysis references and extra_refs for four local read-only study copies with their original licenses. In particular fieldcore credits “the far queen”.

For a future release include the training recipe, architecture code, model weights in safetensors, a clean-room reload example, checksums, held-out denominators and negative results. Cite WikiText-2 raw (Salesforce/wikitext, Merity et al.), GSM8K (OpenAI, Cobbe et al.), ARC-Challenge (Allen Institute for AI, Clark et al.) and C4 (Allen Institute for AI mirror, Raffel et al.). WikiText is training material. The other three provide evaluation text only. Preserve revision identifiers, review source and derivative terms including WikiText attribution/share-alike and web text rights before publishing. Do not redistribute excerpts, caches, absolute paths, external checkouts or these internal receipts. The proposed MIT grant covers original code only. No publication or rights clearance is implied by a Stage-1 result.

## Original license notices

### Moth

MIT License

Copyright (c) 2026 Matthew C. Wright / Monolithic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


### RSI

MIT License

Copyright (c) 2026 Matthew Chenoweth Wright

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.


### Rotation

MIT License

Copyright (c) 2026 Matthew Chenoweth Wright / Monolithic LLC

Permission is hereby granted, free of charge, to any person obtaining a copy
of the original software and associated documentation files (the "Software"),
to deal in the Software without restriction, including without limitation
the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or
sell copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in
all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
THE SOFTWARE.


