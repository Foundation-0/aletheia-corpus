# Blueprint C attribution

The scaffold independently implements the basis-transform and single-coordinate search math. It draws on [Rotation](https://github.com/enuminous/Rotation/tree/5028a6751e389916daef0bcc6ad3fbae7f06121c) by Matthew Chenoweth Wright / Monolithic LLC and [RSI](https://github.com/enuminous/RSI/tree/a306a7b14051dbb2e2cb6b2c0077c185e070bad8) by Matthew Chenoweth Wright. The source revisions supply the verbatim MIT notices in [ROTATION_LICENSE.txt](ROTATION_LICENSE.txt) and [RSI_LICENSE.txt](RSI_LICENSE.txt).

The teacher is LiquidAI/LFM3-1.7B at snapshot `f72dfe953f534820b0cbbbff63b003fd2d43ced5` under the [LFM Open License v1.0](LFM3_LICENSE.txt). The quantization recipe references [Moissanite-Labs/kernels #82](https://github.com/Moissanite-Labs/kernels/pull/82). The replay uses [Post156 Zoo](https://github.com/enuminous/EFMW_Post156_Zoo_Audit/tree/12907c58c851b70be7a4d9c62547b9feacfb6bfe) from its separate local checkout.

WikiText-2 raw (Salesforce/WikiText, Merity et al.) supplies the calibration text. GSM8K (OpenAI, Cobbe et al.), ARC-Challenge (Allen Institute for AI, Clark et al.), and C4 en (Allen Institute for AI mirror, Raffel et al.) supply the held-out studies. The pilot's [shared notices](../NOTICES.md) describe the project-wide attribution and release boundary.
