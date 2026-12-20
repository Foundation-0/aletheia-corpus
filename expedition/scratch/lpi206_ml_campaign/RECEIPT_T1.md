# LPI-206 Track 1 receipt
EXP-ML205-02: PASS; 1244/1244 matched; 760 changed bytewise; mean paired gap 0.255880356869, p=0.000244140625; unaudited route=prompt-only.
Registered per-layer median controller/router ratio (ratio of means)=1.88266713554; pooled BF16 controller/router ratio=1.99061077983.
BF16 pooled relative shifts pre(0–5)=0.158412554018, core(6–17)=0.194213130063, post(18–23)=0.12966442952; core/pre=1.22599582633, core/post=1.49781347732.
Alternative grouping requested: BF16 core 6–18=0.194371432654, post 19+=0.124230422503; core/pre=1.22699513217, core/post=1.5646041343.
Top 10 stored numeric tensor shifts (not dequantized expert weights):
- model.llm.layers.6.controllers.k.forget_weight: 0.769342724825
- model.llm.layers.5.attn.wr_du.weight: 0.754751008421
- model.llm.attn_res.attn_queries.5: 0.7444564708
- model.llm.layers.6.attn.wr_du.weight: 0.713329830975
- model.llm.layers.8.controllers.k.forget_weight: 0.711496861783
- model.llm.layers.10.controllers.k.forget_weight: 0.711282555532
- model.llm.layers.4.attn.wq_du.weight: 0.694399956936
- model.llm.layers.3.attn.wq_du.weight: 0.693091632763
- model.llm.layers.7.attn.wr_du.weight: 0.690375580823
- model.llm.layers.1.attn.wq_du.weight: 0.689098642519
SiliKling-v2: test protected controller/router precision against equal-byte baselines; retain protection for other sensitive tensors and validate low-bit experts empirically.
Expert U8 is packed NVFP4; no dequantized expert ΔW or full-model norm computed. Core_end=18 is exclusive; FormA cache has README only.
R4 smoke: all 3 modes passed, including warnings-as-errors. Report details assumptions, spectra, categories, and limitations.
