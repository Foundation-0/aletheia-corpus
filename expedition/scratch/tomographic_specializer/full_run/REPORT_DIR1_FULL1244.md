# Full 1,244-Tensor Direction-1 Tomographic Specializer Report (`Inkling-2-Mini-Base` vs `Inkling-2-Mini`)
- Report SHA-256: `d64bad2d15d9e1d109989a5e19e573bd72e59d8f62dd9d76f3172bb373755215`
- Audit SHA-256: `1228e03b027f56423afef08bbdacc0b59de1e16ec6f70e3582f90d9bc892df7b` | **6/6 Gates PASS** (`G1..G6 = True`, `0` NaN/Inf)
- Blueprint SHA-256: `3289bdb974af4d9308fd0961e0b9a17b736dd3dc6951b5589ee6020458a4a811`
- G4 Replication: **27/27 CERTIFIED_LAW**, `0` rejected (`[]`)

## Blueprint Extracted (`INKLING2_SPECIALIZATION_BLUEPRINT.json`)
```json
{
  "blueprint_version": "1.0.0",
  "depth_curve_weights": {
    "early_layers": 0.31716981494439445,
    "late_layers": 0.19918524115922134,
    "ratio": 1.5923359235780958
  },
  "mixed_precision_protection_mask": {
    "controllers.down": "allow_quantize",
    "controllers.forget": "protect",
    "controllers.gain": "protect"
  },
  "orthogonality_constraint_target": 0.1,
  "projection_rank_weights": {
    "k": 0.2688172856418295,
    "mlp": 0.5,
    "o": 0.222629141920563,
    "q": 0.3016403855230516,
    "v": 0.20691318691455587
  },
  "source_report_sha256": "9f8d31aaa35540b8e07f29b725e68c1a07302d4664f421ef729ff985e99736e3"
}
```

## Scan 1 — 3,072 MoE Experts Census (24L × 128 Experts) + Router Alignment
- **NVFP4 (`L0–19`, 2,560 experts):** Gini mean=0.0091 [0.0047, 0.0154], top10/bot10=1.0590, nibble flip=0.8300, FP8 scale rel_L2=0.8681
  - Router↔Expert Spearman ρ: disc mean=0.8040 [0.6247, 0.9317], val mean=0.8175 [0.4721, 0.9174] (20/20 layers CERTIFIED, p=0.000999!)
- **MXFP8 (`L20–23`, 512 experts, bit-exact OCP E4M3FN):** Gini mean=0.0696 [0.0636, 0.0798], top10/bot10=1.5651, dequant rel_frob=0.5800, E8M0 unchanged=0.2050
  - Router↔Expert Spearman ρ: disc mean=0.7665 ([0.838, 0.887, 0.664, 0.676]), val mean=0.8027 ([0.779, 0.844, 0.787, 0.802])

## Scan 2 — 201,024-Token Vocabulary X-Ray (`embed_tokens` + `lm_head`)
- `embed` vs `lm_head` Spearman ρ = **0.8827** (perm p = 0.000999000999000999)
- `embed_tokens` class_stats: `{"ASCII English words": {"count": 69628, "mean_rel_frob": 0.3499440848827362, "median_rel_frob": 0.3543238639831543}, "code/syntax": {"count": 42, "mean_rel_frob": 0.39722806215286255, "median_rel_frob": 0.41710591316223145}, "digits": {"count": 1100, "mean_rel_frob": 0.40367591381073, "median_rel_frob": 0.41545701026916504}, "math/LaTeX/symbols": {"count": 168, "mean_rel_frob": 0.4119813144207001, "median_rel_frob": 0.41859114170074463}, "non-ASCII/multilingual": {"count": 128804, "mean_rel_frob": 0.24492785334587097, "median_rel_frob": 0.2856597304344177}, "special/control": {"count": 1282, "mean_rel_frob": 0.09258469194173813, "median_rel_frob": 0.0}}`
- `embed_tokens` KW disc={'pvalue': 0.0, 'statistic': 23117.283203125} | val={'pvalue': 0.0, 'statistic': 23109.283203125}
- `embed_tokens` top-15 highest-shift tokens: `[(200051, "'<|unused_200051|>'", 2.0457), (199998, "'<|unused|>'", 1.4209), (200049, "'<|content_invoke_tool_json|", 1.3849), (200006, "'<|content_model_end_samplin", 1.3078), (199999, "'<|endoftext|>'", 1.2465), (200022, "'<|content_tool_error|>'", 1.1288), (200048, "'<|unused_200048|>'", 1.1066), (200034, "'<|unused_200034|>'", 1.0883), (200017, "'<|unused_200017|>'", 0.9386), (200003, "'<|message_tool|>'", 0.9334), (200025, "'<|unused_200025|>'", 0.9122), (200054, "'<|unused_200054|>'", 0.9033), (200053, "'<|unused_200053|>'", 0.9024), (200018, "'<|unused_200018|>'", 0.8868), (200050, "'<|unused_200050|>'", 0.8775)]`
- `embed_tokens` bottom-5 lowest-shift tokens: `[(200672, "'<id:200672>'", 0.0), (200681, "'<id:200681>'", 0.0), (200680, "'<id:200680>'", 0.0), (200679, "'<id:200679>'", 0.0), (200678, "'<id:200678>'", 0.0)]`
- `lm_head` class_stats: `{"ASCII English words": {"count": 69628, "mean_rel_frob": 0.18083913624286652, "median_rel_frob": 0.1826055943965912}, "code/syntax": {"count": 42, "mean_rel_frob": 0.2418706715106964, "median_rel_frob": 0.22577375173568726}, "digits": {"count": 1100, "mean_rel_frob": 0.2032056301832199, "median_rel_frob": 0.21120552718639374}, "math/LaTeX/symbols": {"count": 168, "mean_rel_frob": 0.22414693236351013, "median_rel_frob": 0.21803677082061768}, "non-ASCII/multilingual": {"count": 128804, "mean_rel_frob": 0.13175660371780396, "median_rel_frob": 0.14858907461166382}, "special/control": {"count": 1282, "mean_rel_frob": 0.035838186740875244, "median_rel_frob": 0.0}}`
- `lm_head` top-15 highest-shift tokens: `[(32, "'A'", 0.811), (6448, "'ãĢĲ'", 0.6426), (200010, "'<|end_message|>'", 0.63), (144134, "'Ð¤Ð¾ÑĤÐ¾'", 0.5901), (68025, "'##'", 0.5827), (865, "'An'", 0.5827), (39605, "'Against'", 0.5414), (98831, "'Thumbnail'", 0.5213), (65898, "'Foto'", 0.514), (199999, "'<|endoftext|>'", 0.4909), (1072, "'This'", 0.4827), (186106, "'ĠÎĶÎ·'", 0.4799), (149064, "'âīį'", 0.4755), (26267, "'âīª'", 0.4709), (35252, "'hmm'", 0.47)]`

## Scan 3 — Vision Encoder (23L) + Multimodal Projector vs LLM Core
- Group summary: `{
  "llm_core": {
    "count": 16,
    "max_rel_frob": 0.6930916327628152,
    "mean_rel_frob": 0.5920283999890241,
    "median_rel_frob": 0.594363626033904
  },
  "projector": {
    "count": 2,
    "max_rel_frob": 0.02746352536580587,
    "mean_rel_frob": 0.025593673078924208,
    "median_rel_frob": 0.025593673078924208
  },
  "vision_early": {
    "count": 126,
    "max_rel_frob": 0.0,
    "mean_rel_frob": 0.0,
    "median_rel_frob": 0.0
  },
  "vision_late": {
    "count": 288,
    "max_rel_frob": 0.0,
    "mean_rel_frob": 0.0,
    "median_rel_frob": 0.0
  }
}`
- Projector: `{
  "proj_in.weight": {
    "cos_sim": 0.9997185906498314,
    "effective_rank_pr": 1568.1775082589215,
    "l2_delta": 1.5183164340961275,
    "ndim": 2,
    "norm_base": 63.99965871456093,
    "norm_post": 63.99976897806596,
    "pr_over_min": 0.38285583697727577,
    "rank_tag": "matrix_2d",
    "rel_frob": 0.023723820792042546,
    "shape": [
      4096,
      4096
    ],
    "top1_energy": 0.0020346402463610478
  },
  "proj_out.weight": {
    "cos_sim": 0.9996228782532898,
    "effective_rank_pr": 1249.3138048525102,
    "l2_delta": 1.3182423402853831,
    "ndim": 2,
    "norm_base": 47.99974958519684,
    "norm_post": 47.999859481595166,
    "pr_over_min": 0.5422368944672353,
    "rank_tag": "matrix_2d",
    "rel_frob": 0.02746352536580587,
    "shape": [
      2304,
      4096
    ],
    "top1_energy": 0.0035380698058937814
  }
}`

## Scan 4 — Full 24-Layer LLM Core + 144 Loop Controllers
- Certified laws: `{
  "Q>K>O>V_discovery": {
    "holds": true,
    "k_mean": 0.5299247151320786,
    "o_mean": 0.438873133960384,
    "q_mean": 0.5946295268512318,
    "v_mean": 0.4078919678508377
  },
  "Q>K>O>V_validation": {
    "holds": true,
    "k_mean": 0.5231539971155684,
    "o_mean": 0.43451883033219985,
    "q_mean": 0.5879791208585747,
    "v_mean": 0.3960042958865811
  },
  "forget>gain>down_discovery": {
    "down_mean": 0.46125814681948246,
    "forget_mean": 0.6107937426168778,
    "gain_mean": 0.5515578283180772,
    "holds": true
  },
  "forget>gain>down_validation": {
    "down_mean": 0.4654998967768993,
    "forget_mean": 0.5942764825381972,
    "gain_mean": 0.5730108333220446,
    "holds": true
  },
  "router_early>late_discovery": {
    "early_mean": 0.31716981494439445,
    "holds": true,
    "late_mean": 0.19918524115922134
  },
  "router_early>late_validation": {
    "early_mean": 0.3148301263650545,
    "holds": true,
    "late_mean": 0.20304483646432475
  }
}`
- Controller spectral_norm_delta means: forget=2.181587507323926, gain=2.356621327182452, down=None

## Scan 5 — `atlas-lean#41883` Hadamard Gaussian Tail Audit (FWHT B=256)
- Attention BF16 (n=24): base excess_kurt=-0.00158 -> post=-0.00535 (Δ=-0.00377), max/RMS 1.3744->1.3765
- MXFP8 Experts (n=16): base excess_kurt=-0.00249 -> post=-0.00488 (Δ=-0.00240)
