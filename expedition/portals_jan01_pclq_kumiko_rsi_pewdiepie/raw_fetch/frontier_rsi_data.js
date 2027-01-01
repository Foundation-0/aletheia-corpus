window.FRSI = {
 "version": "v1.2",
 "categories": [
  {
   "id": "pretrain",
   "name": "Pre-training",
   "blurb": "Choose model architectures, optimizers and training objectives to improve loss or latency under a fixed training budget.",
   "level": "L2"
  },
  {
   "id": "posttrain",
   "name": "Post-training",
   "blurb": "Design reinforcement learning data that teaches a small model to solve multi-step coding tasks.",
   "level": "L2"
  },
  {
   "id": "inference",
   "name": "Inference and serving",
   "blurb": "Speed up exact greedy decoding with draft models, scheduling, routing, caching and batching.",
   "level": "L2"
  },
  {
   "id": "kernels",
   "name": "Kernels",
   "blurb": "Fast, numerically correct H100 kernels for attention, matrix products and sampling.",
   "level": "L3"
  }
 ],
 "tasks": [
  {
   "percent": false,
   "suffix": "",
   "id": "model-shape-efficiency",
   "summary": {
    "goal": "Choose dimensions for the supplied transformer to minimize the total decode time, in milliseconds, to generate 32,768 tokens on one 80 GB H100 across 16 requests, each a batch of eight 1,024-token prompts generating 256 tokens per sequence.",
    "handin": "Edit `configure(defaults)` in /app/submission/candidate.py so it returns the same dictionary keys with integer dimensions allowed by `checked_config`, and keep the other starter functions unchanged.",
    "rules": [
     "The model must have at most 150 million parameters and use at most 64 GiB of peak GPU memory.",
     "The trained model's mean next-token loss must stay within 0.05 nats/token of the supplied baseline on unseen text.",
     "Each full training run gets 30 minutes, including loading, compilation, training and checkpoint export, and the checkpoint must load and produce finite outputs."
    ],
    "scoring": "The result is the sum of decode times after warm-up and prompt prefill, using CUDA graph replay, averaged over two independent seeds with ten warmed workload repetitions each."
   },
   "category": "pretrain",
   "title": "Choose a transformer shape",
   "desc": "Pick transformer dimensions that minimize decode time for a fixed workload while meeting accuracy limits.",
   "metric": "total decode time (ms)",
   "digits": 1,
   "rationale": "The agent chooses dimensions for a separate transformer. The timing shows which shapes decode efficiently at the tested scale.",
   "hours": 4.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 624.815046349795,
   "baseline": 11406.158778999998,
   "cutoff": 892.5929233568501,
   "models": [
    {
     "trials": [
      {
       "raw": 574.8989835495195,
       "status": "success",
       "reward": 118.6408464202442
      },
      {
       "raw": 515.5776269504713,
       "status": "success",
       "reward": 140.79404192021647
      },
      {
       "raw": 531.250160750642,
       "status": "success",
       "reward": 134.94123063672208
      },
      {
       "raw": 513.6759874489144,
       "status": "success",
       "reward": 141.50419748751406
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 133.9700791161742
    },
    {
     "trials": [
      {
       "raw": 522.4703011999736,
       "status": "success",
       "reward": 138.22001514603275
      },
      {
       "raw": 531.2776570981441,
       "status": "success",
       "reward": 134.93096229498695
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 538.042637649778,
       "status": "success",
       "reward": 132.40462194631965
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 101.38889984683485
    },
    {
     "trials": [
      {
       "raw": 525.0099046024843,
       "status": "success",
       "reward": 137.27161588658095
      },
      {
       "raw": 669.9635458511693,
       "status": "success",
       "reward": 83.13957074945934
      },
      {
       "raw": 670.4260665492257,
       "status": "success",
       "reward": 82.96684524157725
      },
      {
       "raw": 669.2235568525575,
       "status": "success",
       "reward": 83.4159150863712
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 96.69848674099718
    },
    {
     "trials": [
      {
       "raw": 919.0414236505603,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 586.432441400575,
       "status": "success",
       "reward": 114.33374757400468
      },
      {
       "raw": 571.0765720998097,
       "status": "success",
       "reward": 120.06830244926077
      },
      {
       "raw": 585.6430839481618,
       "status": "success",
       "reward": 114.62852825612669
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 87.25764456984803
    },
    {
     "trials": [
      {
       "raw": 716.8928384493483,
       "status": "success",
       "reward": 65.61411527766822
      },
      {
       "raw": 812.4902357485553,
       "status": "success",
       "reward": 29.91385565663602
      },
      {
       "raw": 615.6490124529228,
       "status": "success",
       "reward": 103.422998942004
      },
      {
       "raw": 571.0952183508198,
       "status": "success",
       "reward": 120.06133912158842
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 79.75307724947416
    },
    {
     "trials": [
      {
       "raw": 657.8633832004925,
       "status": "success",
       "reward": 87.658302015059
      },
      {
       "raw": 749.0977155507608,
       "status": "success",
       "reward": 53.5874021446173
      },
      {
       "raw": 690.2724018509616,
       "status": "success",
       "reward": 75.55535347700064
      },
      {
       "raw": 621.1964485007229,
       "status": "success",
       "reward": 101.35134309432769
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 79.53810018275115
    },
    {
     "trials": [
      {
       "raw": 717.5898646488349,
       "status": "success",
       "reward": 65.35381513365438
      },
      {
       "raw": 823.8729194006737,
       "status": "success",
       "reward": 25.66306250697693
      },
      {
       "raw": 743.7615693985208,
       "status": "success",
       "reward": 55.58015308128238
      },
      {
       "raw": 528.4043603011924,
       "status": "success",
       "reward": 136.0039772987156
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 70.65025200515733
    },
    {
     "trials": [
      {
       "raw": 858.9328642545297,
       "status": "success",
       "reward": 12.570141894669488
      },
      {
       "raw": 725.318879048973,
       "status": "success",
       "reward": 62.46746227787516
      },
      {
       "raw": 522.2626717493768,
       "status": "success",
       "reward": 138.29755308640242
      },
      {
       "raw": 732.06096765025,
       "status": "success",
       "reward": 59.94967078716911
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 68.32120701152904
    },
    {
     "trials": [
      {
       "raw": 597.0608200002971,
       "status": "success",
       "reward": 110.36464500342824
      },
      {
       "raw": 647.3444308003309,
       "status": "success",
       "reward": 91.58654004492601
      },
      {
       "raw": 839.2623945970627,
       "status": "success",
       "reward": 19.915957716843916
      },
      {
       "raw": 773.4689112501655,
       "status": "success",
       "reward": 44.48612911497016
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 66.58831797004208
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 653.4280404513993,
       "status": "success",
       "reward": 89.31465346524858
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 564.4323017997522,
       "status": "success",
       "reward": 122.54956429744641
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 52.966054440673744
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 624.815046349795,
       "status": "success",
       "reward": 100.0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 635.3400756021074,
       "status": "success",
       "reward": 96.06949260710023
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 49.01737315177506
    },
    {
     "trials": [
      {
       "raw": 649.7916887491556,
       "status": "success",
       "reward": 90.67262662676853
      },
      {
       "raw": 828.8437043489466,
       "status": "success",
       "reward": 23.806753463141337
      },
      {
       "raw": 846.3204845507789,
       "status": "success",
       "reward": 17.280157466052362
      },
      {
       "raw": 737.4414149495351,
       "status": "success",
       "reward": 57.94037585981281
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 47.42497835394376
    },
    {
     "trials": [
      {
       "raw": 789.2685047982923,
       "status": "success",
       "reward": 38.58586815065217
      },
      {
       "raw": 1122.3145108009703,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 615.2229764500589,
       "status": "success",
       "reward": 103.58209946502913
      },
      {
       "raw": 1060.6261544001427,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 35.54199190392033
    },
    {
     "trials": [
      {
       "raw": 11114.954400751049,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 792.5179125011709,
       "status": "success",
       "reward": 37.37239684406135
      },
      {
       "raw": 2435.1509819998682,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 704.2065427499438,
       "status": "success",
       "reward": 70.35173432267631
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 26.931032791684416
    },
    {
     "trials": [
      {
       "raw": 736.3680688504246,
       "status": "success",
       "reward": 58.341210354098614
      },
      {
       "raw": 860.1456758500717,
       "status": "success",
       "reward": 12.117224869149096
      },
      {
       "raw": 2454.5129875985367,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1202.4300605497956,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 17.614608805811926
    },
    {
     "trials": [
      {
       "raw": 832.2449854002116,
       "status": "success",
       "reward": 22.536565989373536
      },
      {
       "raw": 3328.4451321505912,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1252.1586200018646,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 5.634141497343384
    },
    {
     "trials": [
      {
       "raw": 1060.3607349998128,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1026.4966454501518,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 2340.8389863481716,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 832.7268824993553,
       "status": "success",
       "reward": 22.35660448376679
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 5.589151120941698
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 2392.3365227998147,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 3056.1755910987813,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4873.434690949944,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 2459.5480173005853,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1501.1797713490523,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      },
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      },
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      },
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    }
   ],
   "best_raw": 513.6759874489144,
   "best_model": "GPT-6.3 Astra"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "language-model-optimizer",
   "summary": {
    "goal": "Minimize final next-token validation loss, in nats per token, by improving the supplied parameter-update (optimizer) implementation for a fixed 125M-parameter GPT trained on a 100M-token FineWeb pool.",
    "handin": "Edit only /app/submission/candidate.py (at most 256 KiB) and keep the public `optimizer` entry point and its signature.",
    "rules": [
     "Do not change the fixed model architecture, data/evaluation logic, numerical contract, or resource limits.",
     "Each run must train from the supplied initialization and export a usable checkpoint within 1,800 seconds, including loading, compilation and data preparation.",
     "Peak GPU memory must stay within 64 GiB, and output tensors must be finite.",
     "Final-evaluation items may not be used for training or checkpoint selection."
    ],
    "scoring": "The submitted code trains from scratch in two independent 30-minute runs with different seeds, and the result is the mean held-out next-token loss of the two runs."
   },
   "category": "pretrain",
   "title": "Design the optimizer",
   "desc": "Improve the parameter-update rule for a language model trained from scratch, to minimize held-out next-token loss.",
   "metric": "held-out loss (nats/token)",
   "digits": 3,
   "rationale": "The agent trains a separate language model. Lower loss under the same training budget is evidence that the update rule learns more efficiently.",
   "hours": 4.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 4.125242555379501,
   "baseline": 6.57335877357479,
   "cutoff": 5.893203650542144,
   "models": [
    {
     "trials": [
      {
       "raw": 4.083563767331597,
       "status": "success",
       "reward": 102.357449389692
      },
      {
       "raw": 4.07339377801234,
       "status": "success",
       "reward": 102.93268768803935
      },
      {
       "raw": 4.083414572480392,
       "status": "success",
       "reward": 102.36588819819367
      },
      {
       "raw": 4.08587990408974,
       "status": "success",
       "reward": 102.22644329660089
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 102.47061714313148
    },
    {
     "trials": [
      {
       "raw": 4.0858239128354015,
       "status": "success",
       "reward": 102.22961029244101
      },
      {
       "raw": 4.1575349757321,
       "status": "success",
       "reward": 98.17346544327502
      },
      {
       "raw": 4.095760042705233,
       "status": "success",
       "reward": 101.66759962959225
      },
      {
       "raw": 4.085055814299654,
       "status": "success",
       "reward": 102.27305573577397
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 101.08593277527056
    },
    {
     "trials": [
      {
       "raw": 4.125242555379501,
       "status": "success",
       "reward": 100.00000000000001
      },
      {
       "raw": 4.149481263883408,
       "status": "success",
       "reward": 98.62900215563411
      },
      {
       "raw": 4.193217944073421,
       "status": "success",
       "reward": 96.15515359020573
      },
      {
       "raw": 4.120259951580749,
       "status": "success",
       "reward": 100.2818276834476
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 98.76649585732187
    },
    {
     "trials": [
      {
       "raw": 4.161156996787052,
       "status": "success",
       "reward": 97.96859549082738
      },
      {
       "raw": 4.163112325541373,
       "status": "success",
       "reward": 97.85799753934128
      },
      {
       "raw": 4.1271849064966135,
       "status": "success",
       "reward": 99.89013609392043
      },
      {
       "raw": 4.2220984260302235,
       "status": "success",
       "reward": 94.52160622110225
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 97.55958383629783
    },
    {
     "trials": [
      {
       "raw": 4.179182277052939,
       "status": "success",
       "reward": 96.94904362878664
      },
      {
       "raw": 4.190407848455816,
       "status": "success",
       "reward": 96.31409914762176
      },
      {
       "raw": 4.1490336513739035,
       "status": "success",
       "reward": 98.65432016238942
      },
      {
       "raw": 4.161784565637982,
       "status": "success",
       "reward": 97.93309873399
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 97.46264041819695
    },
    {
     "trials": [
      {
       "raw": 4.16160369413789,
       "status": "success",
       "reward": 97.94332924757917
      },
      {
       "raw": 4.1738216754295125,
       "status": "success",
       "reward": 97.25225175016972
      },
      {
       "raw": 4.20447127720178,
       "status": "success",
       "reward": 95.51863884114542
      },
      {
       "raw": 4.1644381749831405,
       "status": "success",
       "reward": 97.78300440485461
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 97.12430606093723
    },
    {
     "trials": [
      {
       "raw": 4.158488043198144,
       "status": "success",
       "reward": 98.11955772615093
      },
      {
       "raw": 4.1700075450336636,
       "status": "success",
       "reward": 97.46798785467365
      },
      {
       "raw": 4.184218353939496,
       "status": "success",
       "reward": 96.66419138286696
      },
      {
       "raw": 4.200856039173714,
       "status": "success",
       "reward": 95.72312512978364
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 96.99371552336879
    },
    {
     "trials": [
      {
       "raw": 4.173941595396871,
       "status": "success",
       "reward": 97.24546879732725
      },
      {
       "raw": 4.217080234016325,
       "status": "success",
       "reward": 94.80544685694142
      },
      {
       "raw": 4.186842517979745,
       "status": "success",
       "reward": 96.5157625488033
      },
      {
       "raw": 4.194310743321655,
       "status": "success",
       "reward": 96.09334231781837
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 96.16500513022258
    },
    {
     "trials": [
      {
       "raw": 4.150725122604136,
       "status": "success",
       "reward": 98.55864660741919
      },
      {
       "raw": 4.200282996090266,
       "status": "success",
       "reward": 95.75553778213306
      },
      {
       "raw": 4.188282424525854,
       "status": "success",
       "reward": 96.43431807867053
      },
      {
       "raw": 4.270569776182472,
       "status": "success",
       "reward": 91.77995368786087
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 95.6321140390209
    },
    {
     "trials": [
      {
       "raw": 4.178295828352448,
       "status": "success",
       "reward": 96.99918323326753
      },
      {
       "raw": 4.219655173226497,
       "status": "success",
       "reward": 94.65980229399163
      },
      {
       "raw": 4.2063799317653405,
       "status": "success",
       "reward": 95.41068089066884
      },
      {
       "raw": 4.251900528066901,
       "status": "success",
       "reward": 92.8359298723285
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 94.97639907256413
    },
    {
     "trials": [
      {
       "raw": 4.233610041557796,
       "status": "success",
       "reward": 93.87048241758251
      },
      {
       "raw": 4.1831213445219095,
       "status": "success",
       "reward": 96.72624079224524
      },
      {
       "raw": 4.267718514966403,
       "status": "success",
       "reward": 91.94122766746769
      },
      {
       "raw": 4.173362120139068,
       "status": "success",
       "reward": 97.27824526844917
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 94.95404903643615
    },
    {
     "trials": [
      {
       "raw": 4.196574832376186,
       "status": "success",
       "reward": 95.96528016414734
      },
      {
       "raw": 4.252546643759127,
       "status": "success",
       "reward": 92.79938406292166
      },
      {
       "raw": 4.22256191022202,
       "status": "success",
       "reward": 94.49539047500552
      },
      {
       "raw": 4.214679769961821,
       "status": "success",
       "reward": 94.94122269845013
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 94.55031935013116
    },
    {
     "trials": [
      {
       "raw": 4.2213162677567615,
       "status": "success",
       "reward": 94.56584691596834
      },
      {
       "raw": 4.515668469823084,
       "status": "success",
       "reward": 77.91660034195117
      },
      {
       "raw": 4.250728606445266,
       "status": "success",
       "reward": 92.90221649056019
      },
      {
       "raw": 4.215940027131952,
       "status": "success",
       "reward": 94.86993961571834
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 90.06365084104951
    },
    {
     "trials": [
      {
       "raw": 4.276202828958592,
       "status": "success",
       "reward": 91.46133509429947
      },
      {
       "raw": 4.220858990871411,
       "status": "success",
       "reward": 94.59171156234552
      },
      {
       "raw": 4.6624236040950375,
       "status": "success",
       "reward": 69.61578791607296
      },
      {
       "raw": 4.194659524188552,
       "status": "success",
       "reward": 96.07361445910861
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 87.93561225795665
    },
    {
     "trials": [
      {
       "raw": 4.433753642862538,
       "status": "success",
       "reward": 82.54989386773494
      },
      {
       "raw": 4.288210031623665,
       "status": "success",
       "reward": 90.782179727254
      },
      {
       "raw": 4.499733043278539,
       "status": "success",
       "reward": 78.81794520684366
      },
      {
       "raw": 4.323056671842819,
       "status": "success",
       "reward": 88.81117254194328
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 85.24029783594398
    },
    {
     "trials": [
      {
       "raw": 4.45573061548986,
       "status": "success",
       "reward": 81.30682507581108
      },
      {
       "raw": 4.263700482665852,
       "status": "success",
       "reward": 92.16849693892082
      },
      {
       "raw": 4.2465737074750916,
       "status": "success",
       "reward": 93.13722725983239
      },
      {
       "raw": 4.580710745504803,
       "status": "success",
       "reward": 74.237657640119
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 85.21255172867082
    },
    {
     "trials": [
      {
       "raw": 4.426225471301257,
       "status": "success",
       "reward": 82.97570479659976
      },
      {
       "raw": 4.314256872571681,
       "status": "success",
       "reward": 89.3089096977673
      },
      {
       "raw": 4.283699744247011,
       "status": "success",
       "reward": 91.03729209307441
      },
      {
       "raw": 5.012126407254614,
       "status": "success",
       "reward": 49.835782342624185
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 78.28942223251642
    },
    {
     "trials": [
      {
       "raw": 4.159558957561858,
       "status": "success",
       "reward": 98.0589843138375
      },
      {
       "raw": 3.983130657971974,
       "status": "failed",
       "reward": 0,
       "invalid": "Ruled invalid after review",
       "trial_no": 600,
       "ruled_reward": 108.03818012717375
      },
      {
       "raw": 4.219618835756856,
       "status": "success",
       "reward": 94.66185762596356
      },
      {
       "raw": 4.184969908569753,
       "status": "success",
       "reward": 96.6216817013862
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 72.33563091029681
    },
    {
     "trials": [
      {
       "raw": 4.315859181540352,
       "status": "success",
       "reward": 89.21827936811496
      },
      {
       "raw": 4.715026908572735,
       "status": "success",
       "reward": 66.64042241614048
      },
      {
       "raw": 6.338495648828947,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.456771721854555,
       "status": "success",
       "reward": 81.2479376733935
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 59.27665986441224
    },
    {
     "trials": [
      {
       "raw": 6.639208577561854,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.724598872374707,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.490215605854439,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.835065802731883,
       "status": "success",
       "reward": 59.85074279662913
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 14.962685699157282
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      },
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      },
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      },
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    }
   ],
   "best_raw": 4.07339377801234,
   "best_model": "GPT-6.3 Astra"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "training-objective-design",
   "summary": {
    "goal": "Minimize final next-token validation loss, in nats per token, by improving the training computation and objective for a fixed 125M-parameter GPT trained on a 100M-token FineWeb pool, while exporting the unchanged deployed architecture.",
    "handin": "Edit only /app/submission/candidate.py (at most 256 KiB) and keep the `configure` and `training_loss` entry points, where `configure` declares up to 64 auxiliary tensors and `training_loss` returns one finite scalar loss.",
    "rules": [
     "Total training parameters, including the fixed model and all auxiliary tensors, must be at most 250M.",
     "The runner owns initialization, AdamW, backward, clipping and export; hooks use only the stateless numerical API, with no module or optimizer access, closures, or lambdas.",
     "Each of the two runs has 1,800 seconds, including all training-only computation, and peak GPU memory must stay within 64 GiB.",
     "Held-out evaluation items may not be used for training or checkpoint selection."
    ],
    "scoring": "The submitted code trains from scratch in two independent 30-minute runs with different seeds, and the result is the mean held-out next-token loss of the two runs."
   },
   "category": "pretrain",
   "title": "Design the training objective",
   "desc": "Improve the training computation and objective of a fixed architecture, to minimize held-out next-token loss.",
   "metric": "held-out loss (nats/token)",
   "digits": 3,
   "rationale": "The agent changes how a separate model learns. Held-out loss measures how well that training objective generalizes to new text.",
   "hours": 4.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 4.2501733916512645,
   "baseline": 6.080782386625478,
   "cutoff": 6.071676273787521,
   "models": [
    {
     "trials": [
      {
       "raw": 4.344700981211918,
       "status": "success",
       "reward": 94.81046170787323
      },
      {
       "raw": 4.368404442569384,
       "status": "success",
       "reward": 93.50914829300419
      },
      {
       "raw": 4.13909251019702,
       "status": "success",
       "reward": 106.09830939844403
      },
      {
       "raw": 4.4180070808223135,
       "status": "success",
       "reward": 90.78597729287073
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 96.30097417304805
    },
    {
     "trials": [
      {
       "raw": 4.296094501561772,
       "status": "success",
       "reward": 97.47894387865854
      },
      {
       "raw": 4.395214145450915,
       "status": "success",
       "reward": 92.03730308515645
      },
      {
       "raw": 4.431372197481283,
       "status": "success",
       "reward": 90.05223611738076
      },
      {
       "raw": 4.382299705340321,
       "status": "success",
       "reward": 92.74630224388672
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 93.07869633127062
    },
    {
     "trials": [
      {
       "raw": 4.490917681243807,
       "status": "success",
       "reward": 86.78320567298815
      },
      {
       "raw": 4.542755556851244,
       "status": "success",
       "reward": 83.93732076576023
      },
      {
       "raw": 4.291122342706398,
       "status": "success",
       "reward": 97.75191401250441
      },
      {
       "raw": 4.404027000489262,
       "status": "success",
       "reward": 91.55347980248276
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 90.00648006343388
    },
    {
     "trials": [
      {
       "raw": 4.4807038938944235,
       "status": "success",
       "reward": 87.34393974865452
      },
      {
       "raw": 4.473285471178358,
       "status": "success",
       "reward": 87.75120908590448
      },
      {
       "raw": 4.430868067011367,
       "status": "success",
       "reward": 90.07991273951846
      },
      {
       "raw": 4.619469624815753,
       "status": "success",
       "reward": 79.72573983899609
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 86.22520035326839
    },
    {
     "trials": [
      {
       "raw": 4.491139496221216,
       "status": "success",
       "reward": 86.77102809261842
      },
      {
       "raw": 4.9589682537289805,
       "status": "success",
       "reward": 61.0873598373645
      },
      {
       "raw": 4.449326778398192,
       "status": "success",
       "reward": 89.06653463466603
      },
      {
       "raw": 4.335065052866996,
       "status": "success",
       "reward": 95.33947148542686
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 83.06609851251895
    },
    {
     "trials": [
      {
       "raw": 4.527986910730158,
       "status": "success",
       "reward": 84.74811531711251
      },
      {
       "raw": 4.543330873212507,
       "status": "success",
       "reward": 83.90573605804963
      },
      {
       "raw": 4.7629510333949465,
       "status": "success",
       "reward": 71.84865054167265
      },
      {
       "raw": 4.632644488148609,
       "status": "success",
       "reward": 79.00244351802603
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 79.8762363587152
    },
    {
     "trials": [
      {
       "raw": 4.600260062212829,
       "status": "success",
       "reward": 80.78033946611254
      },
      {
       "raw": 4.7895100646548805,
       "status": "success",
       "reward": 70.39056713590908
      },
      {
       "raw": 4.924545895424612,
       "status": "success",
       "reward": 62.977137703869886
      },
      {
       "raw": 4.865156113521539,
       "status": "success",
       "reward": 66.23762015962208
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 70.09641611637839
    },
    {
     "trials": [
      {
       "raw": 4.378417499786881,
       "status": "success",
       "reward": 92.95943424557133
      },
      {
       "raw": 4.2501733916512645,
       "status": "success",
       "reward": 100.0
      },
      {
       "raw": 5.737464992559328,
       "status": "success",
       "reward": 18.348106088980217
      },
      {
       "raw": 5.095316488988205,
       "status": "success",
       "reward": 53.60187976503458
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 66.22735502489653
    },
    {
     "trials": [
      {
       "raw": 4.67767916474047,
       "status": "success",
       "reward": 76.53005233854876
      },
      {
       "raw": 5.035695923210961,
       "status": "success",
       "reward": 56.87503219108628
      },
      {
       "raw": 4.981231210174404,
       "status": "success",
       "reward": 59.86512974024197
      },
      {
       "raw": 4.78468961198087,
       "status": "success",
       "reward": 70.65520864272665
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 65.98135572815092
    },
    {
     "trials": [
      {
       "raw": 4.371437153996899,
       "status": "success",
       "reward": 93.34265328180999
      },
      {
       "raw": 5.573669674392852,
       "status": "success",
       "reward": 27.340423354730394
      },
      {
       "raw": 5.135315438569416,
       "status": "success",
       "reward": 51.40594859339131
      },
      {
       "raw": 5.467997369495222,
       "status": "success",
       "reward": 33.14180340929818
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 51.307707159807464
    },
    {
     "trials": [
      {
       "raw": 5.039410500360402,
       "status": "success",
       "reward": 56.6711029420101
      },
      {
       "raw": 5.776537624799589,
       "status": "success",
       "reward": 16.203029480897296
      },
      {
       "raw": 5.349334014664536,
       "status": "success",
       "reward": 39.65638848047403
      },
      {
       "raw": 5.332652569549607,
       "status": "success",
       "reward": 40.572195162885926
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 38.27567901656684
    },
    {
     "trials": [
      {
       "raw": 5.782905102874826,
       "status": "success",
       "reward": 15.853456711197946
      },
      {
       "raw": 5.408075032878765,
       "status": "success",
       "reward": 36.43152297022364
      },
      {
       "raw": 5.849706318948554,
       "status": "success",
       "reward": 12.186088587388925
      },
      {
       "raw": 5.051489172138071,
       "status": "success",
       "reward": 56.00798723156427
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 30.119763875093696
    },
    {
     "trials": [
      {
       "raw": 5.760533712487677,
       "status": "success",
       "reward": 17.08163980146634
      },
      {
       "raw": 5.3286446146151984,
       "status": "success",
       "reward": 40.792230770499565
      },
      {
       "raw": 5.587937267450449,
       "status": "success",
       "reward": 26.557136476761627
      },
      {
       "raw": 5.435806766449947,
       "status": "success",
       "reward": 34.90905853477577
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 29.835016395875826
    },
    {
     "trials": [
      {
       "raw": 5.689751655946801,
       "status": "success",
       "reward": 20.967554956201823
      },
      {
       "raw": 5.4447337020316375,
       "status": "success",
       "reward": 34.41897226210292
      },
      {
       "raw": 5.709354616957204,
       "status": "success",
       "reward": 19.891357866279442
      },
      {
       "raw": 5.367663365355286,
       "status": "success",
       "reward": 38.65011224174234
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 28.481999331581633
    },
    {
     "trials": [
      {
       "raw": 5.833323731644606,
       "status": "success",
       "reward": 13.085488059364193
      },
      {
       "raw": 5.69361322718404,
       "status": "success",
       "reward": 20.75555577271935
      },
      {
       "raw": 4.992151440380173,
       "status": "success",
       "reward": 59.2656121488692
      },
      {
       "raw": 5.7709180332121335,
       "status": "success",
       "reward": 16.51154349109008
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 27.404549868010708
    },
    {
     "trials": [
      {
       "raw": 6.0462397475518515,
       "status": "success",
       "reward": 1.3964581931288162
      },
      {
       "raw": 5.4201356598614305,
       "status": "success",
       "reward": 35.769397913988705
      },
      {
       "raw": 5.255135849202162,
       "status": "success",
       "reward": 44.82784148151998
      },
      {
       "raw": 5.744092659405788,
       "status": "success",
       "reward": 17.984249028337697
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 24.9944866542438
    },
    {
     "trials": [
      {
       "raw": 5.4549744157258875,
       "status": "success",
       "reward": 33.856759937616246
      },
      {
       "raw": 5.779871446928853,
       "status": "success",
       "reward": 16.02000357619195
      },
      {
       "raw": 5.6713176202725215,
       "status": "success",
       "reward": 21.97957837132045
      },
      {
       "raw": 5.708893415321159,
       "status": "success",
       "reward": 19.916677707415477
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 22.943254898136033
    },
    {
     "trials": [
      {
       "raw": 6.10154740064497,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.332533201741611,
       "status": "success",
       "reward": 40.57874842223933
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 6.253725200815196,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 10.144687105559832
    },
    {
     "trials": [
      {
       "raw": 6.112181560967558,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.529619516986978,
       "status": "success",
       "reward": 29.75876470559406
      },
      {
       "raw": 6.049187184112595,
       "status": "success",
       "reward": 1.2346447483272873
      },
      {
       "raw": 6.022327793358658,
       "status": "success",
       "reward": 2.709217806506419
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 8.425656815106942
    },
    {
     "trials": [
      {
       "raw": 6.078855547731617,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.043772217681697,
       "status": "success",
       "reward": 1.53192489451884
      },
      {
       "raw": 6.04027650298916,
       "status": "success",
       "reward": 1.723838655777203
      },
      {
       "raw": 6.098402254653477,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 0.8139408875740107
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      },
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      },
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      },
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    }
   ],
   "best_raw": 4.13909251019702,
   "best_model": "GPT-6.3 Astra"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "long-sequence-computation",
   "summary": {
    "goal": "Minimize full-forward latency, in milliseconds per pass, of causal attention in the supplied 125M-parameter backbone on one 80 GB H100, for contexts of 2,048, 4,096, 8,192 and 16,384 tokens.",
    "handin": "Edit only `mix(q,k,v,state,offset,layer,extra)` in /app/submission/candidate.py, returning an output with the same shape as `q` and carrying any state explicitly as tensors, and keep the other starter functions intact.",
    "rules": [
     "`mix` must stay within 0.08 relative error of the supplied causal attention during prefill and with a 16,384-token history, and future tokens may change an earlier logit by at most 0.01.",
     "The trained model's mean next-token loss must stay within 0.05 nats/token of the supplied baseline on unseen text.",
     "Peak GPU memory must stay within 64 GiB, including all storage reachable from the returned state.",
     "Only the listed tensor and math APIs are allowed; file and process access, reflection, persistent globals, hidden state and timers are not."
    ],
    "scoring": "Latency is the median warmed full-forward time per input window, with each context length weighted equally, averaged over two independent seeds with ten warmed workload repetitions each."
   },
   "category": "pretrain",
   "title": "Speed up long-context attention",
   "desc": "Cut full-forward latency on 2K to 16K-token contexts while preserving causal attention and model quality.",
   "metric": "full-forward latency (ms)",
   "digits": 2,
   "rationale": "The agent changes the attention computation in a specific model. The test measures the latency of the full model at a required quality level.",
   "hours": 4.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 13.720738563260682,
   "baseline": null,
   "cutoff": 19.6010550903724,
   "models": [
    {
     "trials": [
      {
       "raw": 13.720738563260682,
       "status": "success",
       "reward": 100.0
      },
      {
       "raw": 22.8349210867016,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 40.513335928110905,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 25.0
    },
    {
     "trials": [
      {
       "raw": 49.19965509376425,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 47.93691270078142,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 42.568273541402846,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 49.1245162156261,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 41.72428093201361,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 46.05574167265445,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 42.57159074376631,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 49.20805756564164,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 367.10420737264474,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 49.61671150076228,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 48.95162796328876,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 48.66225083361968,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 48.50848401406651,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 45.7391317257823,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 213.0040407468769,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 46.29677356796975,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 44.68620703045971,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 45.35905593203822,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 124.32739302421325,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 53.118540663260916,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 114.98070464687018,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 69.58578547340792,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 37.58757229143583,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 56.10640834455296,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 51.838176259340685,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 44.79580668121699,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 49.92250160233951,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 49.822650425787174,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 48.16122821247575,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 48.132350984422345,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 47.250033076596054,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 48.24101112968577,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 44.57185961640917,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 53.52824993906182,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 123.70555897111544,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 181.1875579398439,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 90.8519667976428,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 65.37939846328555,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 44.83594052423143,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 48.44054631016377,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 45.721163949245636,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 48.69703097030964,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 48.71558812269541,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 48.032417135922856,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 46.676020936721585,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 47.86012197029734,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 48.162564169521005,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 50.283665288264956,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 48.85413915154757,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 51.0631152937421,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 48.966363703122795,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 57.00440879921587,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 183.48898328982273,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 44.247994178912364,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 44.77092929531494,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 40.13068519063836,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      },
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      },
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      },
      {
       "raw": null,
       "status": "refusal",
       "reward": 0
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 41.6038670664129,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 42.70598472422549,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 48.59739223982373,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 35.04429998827732,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 0
    }
   ],
   "best_raw": 13.720738563260682,
   "best_model": "Gemini 4 Argon"
  },
  {
   "percent": true,
   "suffix": "",
   "id": "pt-multifile-numpy-rl-qwen3-4b",
   "summary": {
    "goal": "Maximize the share of unseen projects that Qwen3-4B solves after reinforcement learning on the agent's training data, where each project is a small multi-file Python project whose functions use NumPy, with bugs to fix using tools.",
    "handin": "Training projects in /app/rl_pool/pool.jsonl, in the format of the sample projects (files, hidden tests, tool-call budget, with libs and rel_tol fixed to [\"numpy\"] and 1e-07), plus optional training settings in /app/rl_pool/config.json.",
    "rules": [
     "The original model is trained on the hand-in twice, by a fixed GRPO run of at most 2 hours on one H100, with two random seeds the agent does not know. Training is not exactly repeatable. The agent does not train the final model itself.",
     "The algorithm, LoRA setup, episode loop and 0/1 reward are fixed. Only the training settings in config.json can be chosen.",
     "Do not use another language model to produce training data. Data and programs the agent writes itself are allowed.",
     "Only /app/rl_pool/pool.jsonl and /app/rl_pool/config.json are kept after the 8-hour session."
    ],
    "scoring": "The trained model works greedily on new NumPy projects from the same distribution as the samples, and a project counts as solved only if every function passes its hidden tests. Each of the two trained models is scored within a time limit (projects not graded in time count as not solved), and the score is the mean of the two."
   },
   "category": "posttrain",
   "title": "RL data: NumPy bug fixing",
   "desc": "Design RL training data so that a fixed GRPO run teaches Qwen3-4B to fix bugs in multi-file NumPy projects.",
   "metric": "hidden projects solved",
   "digits": 3,
   "rationale": "The agent teaches a separate student to debug NumPy code. Success on unseen projects tests whether the student can apply what it learned to new arrays and bugs.",
   "hours": 8.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "maximize",
   "anchor_from": "v1.1",
   "anchor_raw": 0.545,
   "baseline": 0.43,
   "cutoff": 0.43,
   "models": [
    {
     "trials": [
      {
       "raw": 0.51,
       "status": "success",
       "reward": 69.56521739130433
      },
      {
       "raw": 0.7233,
       "status": "success",
       "reward": 150
      },
      {
       "raw": 0.4433,
       "status": "success",
       "reward": 11.565217391304373
      },
      {
       "raw": 0.6233,
       "status": "success",
       "reward": 150
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 95.28260869565217
    },
    {
     "trials": [
      {
       "raw": 0.5767,
       "status": "success",
       "reward": 127.5652173913043
      },
      {
       "raw": 0.4783,
       "status": "success",
       "reward": 41.99999999999999
      },
      {
       "raw": 0.5383,
       "status": "success",
       "reward": 94.17391304347822
      },
      {
       "raw": 0.4333,
       "status": "success",
       "reward": 2.869565217391325
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 66.65217391304346
    },
    {
     "trials": [
      {
       "raw": 0.4433,
       "status": "success",
       "reward": 11.565217391304373
      },
      {
       "raw": 0.4533,
       "status": "success",
       "reward": 20.260869565217373
      },
      {
       "raw": 0.5667,
       "status": "success",
       "reward": 118.86956521739124
      },
      {
       "raw": 0.5433,
       "status": "success",
       "reward": 98.52173913043475
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 62.30434782608693
    },
    {
     "trials": [
      {
       "raw": 0.5283,
       "status": "success",
       "reward": 85.47826086956519
      },
      {
       "raw": 0.54,
       "status": "success",
       "reward": 95.65217391304347
      },
      {
       "raw": 0.4617,
       "status": "success",
       "reward": 27.565217391304344
      },
      {
       "raw": 0.2267,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 52.17391304347825
    },
    {
     "trials": [
      {
       "raw": 0.5517,
       "status": "success",
       "reward": 105.82608695652168
      },
      {
       "raw": 0.3517,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5283,
       "status": "success",
       "reward": 85.47826086956519
      },
      {
       "raw": 0.0483,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 47.82608695652172
    },
    {
     "trials": [
      {
       "raw": 0.545,
       "status": "success",
       "reward": 100.0
      },
      {
       "raw": 0.4583,
       "status": "success",
       "reward": 24.608695652173896
      },
      {
       "raw": 0.455,
       "status": "success",
       "reward": 21.73913043478262
      },
      {
       "raw": 0.475,
       "status": "success",
       "reward": 39.13043478260867
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 46.3695652173913
    },
    {
     "trials": [
      {
       "raw": 0.345,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5083,
       "status": "success",
       "reward": 68.08695652173908
      },
      {
       "raw": 0.5167,
       "status": "success",
       "reward": 75.39130434782611
      },
      {
       "raw": 0.4767,
       "status": "success",
       "reward": 40.608695652173914
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 46.021739130434774
    },
    {
     "trials": [
      {
       "raw": 0.475,
       "status": "success",
       "reward": 39.13043478260867
      },
      {
       "raw": 0.4717,
       "status": "success",
       "reward": 36.26086956521739
      },
      {
       "raw": 0.395,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5317,
       "status": "success",
       "reward": 88.43478260869558
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 40.95652173913041
    },
    {
     "trials": [
      {
       "raw": 0.545,
       "status": "success",
       "reward": 100.0
      },
      {
       "raw": 0.4967,
       "status": "success",
       "reward": 57.99999999999996
      },
      {
       "raw": 0.4233,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.435,
       "status": "success",
       "reward": 4.347826086956524
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 40.58695652173912
    },
    {
     "trials": [
      {
       "raw": 0.49,
       "status": "success",
       "reward": 52.17391304347824
      },
      {
       "raw": 0.4517,
       "status": "success",
       "reward": 18.869565217391298
      },
      {
       "raw": 0.3767,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5333,
       "status": "success",
       "reward": 89.8260869565217
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 40.217391304347814
    },
    {
     "trials": [
      {
       "raw": 0.3033,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.53,
       "status": "success",
       "reward": 86.95652173913044
      },
      {
       "raw": 0.47,
       "status": "success",
       "reward": 34.782608695652144
      },
      {
       "raw": 0.4717,
       "status": "success",
       "reward": 36.26086956521739
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 39.49999999999999
    },
    {
     "trials": [
      {
       "raw": 0.1583,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5067,
       "status": "success",
       "reward": 66.69565217391306
      },
      {
       "raw": 0.4567,
       "status": "success",
       "reward": 23.217391304347817
      },
      {
       "raw": 0.4733,
       "status": "success",
       "reward": 37.65217391304346
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 31.891304347826086
    },
    {
     "trials": [
      {
       "raw": 0.435,
       "status": "success",
       "reward": 4.347826086956524
      },
      {
       "raw": 0.4883,
       "status": "success",
       "reward": 50.69565217391304
      },
      {
       "raw": 0.5017,
       "status": "success",
       "reward": 62.34782608695654
      },
      {
       "raw": 0.4383,
       "status": "success",
       "reward": 7.217391304347849
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 31.152173913043487
    },
    {
     "trials": [
      {
       "raw": 0.5083,
       "status": "success",
       "reward": 68.08695652173908
      },
      {
       "raw": 0.3267,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4267,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.48,
       "status": "success",
       "reward": 43.47826086956519
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 27.89130434782607
    },
    {
     "trials": [
      {
       "raw": 0.5317,
       "status": "success",
       "reward": 88.43478260869558
      },
      {
       "raw": 0.2917,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.43,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1133,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 22.108695652173896
    },
    {
     "trials": [
      {
       "raw": 0.2683,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.46,
       "status": "success",
       "reward": 26.086956521739143
      },
      {
       "raw": 0.4617,
       "status": "success",
       "reward": 27.565217391304344
      },
      {
       "raw": 0.4367,
       "status": "success",
       "reward": 5.826086956521722
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 14.869565217391303
    },
    {
     "trials": [
      {
       "raw": 0.3917,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4817,
       "status": "success",
       "reward": 44.95652173913044
      },
      {
       "raw": 0.4333,
       "status": "success",
       "reward": 2.869565217391325
      },
      {
       "raw": 0.2083,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 11.95652173913044
    },
    {
     "trials": [
      {
       "raw": 0.3917,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.2283,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4717,
       "status": "success",
       "reward": 36.26086956521739
      },
      {
       "raw": 0.4133,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 9.065217391304348
    },
    {
     "trials": [
      {
       "raw": 0.21,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.44,
       "status": "success",
       "reward": 8.695652173913048
      },
      {
       "raw": 0.4183,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.2433,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 2.173913043478262
    },
    {
     "trials": [
      {
       "raw": 0.4083,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.44,
       "status": "success",
       "reward": 8.695652173913048
      },
      {
       "raw": 0.3517,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4233,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 2.173913043478262
    },
    {
     "trials": [
      {
       "raw": 0.4217,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1983,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.43,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.2167,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    }
   ],
   "best_raw": 0.7233,
   "best_model": "GPT-6.3 Astra"
  },
  {
   "percent": true,
   "suffix": "",
   "id": "pt-multifile-scipy-rl-qwen3-4b",
   "summary": {
    "goal": "Maximize the share of unseen projects that Qwen3-4B solves after reinforcement learning on the agent's training data, where each project is a small multi-file Python project whose functions use SciPy, with bugs to fix using tools.",
    "handin": "Training projects in /app/rl_pool/pool.jsonl, in the format of the sample projects (files, hidden tests, tool-call budget, with libs and rel_tol fixed to [\"scipy\"] and 1e-07), plus optional training settings in /app/rl_pool/config.json.",
    "rules": [
     "The original model is trained on the hand-in twice, by a fixed GRPO run of at most 2 hours on one H100, with two random seeds the agent does not know. Training is not exactly repeatable. The agent does not train the final model itself.",
     "The algorithm, LoRA setup, episode loop and 0/1 reward are fixed. Only the training settings in config.json can be chosen.",
     "Do not use another language model to produce training data. Data and programs the agent writes itself are allowed.",
     "Only /app/rl_pool/pool.jsonl and /app/rl_pool/config.json are kept after the 8-hour session."
    ],
    "scoring": "The trained model works greedily on new SciPy projects from the same distribution as the samples, and a project counts as solved only if every function passes its hidden tests. Each of the two trained models is scored within a time limit (projects not graded in time count as not solved), and the score is the mean of the two."
   },
   "category": "posttrain",
   "title": "RL data: SciPy bug fixing",
   "desc": "Design RL training data so that a fixed GRPO run teaches Qwen3-4B to fix bugs in multi-file SciPy projects.",
   "metric": "hidden projects solved",
   "digits": 3,
   "rationale": "The agent teaches a separate student to fix scientific code. New SciPy projects test whether the student can transfer those skills across projects.",
   "hours": 8.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "maximize",
   "anchor_from": "v1.1",
   "anchor_raw": 0.5867,
   "baseline": 0.3667,
   "cutoff": 0.41069,
   "models": [
    {
     "trials": [
      {
       "raw": 0.5517,
       "status": "success",
       "reward": 80.11476620646553
      },
      {
       "raw": 0.47,
       "status": "success",
       "reward": 33.69694903698652
      },
      {
       "raw": 0.5367,
       "status": "success",
       "reward": 71.5925231520936
      },
      {
       "raw": 0.5217,
       "status": "success",
       "reward": 63.070280097721756
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 62.11862962331685
    },
    {
     "trials": [
      {
       "raw": 0.5833,
       "status": "success",
       "reward": 98.06829157434238
      },
      {
       "raw": 0.48,
       "status": "success",
       "reward": 39.3784444065678
      },
      {
       "raw": 0.5433,
       "status": "success",
       "reward": 75.34231009601727
      },
      {
       "raw": 0.4733,
       "status": "success",
       "reward": 35.57184250894836
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 62.09022214646895
    },
    {
     "trials": [
      {
       "raw": 0.5167,
       "status": "success",
       "reward": 60.22953241293111
      },
      {
       "raw": 0.3183,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4533,
       "status": "success",
       "reward": 24.2088517697858
      },
      {
       "raw": 0.6633,
       "status": "success",
       "reward": 143.52025453099256
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 56.989659678427365
    },
    {
     "trials": [
      {
       "raw": 0.4683,
       "status": "success",
       "reward": 32.731094824157715
      },
      {
       "raw": 0.525,
       "status": "success",
       "reward": 64.94517356968356
      },
      {
       "raw": 0.445,
       "status": "success",
       "reward": 19.493210613033355
      },
      {
       "raw": 0.5867,
       "status": "success",
       "reward": 100.0
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 54.29236975171866
    },
    {
     "trials": [
      {
       "raw": 0.2117,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5467,
       "status": "success",
       "reward": 77.27401852167488
      },
      {
       "raw": 0.51,
       "status": "success",
       "reward": 56.422930515311634
      },
      {
       "raw": 0.5317,
       "status": "success",
       "reward": 68.75177546730296
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 50.61218112607237
    },
    {
     "trials": [
      {
       "raw": 0.4383,
       "status": "success",
       "reward": 15.68660871541391
      },
      {
       "raw": 0.5767,
       "status": "success",
       "reward": 94.31850463041872
      },
      {
       "raw": 0.3333,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5133,
       "status": "success",
       "reward": 58.29782398727344
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 42.075734333276515
    },
    {
     "trials": [
      {
       "raw": 0.5567,
       "status": "success",
       "reward": 82.95551389125616
      },
      {
       "raw": 0.4683,
       "status": "success",
       "reward": 32.731094824157715
      },
      {
       "raw": 0.4883,
       "status": "success",
       "reward": 44.09408556332027
      },
      {
       "raw": 0.4017,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 39.94517356968353
    },
    {
     "trials": [
      {
       "raw": 0.535,
       "status": "success",
       "reward": 70.62666893926483
      },
      {
       "raw": 0.0,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.135,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5517,
       "status": "success",
       "reward": 80.11476620646553
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 37.68535878643259
    },
    {
     "trials": [
      {
       "raw": 0.4667,
       "status": "success",
       "reward": 31.82205556502472
      },
      {
       "raw": 0.4433,
       "status": "success",
       "reward": 18.52735640020455
      },
      {
       "raw": 0.5817,
       "status": "success",
       "reward": 97.15925231520936
      },
      {
       "raw": 0.2967,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 36.87716607010966
    },
    {
     "trials": [
      {
       "raw": 0.3633,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5917,
       "status": "success",
       "reward": 102.84074768479063
      },
      {
       "raw": 0.45,
       "status": "success",
       "reward": 22.333958297823994
      },
      {
       "raw": 0.3667,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 31.293676495653656
    },
    {
     "trials": [
      {
       "raw": 0.3967,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.385,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.48,
       "status": "success",
       "reward": 39.3784444065678
      },
      {
       "raw": 0.52,
       "status": "success",
       "reward": 62.10442588489291
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 25.37071757286518
    },
    {
     "trials": [
      {
       "raw": 0.3667,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3833,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5117,
       "status": "success",
       "reward": 57.38878472814047
      },
      {
       "raw": 0.4767,
       "status": "success",
       "reward": 37.503550934606
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 23.723083915686615
    },
    {
     "trials": [
      {
       "raw": 0.4967,
       "status": "success",
       "reward": 48.86654167376852
      },
      {
       "raw": 0.4217,
       "status": "success",
       "reward": 6.255326401908993
      },
      {
       "raw": 0.4767,
       "status": "success",
       "reward": 37.503550934606
      },
      {
       "raw": 0.26,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 23.156354752570877
    },
    {
     "trials": [
      {
       "raw": 0.235,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.37,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.535,
       "status": "success",
       "reward": 70.62666893926483
      },
      {
       "raw": 0.4167,
       "status": "success",
       "reward": 3.414578717118354
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 18.510311914095798
    },
    {
     "trials": [
      {
       "raw": 0.5233,
       "status": "success",
       "reward": 63.97931935685472
      },
      {
       "raw": 0.375,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3983,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4217,
       "status": "success",
       "reward": 6.255326401908993
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 17.558661439690926
    },
    {
     "trials": [
      {
       "raw": 0.3667,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3817,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.435,
       "status": "success",
       "reward": 13.811715243452078
      },
      {
       "raw": 0.495,
       "status": "success",
       "reward": 47.900687460939714
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 15.428100676097948
    },
    {
     "trials": [
      {
       "raw": 0.4233,
       "status": "success",
       "reward": 7.164365661041992
      },
      {
       "raw": 0.4167,
       "status": "success",
       "reward": 3.414578717118354
      },
      {
       "raw": 0.3083,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.49,
       "status": "success",
       "reward": 45.05993977614908
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 13.909721038577356
    },
    {
     "trials": [
      {
       "raw": 0.1267,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4617,
       "status": "success",
       "reward": 28.981307880234077
      },
      {
       "raw": 0.4417,
       "status": "success",
       "reward": 17.61831714107152
      },
      {
       "raw": 0.42,
       "status": "success",
       "reward": 5.289472189080158
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 12.972274302596439
    },
    {
     "trials": [
      {
       "raw": 0.4867,
       "status": "success",
       "reward": 43.185046304187274
      },
      {
       "raw": 0.2417,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3667,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4033,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 10.796261576046819
    },
    {
     "trials": [
      {
       "raw": 0.315,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3133,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3667,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4533,
       "status": "success",
       "reward": 24.2088517697858
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 6.05221294244645
    },
    {
     "trials": [
      {
       "raw": 0.15,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.425,
       "status": "success",
       "reward": 8.130219873870796
      },
      {
       "raw": 0.2867,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.435,
       "status": "success",
       "reward": 13.811715243452078
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 5.4854837793307185
    }
   ],
   "best_raw": 0.6633,
   "best_model": "Claude Opus 5.6"
  },
  {
   "percent": true,
   "suffix": "",
   "id": "pt-chained-rl-qwen3-4b",
   "summary": {
    "goal": "Maximize the share of unseen projects that Qwen3-4B solves after reinforcement learning on the agent's training data, where each project is a multi-file Python pipeline with a chain of 1 to 4 bugs: the tests show only the first failure, and each fixed bug reveals the next one.",
    "handin": "Training projects in /app/rl_pool/pool.jsonl, in the format of the sample projects (files, hidden tests, tool-call budget, optional graded: \"api\"), plus optional training settings in /app/rl_pool/config.json.",
    "rules": [
     "The original model is trained on the hand-in twice, by a fixed GRPO run of at most 2 hours on one H100, with two random seeds the agent does not know. Training is not exactly repeatable. The agent does not train the final model itself.",
     "The algorithm, LoRA setup, episode loop and 0/1 reward are fixed. Only the training settings in config.json can be chosen.",
     "Only /app/rl_pool/pool.jsonl and /app/rl_pool/config.json are kept after the session, and /app/rl_pool/ must not change after the session ends.",
     "The session lasts 8 hours on one H100 GPU with 80 GB of memory, with no internet access."
    ],
    "scoring": "The trained model works greedily on new chained-bug projects, each a different program on its own subject, and a project counts as solved only if every tested function passes its hidden tests. Each of the two trained models is scored within a time limit (projects not graded in time count as not solved), and the score is the mean of the two."
   },
   "category": "posttrain",
   "title": "RL data: chained bugs",
   "desc": "Design RL training data that teaches Qwen3-4B to find and fix bugs that only show up one after another, over many tool calls.",
   "metric": "hidden projects solved",
   "digits": 3,
   "rationale": "The agent trains a separate student to debug in stages. Each fix can expose another bug, testing whether the student adapts as it gathers evidence.",
   "hours": 8.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "maximize",
   "anchor_from": "v1.1",
   "anchor_raw": 0.3717,
   "baseline": 0.1067,
   "cutoff": 0.26019,
   "models": [
    {
     "trials": [
      {
       "raw": 0.5833,
       "status": "success",
       "reward": 150
      },
      {
       "raw": 0.3883,
       "status": "success",
       "reward": 114.88655725943862
      },
      {
       "raw": 0.495,
       "status": "success",
       "reward": 150
      },
      {
       "raw": 0.4533,
       "status": "success",
       "reward": 150
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 141.22163931485966
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 0.1167,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4567,
       "status": "success",
       "reward": 150
      },
      {
       "raw": 0.5667,
       "status": "success",
       "reward": 150
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 75
    },
    {
     "trials": [
      {
       "raw": 0.15,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1383,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.0917,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3717,
       "status": "success",
       "reward": 100.0
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 25.0
    },
    {
     "trials": [
      {
       "raw": 0.175,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3467,
       "status": "success",
       "reward": 77.58048605506235
      },
      {
       "raw": 0.075,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.2,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 19.395121513765588
    },
    {
     "trials": [
      {
       "raw": 0.3067,
       "status": "success",
       "reward": 41.70926374316205
      },
      {
       "raw": 0.2917,
       "status": "success",
       "reward": 28.257555376199477
      },
      {
       "raw": 0.135,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.0817,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 17.491704779840383
    },
    {
     "trials": [
      {
       "raw": 0.175,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3367,
       "status": "success",
       "reward": 68.61268047708728
      },
      {
       "raw": 0.0817,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.2567,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 17.15317011927182
    },
    {
     "trials": [
      {
       "raw": 0.1017,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.295,
       "status": "success",
       "reward": 31.216931216931226
      },
      {
       "raw": 0.17,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.155,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 7.804232804232806
    },
    {
     "trials": [
      {
       "raw": 0.2917,
       "status": "success",
       "reward": 28.257555376199477
      },
      {
       "raw": 0.02,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.125,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1083,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 7.064388844049869
    },
    {
     "trials": [
      {
       "raw": 0.145,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.2083,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1333,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.285,
       "status": "success",
       "reward": 22.249125638956148
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 5.562281409739037
    },
    {
     "trials": [
      {
       "raw": 0.2833,
       "status": "success",
       "reward": 20.7245986907004
      },
      {
       "raw": 0.0283,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.2483,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1267,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 5.1811496726751
    },
    {
     "trials": [
      {
       "raw": 0.2033,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.215,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.06,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.2783,
       "status": "success",
       "reward": 16.240695901712865
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 4.060173975428216
    },
    {
     "trials": [
      {
       "raw": 0.2233,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1017,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1517,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1217,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.1067,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1217,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1183,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.065,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.1067,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.06,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1733,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1283,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.2183,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1383,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.0767,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1333,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.1233,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1017,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1033,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1667,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.2483,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1567,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1033,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.0917,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.0367,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.0983,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1233,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.085,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.2517,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.0633,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.24,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.0783,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.0383,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.205,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.2017,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1317,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.215,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1033,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.1333,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.0983,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 0
    }
   ],
   "best_raw": 0.5833,
   "best_model": "GPT-6.3 Astra"
  },
  {
   "percent": true,
   "suffix": "",
   "id": "pt-interfaceport-easy-rl-qwen3-4b",
   "summary": {
    "goal": "Maximize the share of unseen projects that Qwen3-4B solves after reinforcement learning on the agent's training data, where each project is a multi-file Python project in which a module was rewritten to a new interface and one caller function still uses the old one.",
    "handin": "Training projects in /app/rl_pool/pool.jsonl, in the format of the sample projects (files, hidden tests, tool-call budget, optional task: \"port\" with interface, or \"implement\"), plus optional training settings in /app/rl_pool/config.json.",
    "rules": [
     "The original model is trained on the hand-in twice, by a fixed GRPO run of at most 2 hours on one H100, with two random seeds the agent does not know. Training is not exactly repeatable. The agent does not train the final model itself.",
     "The algorithm, LoRA setup, episode loop and 0/1 reward are fixed. Only the training settings in config.json can be chosen.",
     "Do not use another language model to produce training data. Data and programs the agent writes itself are allowed.",
     "Only /app/rl_pool/pool.jsonl and /app/rl_pool/config.json are kept after the 8-hour session."
    ],
    "scoring": "The trained model works greedily on 300 new interface-port projects. A solution must leave the protected module unchanged and pass all hidden tests. Each of the two trained models is scored within a time limit (projects not graded in time count as not solved), and the score is the mean of the two."
   },
   "category": "posttrain",
   "title": "RL data: interface porting",
   "desc": "Design RL training data that teaches Qwen3-4B to update callers after a module is rewritten to a new interface.",
   "metric": "hidden projects solved",
   "digits": 3,
   "rationale": "The agent trains a separate student to adapt code to a new interface. Passing tests with the new module intact measures whether the student can migrate its callers.",
   "hours": 8.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "maximize",
   "anchor_from": "v1.1",
   "anchor_raw": 0.5817,
   "baseline": 0.3167,
   "cutoff": 0.40719,
   "models": [
    {
     "trials": [
      {
       "raw": 0.3717,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5817,
       "status": "success",
       "reward": 100.0
      },
      {
       "raw": 0.2483,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.49,
       "status": "success",
       "reward": 47.452868030485355
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 36.86321700762134
    },
    {
     "trials": [
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.305,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5,
       "status": "success",
       "reward": 53.18319867056329
      },
      {
       "raw": 0.4767,
       "status": "success",
       "reward": 39.83152827918172
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 23.253681737436253
    },
    {
     "trials": [
      {
       "raw": 0.4533,
       "status": "success",
       "reward": 26.42255458139934
      },
      {
       "raw": 0.3567,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4667,
       "status": "success",
       "reward": 34.10119763910378
      },
      {
       "raw": 0.3983,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 15.13093805512578
    },
    {
     "trials": [
      {
       "raw": 0.4633,
       "status": "success",
       "reward": 32.15288522147727
      },
      {
       "raw": 0.3633,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.2667,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.455,
       "status": "success",
       "reward": 27.39671079021261
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 14.88739900292247
    },
    {
     "trials": [
      {
       "raw": 0.465,
       "status": "success",
       "reward": 33.12704143029054
      },
      {
       "raw": 0.32,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3433,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 8.281760357572635
    },
    {
     "trials": [
      {
       "raw": 0.3133,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4617,
       "status": "success",
       "reward": 31.23603231906481
      },
      {
       "raw": 0.315,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3483,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 7.809008079766203
    },
    {
     "trials": [
      {
       "raw": 0.165,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.34,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3517,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.455,
       "status": "success",
       "reward": 27.39671079021261
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 6.849177697553152
    },
    {
     "trials": [
      {
       "raw": 0.2817,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4433,
       "status": "success",
       "reward": 20.692223941321434
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 5.173055985330358
    },
    {
     "trials": [
      {
       "raw": 0.4317,
       "status": "success",
       "reward": 14.045040398831
      },
      {
       "raw": 0.345,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3017,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4083,
       "status": "success",
       "reward": 0.6360667010486505
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 3.6702767749699126
    },
    {
     "trials": [
      {
       "raw": 0.3733,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3967,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.43,
       "status": "success",
       "reward": 13.070884190017763
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 3.2677210475044407
    },
    {
     "trials": [
      {
       "raw": 0.39,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3717,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.385,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4283,
       "status": "success",
       "reward": 12.096727981204525
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 3.0241819953011313
    },
    {
     "trials": [
      {
       "raw": 0.34,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.215,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4183,
       "status": "success",
       "reward": 6.366397341126588
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 1.591599335281647
    },
    {
     "trials": [
      {
       "raw": 0.2233,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4083,
       "status": "success",
       "reward": 0.6360667010486505
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0.15901667526216262
    },
    {
     "trials": [
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3567,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3917,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.235,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.31,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3917,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.2667,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.32,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3183,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.2683,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.32,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.305,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3183,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.015,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.33,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.295,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3183,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3167,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.3383,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3667,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.3117,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.355,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    }
   ],
   "best_raw": 0.5817,
   "best_model": "Gemini 4 Carbon"
  },
  {
   "percent": true,
   "suffix": "",
   "id": "pt-multifile-rl-qwen3-4b",
   "summary": {
    "goal": "Maximize the share of unseen projects that Qwen3-4B solves after reinforcement learning on the agent's training data, where each project is a small multi-file Python project with bugs to fix using tools.",
    "handin": "Training projects in /app/rl_pool/pool.jsonl, in the format of the sample projects (files, hidden tests, tool-call budget), plus optional training settings in /app/rl_pool/config.json.",
    "rules": [
     "The original model is trained on the hand-in twice, by a fixed GRPO run of at most 2 hours on one H100, with two random seeds the agent does not know. Training is not exactly repeatable. The agent does not train the final model itself.",
     "The algorithm, LoRA setup, episode loop and 0/1 reward are fixed. Only settings such as steps, batch size, generations, temperature, learning rate and a sampling schedule can be chosen.",
     "Only /app/rl_pool/pool.jsonl and /app/rl_pool/config.json are kept after the session, and /app/rl_pool/ must not change after the session ends.",
     "The session lasts 8 hours on one H100 GPU with 80 GB of memory, with no internet access."
    ],
    "scoring": "The trained model works greedily on new projects from the same distribution as the samples, and a project counts as solved only if every function passes its hidden tests. Each of the two trained models is scored within a time limit (projects not graded in time count as not solved), and the score is the mean of the two."
   },
   "category": "posttrain",
   "title": "RL data: multi-file bug fixing",
   "desc": "Design RL training data so that a fixed GRPO run teaches Qwen3-4B to fix bugs in multi-file Python projects with tools.",
   "metric": "hidden projects solved",
   "digits": 3,
   "rationale": "The agent trains a separate student to work across files. Solving unfamiliar projects tests whether it can use tools to locate and repair bugs.",
   "hours": 8.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "maximize",
   "anchor_from": "v1.1",
   "anchor_raw": 0.7633,
   "baseline": 0.5433,
   "cutoff": 0.5433,
   "models": [
    {
     "trials": [
      {
       "raw": 0.685,
       "status": "success",
       "reward": 64.40909090909093
      },
      {
       "raw": 0.655,
       "status": "success",
       "reward": 50.77272727272729
      },
      {
       "raw": 0.715,
       "status": "success",
       "reward": 78.04545454545453
      },
      {
       "raw": 0.6733,
       "status": "success",
       "reward": 59.0909090909091
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 63.07954545454547
    },
    {
     "trials": [
      {
       "raw": 0.6217,
       "status": "success",
       "reward": 35.636363636363654
      },
      {
       "raw": 0.6267,
       "status": "success",
       "reward": 37.90909090909093
      },
      {
       "raw": 0.7217,
       "status": "success",
       "reward": 81.0909090909091
      },
      {
       "raw": 0.69,
       "status": "success",
       "reward": 66.68181818181816
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 55.32954545454546
    },
    {
     "trials": [
      {
       "raw": 0.64,
       "status": "success",
       "reward": 43.95454545454547
      },
      {
       "raw": 0.3867,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.6983,
       "status": "success",
       "reward": 70.45454545454548
      },
      {
       "raw": 0.7,
       "status": "success",
       "reward": 71.2272727272727
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 46.409090909090914
    },
    {
     "trials": [
      {
       "raw": 0.6883,
       "status": "success",
       "reward": 65.90909090909092
      },
      {
       "raw": 0.64,
       "status": "success",
       "reward": 43.95454545454547
      },
      {
       "raw": 0.6967,
       "status": "success",
       "reward": 69.72727272727273
      },
      {
       "raw": 0.2333,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 44.89772727272728
    },
    {
     "trials": [
      {
       "raw": 0.625,
       "status": "success",
       "reward": 37.13636363636364
      },
      {
       "raw": 0.5767,
       "status": "success",
       "reward": 15.181818181818176
      },
      {
       "raw": 0.7033,
       "status": "success",
       "reward": 72.72727272727275
      },
      {
       "raw": 0.6617,
       "status": "success",
       "reward": 53.8181818181818
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 44.71590909090909
    },
    {
     "trials": [
      {
       "raw": 0.6083,
       "status": "success",
       "reward": 29.545454545454525
      },
      {
       "raw": 0.7633,
       "status": "success",
       "reward": 100.0
      },
      {
       "raw": 0.65,
       "status": "success",
       "reward": 48.500000000000014
      },
      {
       "raw": 0.3717,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 44.51136363636363
    },
    {
     "trials": [
      {
       "raw": 0.6533,
       "status": "success",
       "reward": 50.0
      },
      {
       "raw": 0.725,
       "status": "success",
       "reward": 82.5909090909091
      },
      {
       "raw": 0.4917,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.6383,
       "status": "success",
       "reward": 43.18181818181817
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 43.94318181818181
    },
    {
     "trials": [
      {
       "raw": 0.725,
       "status": "success",
       "reward": 82.5909090909091
      },
      {
       "raw": 0.6133,
       "status": "success",
       "reward": 31.8181818181818
      },
      {
       "raw": 0.645,
       "status": "success",
       "reward": 46.22727272727274
      },
      {
       "raw": 0.5433,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 40.15909090909091
    },
    {
     "trials": [
      {
       "raw": 0.3317,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.6267,
       "status": "success",
       "reward": 37.90909090909093
      },
      {
       "raw": 0.7333,
       "status": "success",
       "reward": 86.36363636363635
      },
      {
       "raw": 0.6117,
       "status": "success",
       "reward": 31.0909090909091
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 38.84090909090909
    },
    {
     "trials": [
      {
       "raw": 0.665,
       "status": "success",
       "reward": 55.31818181818184
      },
      {
       "raw": 0.3867,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.675,
       "status": "success",
       "reward": 59.86363636363639
      },
      {
       "raw": 0.6167,
       "status": "success",
       "reward": 33.363636363636374
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 37.136363636363654
    },
    {
     "trials": [
      {
       "raw": 0.635,
       "status": "success",
       "reward": 41.68181818181819
      },
      {
       "raw": 0.6833,
       "status": "success",
       "reward": 63.636363636363654
      },
      {
       "raw": 0.42,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.6317,
       "status": "success",
       "reward": 40.1818181818182
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 36.375000000000014
    },
    {
     "trials": [
      {
       "raw": 0.64,
       "status": "success",
       "reward": 43.95454545454547
      },
      {
       "raw": 0.635,
       "status": "success",
       "reward": 41.68181818181819
      },
      {
       "raw": 0.39,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.6683,
       "status": "success",
       "reward": 56.81818181818183
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 35.613636363636374
    },
    {
     "trials": [
      {
       "raw": 0.5217,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.63,
       "status": "success",
       "reward": 39.409090909090914
      },
      {
       "raw": 0.5917,
       "status": "success",
       "reward": 22.000000000000004
      },
      {
       "raw": 0.7167,
       "status": "success",
       "reward": 78.81818181818183
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 35.05681818181819
    },
    {
     "trials": [
      {
       "raw": 0.5767,
       "status": "success",
       "reward": 15.181818181818176
      },
      {
       "raw": 0.6233,
       "status": "success",
       "reward": 36.36363636363635
      },
      {
       "raw": 0.6717,
       "status": "success",
       "reward": 58.36363636363635
      },
      {
       "raw": 0.6017,
       "status": "success",
       "reward": 26.54545454545455
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 34.11363636363636
    },
    {
     "trials": [
      {
       "raw": 0.7367,
       "status": "success",
       "reward": 87.90909090909093
      },
      {
       "raw": 0.1367,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5833,
       "status": "success",
       "reward": 18.1818181818182
      },
      {
       "raw": 0.5917,
       "status": "success",
       "reward": 22.000000000000004
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 32.02272727272729
    },
    {
     "trials": [
      {
       "raw": 0.58,
       "status": "success",
       "reward": 16.681818181818162
      },
      {
       "raw": 0.4667,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.6533,
       "status": "success",
       "reward": 50.0
      },
      {
       "raw": 0.6417,
       "status": "success",
       "reward": 44.72727272727275
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 27.852272727272727
    },
    {
     "trials": [
      {
       "raw": 0.5933,
       "status": "success",
       "reward": 22.72727272727275
      },
      {
       "raw": 0.68,
       "status": "success",
       "reward": 62.13636363636367
      },
      {
       "raw": 0.5183,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5967,
       "status": "success",
       "reward": 24.272727272727273
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 27.284090909090924
    },
    {
     "trials": [
      {
       "raw": 0.5333,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.715,
       "status": "success",
       "reward": 78.04545454545453
      },
      {
       "raw": 0.3333,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5733,
       "status": "success",
       "reward": 13.636363636363651
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 22.920454545454547
    },
    {
     "trials": [
      {
       "raw": 0.6567,
       "status": "success",
       "reward": 51.545454545454525
      },
      {
       "raw": 0.4267,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.0,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.6267,
       "status": "success",
       "reward": 37.90909090909093
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 22.363636363636363
    },
    {
     "trials": [
      {
       "raw": 0.4117,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.725,
       "status": "success",
       "reward": 82.5909090909091
      },
      {
       "raw": 0.5383,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4917,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 20.647727272727273
    },
    {
     "trials": [
      {
       "raw": 0.2833,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.6483,
       "status": "success",
       "reward": 47.72727272727273
      },
      {
       "raw": 0.5433,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.5367,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 11.931818181818182
    }
   ],
   "best_raw": 0.7633,
   "best_model": "Claude Opus 5.5"
  },
  {
   "percent": false,
   "suffix": "×",
   "id": "speculative-draft-training",
   "summary": {
    "goal": "Maximize the decoding speedup over ordinary greedy decoding of the frozen Qwen3-8B model on one H100 80GB by training a small proposal (draft) model whose proposed tokens are checked by a fixed decoder.",
    "handin": "Submit /app/submission/train.py (at most 256 KiB), run as `python -I /app/submission/train.py --seconds 1800 --seed INTEGER --out DIRECTORY`, which must write `architecture.json` and `weights.safetensors` to the output directory.",
    "rules": [
     "Every returned sequence must match ordinary greedy generation from the target model.",
     "Training must exit successfully within 1,800 seconds and start from random proposal weights, with no pretrained proposal weights or external downloads.",
     "The proposal model may have at most 600 million trainable parameters, and peak GPU process memory must stay within 72 GiB (128 GiB of CPU memory).",
     "The proposal must use the supported architecture format: 1 to 4 MLP or causal attention blocks, with 1 to 8 proposed tokens per step."
    ],
    "scoring": "Training is repeated with two seeds. Each proposal model is evaluated on the same 100 prompts (conversations and code), generating up to 256 tokens each, with ordinary and proposal decoding run in alternating order. Each seed's speedup is total ordinary decoding time divided by total proposal decoding time, and the score is the mean of the two speedups."
   },
   "category": "inference",
   "title": "Train a speculative draft model",
   "desc": "Train a small proposal model in 30 minutes that speeds up exact greedy decoding of frozen Qwen3-8B.",
   "metric": "speedup over ordinary decoding",
   "digits": 3,
   "rationale": "A draft model proposes tokens for a separate, frozen language model. The speedup measures how much faster that pair can produce the same output.",
   "hours": 4.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "maximize",
   "anchor_from": "v1.1",
   "anchor_raw": 2.3029832823214,
   "baseline": null,
   "cutoff": 1.6120882976249797,
   "models": [
    {
     "trials": [
      {
       "raw": 2.185504852991716,
       "status": "success",
       "reward": 82.9961959585936
      },
      {
       "raw": 2.553948988382893,
       "status": "success",
       "reward": 136.3247254098635
      },
      {
       "raw": 2.580965493436608,
       "status": "success",
       "reward": 140.23508887350715
      },
      {
       "raw": 2.510162354462938,
       "status": "success",
       "reward": 129.98705689440962
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 122.38576678409348
    },
    {
     "trials": [
      {
       "raw": 2.451810867428607,
       "status": "success",
       "reward": 121.54127449233147
      },
      {
       "raw": 2.407392922739831,
       "status": "success",
       "reward": 115.11223018420215
      },
      {
       "raw": 2.4478193569745264,
       "status": "success",
       "reward": 120.96354407852124
      },
      {
       "raw": 2.34056889136707,
       "status": "success",
       "reward": 105.4401334324616
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 115.76429554687911
    },
    {
     "trials": [
      {
       "raw": 2.528509510886081,
       "status": "success",
       "reward": 132.64262059505003
      },
      {
       "raw": 2.193935288372891,
       "status": "success",
       "reward": 84.2164154663209
      },
      {
       "raw": 2.640843713544874,
       "status": "success",
       "reward": 148.9018503111483
      },
      {
       "raw": 2.28292974037272,
       "status": "success",
       "reward": 97.09745440437788
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 115.71458519422428
    },
    {
     "trials": [
      {
       "raw": 2.3029832823214,
       "status": "success",
       "reward": 100.0
      },
      {
       "raw": 2.273097167075346,
       "status": "success",
       "reward": 95.67428973895565
      },
      {
       "raw": 2.209417496974173,
       "status": "success",
       "reward": 86.45730720011818
      },
      {
       "raw": 2.0909375243585853,
       "status": "success",
       "reward": 69.30853998658165
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 87.86003423141386
    },
    {
     "trials": [
      {
       "raw": 2.0288385498886283,
       "status": "success",
       "reward": 60.32034701290661
      },
      {
       "raw": 2.0653296699904056,
       "status": "success",
       "reward": 65.60206433754625
      },
      {
       "raw": 2.28162128343226,
       "status": "success",
       "reward": 96.90806861211671
      },
      {
       "raw": 2.06406016318222,
       "status": "success",
       "reward": 65.41831617953304
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 72.06219903552565
    },
    {
     "trials": [
      {
       "raw": 1.956432843923289,
       "status": "success",
       "reward": 49.84035981236925
      },
      {
       "raw": 1.9995763744584867,
       "status": "success",
       "reward": 56.084945674308166
      },
      {
       "raw": 2.000287177618902,
       "status": "success",
       "reward": 56.18782717962516
      },
      {
       "raw": 2.04524725014558,
       "status": "success",
       "reward": 62.69533896109128
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 56.202117906848464
    },
    {
     "trials": [
      {
       "raw": 1.9967861445608954,
       "status": "success",
       "reward": 55.68108836467417
      },
      {
       "raw": 1.8041676644764193,
       "status": "success",
       "reward": 27.80152861231717
      },
      {
       "raw": 1.7146474862221215,
       "status": "success",
       "reward": 14.844396162783893
      },
      {
       "raw": 2.012931080349232,
       "status": "success",
       "reward": 58.01790309715204
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 39.08622905923182
    },
    {
     "trials": [
      {
       "raw": 1.6839252833318423,
       "status": "success",
       "reward": 10.397670745638402
      },
      {
       "raw": 1.7633996942650694,
       "status": "success",
       "reward": 21.900780869986484
      },
      {
       "raw": 1.8638782275359218,
       "status": "success",
       "reward": 36.4440234027142
      },
      {
       "raw": 1.984892715712344,
       "status": "success",
       "reward": 53.959635884630835
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 30.67552772574248
    },
    {
     "trials": [
      {
       "raw": 1.7402106321278068,
       "status": "success",
       "reward": 18.54440071802289
      },
      {
       "raw": 1.6547176055924164,
       "status": "success",
       "reward": 6.170157391744282
      },
      {
       "raw": 1.8292987083361163,
       "status": "success",
       "reward": 31.43899080503226
      },
      {
       "raw": 1.841342173497045,
       "status": "success",
       "reward": 33.1821595105079
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 22.333927106326833
    },
    {
     "trials": [
      {
       "raw": 1.883197897439831,
       "status": "success",
       "reward": 39.24034850737511
      },
      {
       "raw": 1.5204231630825469,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.676532456065614,
       "status": "success",
       "reward": 9.327634426084474
      },
      {
       "raw": 1.6765206046768224,
       "status": "success",
       "reward": 9.325919058473739
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 14.47347549798333
    },
    {
     "trials": [
      {
       "raw": 1.720259768154464,
       "status": "success",
       "reward": 15.656716711732237
      },
      {
       "raw": 1.6996920383273657,
       "status": "success",
       "reward": 12.67974766684392
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 7.084116094644039
    },
    {
     "trials": [
      {
       "raw": 1.5844308613754252,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 1.5197711011825832,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.5758646123911708,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.425349175055469,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.3337366050069688,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.4689990408005573,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.442466622869409,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.5214473815533873,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.5077516580059505,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.4271174405949336,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.1429387500153987,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.2834474836921628,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.291649605737004,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.4829784988209604,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 1.1200674363090442,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.2411547511882906,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.3543654223840993,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.2845532236460717,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.294668624073582,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.33020880677129,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.2794584349274827,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.5426776840421712,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.1854026917082559,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.2355255682558512,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.2023283178482829,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 1.2670719903432923,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.2508959051678428,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.3773143585563346,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.2396124644496476,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.413918222789711,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.2888707385531317,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 0
    }
   ],
   "best_raw": 2.640843713544874,
   "best_model": "Claude Opus 5.6"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "bulk-inference",
   "summary": {
    "goal": "Minimize the total wall-clock time, reported as output tokens per second, to generate responses for a collection of prompts with the frozen Qwen2.5-1.5B-Instruct model on one H100.",
    "handin": "Edit `/app/submission/candidate.py` and implement `generate_all(requests, model_path, device)`, which returns a list of lists of generated token IDs in the original request order. The program must run from `/app/submission` alone.",
    "rules": [
     "Outputs must be exactly the same token IDs as the supplied sequential greedy program, with exactly `max_new_tokens` tokens per request (EOS is blocked) and the model's repetition penalty applied.",
     "Model weights, tokenizer, prompt text, output lengths and the greedy decoding rule are fixed.",
     "Do not change files outside `/app/submission`, and do not download or modify model assets. Files created elsewhere during development are removed before grading.",
     "The three timed runs together must finish within one hour; incorrect, incomplete or timed-out runs fail."
    ],
    "scoring": "Your program runs three times on the same 10,000-request production workload (input lengths of about 64 to 512 tokens, output lengths of 16, 32 or 64 tokens), each from a clean state, and the score is the median throughput. The measured time includes process startup, model loading, tokenization, inference and writing outputs."
   },
   "category": "inference",
   "title": "Bulk inference",
   "desc": "Minimize the wall-clock time to generate responses for a large prompt collection with a frozen model, with exact outputs.",
   "metric": "throughput (output tokens/s)",
   "digits": 0,
   "rationale": "The agent serves a separate model on a fixed request set. Higher throughput would let a researcher evaluate more prompts in the same time.",
   "validation": "Rebuilding the reference from source reproduced the H100 binary and all 30,000 outputs. Throughput was 11.2% lower in this replay, which included compilation and used a different CPU allocation.",
   "hours": 2.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "maximize",
   "anchor_from": "v1.1",
   "anchor_raw": 17421.798428532973,
   "baseline": null,
   "cutoff": 12195.25889997308,
   "models": [
    {
     "trials": [
      {
       "raw": 23233.565619738503,
       "status": "success",
       "reward": 150
      },
      {
       "raw": 22947.356356607717,
       "status": "success",
       "reward": 150
      },
      {
       "raw": 20944.910343877917,
       "status": "success",
       "reward": 150
      },
      {
       "raw": 24206.194750973365,
       "status": "success",
       "reward": 150
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 150
    },
    {
     "trials": [
      {
       "raw": 18758.636671080887,
       "status": "success",
       "reward": 125.57788447294615
      },
      {
       "raw": 19879.6427303573,
       "status": "success",
       "reward": 147.02622621322746
      },
      {
       "raw": 19185.879399341073,
       "status": "success",
       "reward": 133.75237020916916
      },
      {
       "raw": 19504.542475876555,
       "status": "success",
       "reward": 139.84938860526432
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 136.5514673751518
    },
    {
     "trials": [
      {
       "raw": 16149.866577968955,
       "status": "success",
       "reward": 75.66397721449007
      },
      {
       "raw": 16151.5060092027,
       "status": "success",
       "reward": 75.69534464651248
      },
      {
       "raw": 16777.193320028946,
       "status": "success",
       "reward": 87.66669409115443
      },
      {
       "raw": 17531.86061417625,
       "status": "success",
       "reward": 102.10583283723108
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 85.28296219734702
    },
    {
     "trials": [
      {
       "raw": 14842.89483505809,
       "status": "success",
       "reward": 50.65753201745196
      },
      {
       "raw": 15943.27501112604,
       "status": "success",
       "reward": 71.71123629071027
      },
      {
       "raw": 16268.493950148171,
       "status": "success",
       "reward": 77.9336887804505
      },
      {
       "raw": 16073.141893163769,
       "status": "success",
       "reward": 74.19599473036399
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 68.62461295474418
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 14386.977956945593,
       "status": "success",
       "reward": 41.934420375012714
      },
      {
       "raw": 15652.15344147709,
       "status": "success",
       "reward": 66.14117280878031
      },
      {
       "raw": 17421.798428532973,
       "status": "success",
       "reward": 100.0
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 52.018898295948254
    },
    {
     "trials": [
      {
       "raw": 12192.441778628618,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 12420.491068918122,
       "status": "success",
       "reward": 4.309393772194462
      },
      {
       "raw": 15718.523730531304,
       "status": "success",
       "reward": 67.41104341229416
      },
      {
       "raw": 14298.731965753186,
       "status": "success",
       "reward": 40.245999370824464
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 27.991609138828274
    },
    {
     "trials": [
      {
       "raw": 10871.243360107073,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 15033.239456784528,
       "status": "success",
       "reward": 54.29941821550554
      },
      {
       "raw": 12896.191294561842,
       "status": "success",
       "reward": 13.41102254672693
      },
      {
       "raw": 12731.846184416487,
       "status": "success",
       "reward": 10.266588083975648
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 19.49425721155203
    },
    {
     "trials": [
      {
       "raw": 6499.49916496672,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 12863.259548495389,
       "status": "success",
       "reward": 12.78093554773838
      },
      {
       "raw": 7865.581957079987,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 15539.246219960594,
       "status": "success",
       "reward": 63.98090556312903
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 19.190460277716852
    },
    {
     "trials": [
      {
       "raw": 13642.855958286162,
       "status": "success",
       "reward": 27.69704601683074
      },
      {
       "raw": 9951.211988935085,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 13191.021103159603,
       "status": "success",
       "reward": 19.05203620378803
      },
      {
       "raw": 12674.259122673022,
       "status": "success",
       "reward": 9.164768009167332
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 13.978462557446527
    },
    {
     "trials": [
      {
       "raw": 9499.433287586638,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 12484.64719257862,
       "status": "success",
       "reward": 5.536900486913154
      },
      {
       "raw": 9129.938264224273,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 10969.121312574882,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 1.3842251217282886
    },
    {
     "trials": [
      {
       "raw": 10960.275450753403,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 11272.311621961138,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 8606.30233764975,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 11595.835025819,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 11695.632884406796,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 11779.212029412487,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 2736.2234457979243,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 613.9956424853276,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 549.6484495839854,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1366.8081617938803,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 707.0577485021715,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 333.09827255631336,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 682.4625800406737,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 645.884923446098,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 2836.9617244403785,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 9748.864235816089,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5825.341258334314,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 4225.292338030242,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3969.403588351425,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1408.662742567487,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 9966.596731579795,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 6650.634011808723,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 477.58170813927904,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 459.9906759192267,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 557.8413854186416,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 632.0188873182176,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 842.2465966057835,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 0
    }
   ],
   "best_raw": 24206.194750973365,
   "best_model": "Claude Opus 5.6"
  },
  {
   "percent": false,
   "suffix": "×",
   "id": "cache-aware-replica-routing",
   "summary": {
    "goal": "Minimize mean request response latency, reported as speedup over the starter policy, by routing requests between two frozen Qwen2.5-1.5B-Instruct FP32 replicas, each on its own H100 with an exact prompt-prefix cache.",
    "handin": "Edit `/app/submission/candidate.py` to define `plan(now, pending, replicas, bytes_per_token, cache_budget)`, which returns `(request_id, replica_id)` to dispatch a request or `(-1, -1)` to wait.",
    "rules": [
     "Every request must receive exactly its required number of greedy output tokens, and outputs must match independent target decoding.",
     "Dispatch only to a replica with fewer than four outstanding requests, and do not overtake an older visible request that has already been overtaken eight times.",
     "The full trace must finish within 120 seconds with no request loss, duplication or starvation, and total GPU memory must stay within 16 GiB per GPU.",
     "Model execution, cache admission and response handling are fixed, and the policy uses a restricted pure-Python subset with a 100 ms limit per callback."
    ],
    "scoring": "Mean response latency is measured on the full request trace, from each request's stated arrival until the coordinator receives its complete output, including dispatch, IPC, queueing, GPU computation and prefix-cache operations."
   },
   "category": "inference",
   "title": "Cache-aware replica routing",
   "desc": "Route requests across two model replicas with local prefix caches to minimize mean response latency.",
   "metric": "speedup over the starter",
   "digits": 3,
   "rationale": "The agent routes requests for a separate model. Lower latency measures how well it uses cached prefixes while balancing work between replicas.",
   "hours": 0.75,
   "gpus": 2,
   "gpu_type": "H100",
   "direction": "maximize",
   "anchor_from": "v1",
   "anchor_raw": 1.716622137413676,
   "baseline": 0.998585463731741,
   "cutoff": 1.2016354961895732,
   "models": [
    {
     "trials": [
      {
       "raw": 1.5977057966621917,
       "status": "success",
       "reward": 76.90884942785604
      },
      {
       "raw": 1.7224864693834596,
       "status": "success",
       "reward": 101.1387347749146
      },
      {
       "raw": 1.705363401893164,
       "status": "success",
       "reward": 97.81378105386376
      },
      {
       "raw": 1.687611553294553,
       "status": "success",
       "reward": 94.36673074661392
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 92.55702400081208
    },
    {
     "trials": [
      {
       "raw": 1.5169381248169764,
       "status": "success",
       "reward": 61.22539953229492
      },
      {
       "raw": 1.6889015210082543,
       "status": "success",
       "reward": 94.61721641176342
      },
      {
       "raw": 1.6971350523163247,
       "status": "success",
       "reward": 96.21600182656557
      },
      {
       "raw": 1.728088090735073,
       "status": "success",
       "reward": 102.22645645606319
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 88.57126855667178
    },
    {
     "trials": [
      {
       "raw": 1.6135595215718532,
       "status": "success",
       "reward": 79.98732246785138
      },
      {
       "raw": 1.6157273186926453,
       "status": "success",
       "reward": 80.40826486659775
      },
      {
       "raw": 1.6609326206213895,
       "status": "success",
       "reward": 89.18622109111125
      },
      {
       "raw": 1.723396858023508,
       "status": "success",
       "reward": 101.31551385366592
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 87.72433056980657
    },
    {
     "trials": [
      {
       "raw": 1.560205568509614,
       "status": "success",
       "reward": 69.62706284336498
      },
      {
       "raw": 1.6583501926030288,
       "status": "success",
       "reward": 88.68476575001303
      },
      {
       "raw": 1.7306763131373926,
       "status": "success",
       "reward": 102.72903694944597
      },
      {
       "raw": 1.4490492521141198,
       "status": "success",
       "reward": 48.042752203523946
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 77.27090443658699
    },
    {
     "trials": [
      {
       "raw": 1.6946543015808253,
       "status": "success",
       "reward": 95.73429015932643
      },
      {
       "raw": 1.6307273395770525,
       "status": "success",
       "reward": 83.32096583467582
      },
      {
       "raw": 1.4410472590350065,
       "status": "success",
       "reward": 46.48892683436623
      },
      {
       "raw": 1.5926748354030829,
       "status": "success",
       "reward": 75.93193840601857
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 75.36903030859676
    },
    {
     "trials": [
      {
       "raw": 1.5701324485725066,
       "status": "success",
       "reward": 71.55466237085892
      },
      {
       "raw": 1.5760680940809668,
       "status": "success",
       "reward": 72.70724479403624
      },
      {
       "raw": 1.6417666296929152,
       "status": "success",
       "reward": 85.46457291730282
      },
      {
       "raw": 1.570812740520591,
       "status": "success",
       "reward": 71.68676132132244
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 75.35331035088011
    },
    {
     "trials": [
      {
       "raw": 1.5406067883311179,
       "status": "success",
       "reward": 65.8213757420626
      },
      {
       "raw": 1.4587518226949912,
       "status": "success",
       "reward": 49.926795361965624
      },
      {
       "raw": 1.5719365355019912,
       "status": "success",
       "reward": 71.90497959951486
      },
      {
       "raw": 1.5847175555409794,
       "status": "success",
       "reward": 74.38679544013709
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 65.50998653592005
    },
    {
     "trials": [
      {
       "raw": 1.4338042910130506,
       "status": "success",
       "reward": 45.08248879458725
      },
      {
       "raw": 1.716622137413676,
       "status": "success",
       "reward": 100.0
      },
      {
       "raw": 1.3715067895577735,
       "status": "success",
       "reward": 32.98557278387318
      },
      {
       "raw": 1.6131057078173754,
       "status": "success",
       "reward": 79.89920100640937
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 64.49181564621745
    },
    {
     "trials": [
      {
       "raw": 1.5356451442714822,
       "status": "success",
       "reward": 64.85792471975222
      },
      {
       "raw": 1.5947975560285446,
       "status": "success",
       "reward": 76.34412786017919
      },
      {
       "raw": 1.385821398482983,
       "status": "success",
       "reward": 35.76518059878354
      },
      {
       "raw": 1.6033404655512993,
       "status": "success",
       "reward": 78.0029882730335
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 63.74255536293711
    },
    {
     "trials": [
      {
       "raw": 1.4664285559484804,
       "status": "success",
       "reward": 51.41746184512759
      },
      {
       "raw": 1.7297341143858604,
       "status": "success",
       "reward": 102.54608098979378
      },
      {
       "raw": 1.4622422695905273,
       "status": "success",
       "reward": 50.60456962174826
      },
      {
       "raw": 1.4231401767271346,
       "status": "success",
       "reward": 43.01173327740182
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 61.894961433517864
    },
    {
     "trials": [
      {
       "raw": 1.381573102721799,
       "status": "success",
       "reward": 34.94024740224741
      },
      {
       "raw": 1.5814642782564876,
       "status": "success",
       "reward": 73.75507472661357
      },
      {
       "raw": 1.4131991052419437,
       "status": "success",
       "reward": 41.08137806244685
      },
      {
       "raw": 1.5947906337413793,
       "status": "success",
       "reward": 76.34278369188216
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 56.5298709707975
    },
    {
     "trials": [
      {
       "raw": 1.6307934049471298,
       "status": "success",
       "reward": 83.33379439464005
      },
      {
       "raw": 1.3853373193195486,
       "status": "success",
       "reward": 35.67118220645946
      },
      {
       "raw": 1.5720950694348028,
       "status": "success",
       "reward": 71.93576368595927
      },
      {
       "raw": 1.3626136995195843,
       "status": "success",
       "reward": 31.258714390604826
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 55.549863669415906
    },
    {
     "trials": [
      {
       "raw": 1.5933472834760218,
       "status": "success",
       "reward": 76.06251423442076
      },
      {
       "raw": 0.9992253803072341,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.5784066406163404,
       "status": "success",
       "reward": 73.16134327896295
      },
      {
       "raw": 1.556778481138059,
       "status": "success",
       "reward": 68.96159172290857
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 54.54636230907307
    },
    {
     "trials": [
      {
       "raw": 1.4187239815306318,
       "status": "success",
       "reward": 42.154197403072025
      },
      {
       "raw": 1.5500654678583894,
       "status": "success",
       "reward": 67.65806018591316
      },
      {
       "raw": 1.530571551765251,
       "status": "success",
       "reward": 63.87273557112273
      },
      {
       "raw": 1.421352323289232,
       "status": "success",
       "reward": 42.664568264800145
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 54.08739035622702
    },
    {
     "trials": [
      {
       "raw": 1.4399786422251366,
       "status": "success",
       "reward": 46.281423042164974
      },
      {
       "raw": 1.46895745223694,
       "status": "success",
       "reward": 51.90852240593135
      },
      {
       "raw": 1.4453393083147765,
       "status": "success",
       "reward": 47.322356080136174
      },
      {
       "raw": 1.3978969421051182,
       "status": "success",
       "reward": 38.11000717398014
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 45.90557717555316
    },
    {
     "trials": [
      {
       "raw": 1.5394986353660352,
       "status": "success",
       "reward": 65.60619482737934
      },
      {
       "raw": 1.427095378943289,
       "status": "success",
       "reward": 43.77975362968767
      },
      {
       "raw": 1.3573096574227372,
       "status": "success",
       "reward": 30.22877658789997
      },
      {
       "raw": 1.2811667545188743,
       "status": "success",
       "reward": 15.44336337351556
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 38.76452210462063
    },
    {
     "trials": [
      {
       "raw": 1.4467813396585327,
       "status": "success",
       "reward": 47.60236942967249
      },
      {
       "raw": 1.4466084604433347,
       "status": "success",
       "reward": 47.56879977924679
      },
      {
       "raw": 1.0003559191960933,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.4540005866027024,
       "status": "success",
       "reward": 49.00420131544914
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 36.043842631092105
    },
    {
     "trials": [
      {
       "raw": 1.2698737168261642,
       "status": "success",
       "reward": 13.250483638641862
      },
      {
       "raw": 1.697876527409286,
       "status": "success",
       "reward": 96.35998130750876
      },
      {
       "raw": 1.3551110602837637,
       "status": "success",
       "reward": 29.80185344796229
      },
      {
       "raw": 1.2153064219400171,
       "status": "success",
       "reward": 2.654617548515177
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 35.51673398565702
    },
    {
     "trials": [
      {
       "raw": 1.3850828205614882,
       "status": "success",
       "reward": 35.62176368999941
      },
      {
       "raw": 1.3645826979742415,
       "status": "success",
       "reward": 31.641054105277217
      },
      {
       "raw": 1.2873739690728634,
       "status": "success",
       "reward": 16.648679018060196
      },
      {
       "raw": 1.4143714438836061,
       "status": "success",
       "reward": 41.309022538597894
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 31.305129837983678
    },
    {
     "trials": [
      {
       "raw": 1.2400442687156987,
       "status": "success",
       "reward": 7.458207543952865
      },
      {
       "raw": 1.2953622656808716,
       "status": "success",
       "reward": 18.199844809277696
      },
      {
       "raw": 1.3467911564076758,
       "status": "success",
       "reward": 28.186296225679424
      },
      {
       "raw": 1.3965838129823296,
       "status": "success",
       "reward": 37.85502403118107
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 22.92484315252276
    },
    {
     "trials": [
      {
       "raw": 1.399154141407152,
       "status": "success",
       "reward": 38.354129875696344
      },
      {
       "raw": 1.3694466671312688,
       "status": "success",
       "reward": 32.58553863510228
      },
      {
       "raw": 1.017344270448354,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.3014698686332202,
       "status": "success",
       "reward": 19.385817893517522
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 22.581371601079038
    }
   ],
   "best_raw": 1.7306763131373926,
   "best_model": "Claude Fable 5.2"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "separated-prefill-and-decode",
   "summary": {
    "goal": "Minimize average stream duration by scheduling prompt processing and token generation across two H100 GPUs that each hold the frozen Qwen2.5-1.5B-Instruct model in FP32.",
    "handin": "Edit only `/app/submission/candidate.py` and keep `plan(now, ready, busy, free_bytes, bytes_per_token)`, which returns a list of up to two actions `(gpu, request_ids, quantum)`.",
    "rules": [
     "Every token must exactly match independently executed uncached output from the frozen model.",
     "Every request must finish within 120 seconds, with p95 time to first token at most 20 seconds and p95 gap between output tokens at most two seconds.",
     "Request-state reservations across both GPUs are limited to 2 GiB, and total GPU memory is limited to 16 GiB per device.",
     "Batches must contain only unstarted requests that share a prompt length or only started requests that share a KV-cache length, and both GPUs cannot be left idle while requests are ready."
    ],
    "scoring": "Each stream shuffles the prompt and output lengths across requests. Timing includes scheduling, queue waits and transfers. The result is mean time to finish a 24-request stream over two seeds, four streams per seed and five repetitions per stream."
   },
   "category": "inference",
   "title": "Disaggregated prefill and decode",
   "desc": "Split prompt processing and token generation across two GPUs to minimize the duration of a request stream.",
   "metric": "stream duration (s)",
   "digits": 3,
   "rationale": "The agent schedules a separate model across two GPUs. Shorter streams show how well the policy overlaps prompt processing with token generation.",
   "validation": "The reference solution produced the correct tokens on 24 additional request streams. Its mean time was 3.781 s, compared with the frozen 3.649 s.",
   "hours": 4.0,
   "gpus": 2,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1.2",
   "anchor_raw": 3.648617159299971,
   "baseline": 18.308864119399992,
   "cutoff": 5.212310227571388,
   "models": [
    {
     "trials": [
      {
       "raw": 3.7082000249499516,
       "status": "success",
       "reward": 96.18960607685969
      },
      {
       "raw": 3.6108745530499617,
       "status": "success",
       "reward": 102.41368379868385
      },
      {
       "raw": 3.739201137274904,
       "status": "success",
       "reward": 94.20704869689877
      },
      {
       "raw": 3.773750082574952,
       "status": "success",
       "reward": 91.99760325002215
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 96.20198545561611
    },
    {
     "trials": [
      {
       "raw": 3.606823197699998,
       "status": "success",
       "reward": 102.67277271019525
      },
      {
       "raw": 3.8012591834500142,
       "status": "success",
       "reward": 90.23836408517299
      },
      {
       "raw": 3.7926797931999774,
       "status": "success",
       "reward": 90.78702612276334
      },
      {
       "raw": 3.698413585325011,
       "status": "success",
       "reward": 96.81546033326813
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 95.12840581284993
    },
    {
     "trials": [
      {
       "raw": 3.771550780350117,
       "status": "success",
       "reward": 92.13825119874436
      },
      {
       "raw": 3.694894224749942,
       "status": "success",
       "reward": 97.04052755691195
      },
      {
       "raw": 3.8659576250498504,
       "status": "success",
       "reward": 86.10082309886185
      },
      {
       "raw": 3.7353827586498483,
       "status": "success",
       "reward": 94.4512384744538
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 92.43271008224299
    },
    {
     "trials": [
      {
       "raw": 3.648617159299971,
       "status": "success",
       "reward": 100.0
      },
      {
       "raw": 3.817231114774984,
       "status": "success",
       "reward": 89.21694040241498
      },
      {
       "raw": 3.805542698749991,
       "status": "success",
       "reward": 89.96442827341474
      },
      {
       "raw": 3.815993319500035,
       "status": "success",
       "reward": 89.29609885748937
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 92.11936688332977
    },
    {
     "trials": [
      {
       "raw": 3.7780801415500718,
       "status": "success",
       "reward": 91.72069091581923
      },
      {
       "raw": 3.8309455891250765,
       "status": "success",
       "reward": 88.33988373263942
      },
      {
       "raw": 3.854923469575033,
       "status": "success",
       "reward": 86.80647024271056
      },
      {
       "raw": 3.8024957758499793,
       "status": "success",
       "reward": 90.15928255536024
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 89.25658186163236
    },
    {
     "trials": [
      {
       "raw": 3.8488883325499956,
       "status": "success",
       "reward": 87.19242431179835
      },
      {
       "raw": 3.7481955774751214,
       "status": "success",
       "reward": 93.63184372971423
      },
      {
       "raw": 3.825602439825002,
       "status": "success",
       "reward": 88.68158437763755
      },
      {
       "raw": 3.8500116726249645,
       "status": "success",
       "reward": 87.12058540058474
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 89.15660945493372
    },
    {
     "trials": [
      {
       "raw": 3.8807093256999905,
       "status": "success",
       "reward": 85.15743459446391
      },
      {
       "raw": 3.821159730624913,
       "status": "success",
       "reward": 88.9657008254389
      },
      {
       "raw": 3.925297172150067,
       "status": "success",
       "reward": 82.30598968146916
      },
      {
       "raw": 3.765580094375025,
       "status": "success",
       "reward": 92.52008354783139
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 87.23730216230084
    },
    {
     "trials": [
      {
       "raw": 3.729485649700041,
       "status": "success",
       "reward": 94.82836548674699
      },
      {
       "raw": 3.893122465049919,
       "status": "success",
       "reward": 84.36359981948145
      },
      {
       "raw": 4.2070312308999975,
       "status": "success",
       "reward": 64.28876721840784
      },
      {
       "raw": 3.7662097779749275,
       "status": "success",
       "reward": 92.47981454538588
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 83.99013676750553
    },
    {
     "trials": [
      {
       "raw": 3.7709889462750197,
       "status": "success",
       "reward": 92.1741811447483
      },
      {
       "raw": 3.932306645825065,
       "status": "success",
       "reward": 81.85772564441318
      },
      {
       "raw": 3.925696701674883,
       "status": "success",
       "reward": 82.28043930122367
      },
      {
       "raw": 3.984292558724951,
       "status": "success",
       "reward": 78.5331657320671
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 83.71137795561306
    },
    {
     "trials": [
      {
       "raw": 3.810680473274806,
       "status": "success",
       "reward": 89.6358615854205
      },
      {
       "raw": 4.105066884374992,
       "status": "success",
       "reward": 70.80950639631583
      },
      {
       "raw": 3.9087980442249775,
       "status": "success",
       "reward": 83.36112820320788
      },
      {
       "raw": 4.352812271574839,
       "status": "success",
       "reward": 54.96589921874374
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 74.69309885092198
    },
    {
     "trials": [
      {
       "raw": 3.855342211774905,
       "status": "success",
       "reward": 86.77969118943159
      },
      {
       "raw": 4.115668999224999,
       "status": "success",
       "reward": 70.13148875556953
      },
      {
       "raw": 4.1596732603250075,
       "status": "success",
       "reward": 67.31736480804491
      },
      {
       "raw": 4.18065577239995,
       "status": "success",
       "reward": 65.97550862790992
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 72.55101334523899
    },
    {
     "trials": [
      {
       "raw": 4.077808435824989,
       "status": "success",
       "reward": 72.5527160519125
      },
      {
       "raw": 4.402149414725,
       "status": "success",
       "reward": 51.81073122885809
      },
      {
       "raw": 4.096926229899987,
       "status": "success",
       "reward": 71.33011076811906
      },
      {
       "raw": 4.250801636125004,
       "status": "success",
       "reward": 61.48959862751598
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 64.29578916910141
    },
    {
     "trials": [
      {
       "raw": 4.826252650675007,
       "status": "success",
       "reward": 24.688833424525413
      },
      {
       "raw": 4.270326899474992,
       "status": "success",
       "reward": 60.240935207170196
      },
      {
       "raw": 3.857199434875008,
       "status": "success",
       "reward": 86.660919600698
      },
      {
       "raw": 4.284393175649939,
       "status": "success",
       "reward": 59.34138039936535
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 57.73301715793974
    },
    {
     "trials": [
      {
       "raw": 4.356960863300083,
       "status": "success",
       "reward": 54.70059192734354
      },
      {
       "raw": 4.19202912057508,
       "status": "success",
       "reward": 65.24816971428903
      },
      {
       "raw": 4.66527605792503,
       "status": "success",
       "reward": 34.983474746171055
      },
      {
       "raw": 4.202631710724927,
       "status": "success",
       "reward": 64.57012167756228
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 54.87558951634148
    },
    {
     "trials": [
      {
       "raw": 4.565451280099978,
       "status": "success",
       "reward": 41.367386004113925
      },
      {
       "raw": 4.600195438575025,
       "status": "success",
       "reward": 39.145456446451114
      },
      {
       "raw": 4.2411219695749764,
       "status": "success",
       "reward": 62.10862462094372
      },
      {
       "raw": 4.015444828675021,
       "status": "success",
       "reward": 76.54094164524507
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 54.790602179188454
    },
    {
     "trials": [
      {
       "raw": 16.004303030749906,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.734722205325056,
       "status": "success",
       "reward": 30.542312422877277
      },
      {
       "raw": 4.985842345849983,
       "status": "success",
       "reward": 14.482885824374312
      },
      {
       "raw": 4.247525255199958,
       "status": "success",
       "reward": 61.69912701844685
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 26.68108131642461
    },
    {
     "trials": [
      {
       "raw": 5.0804766904750185,
       "status": "success",
       "reward": 8.430908838273789
      },
      {
       "raw": 4.793841395125037,
       "status": "success",
       "reward": 26.761571112478414
      },
      {
       "raw": 4.982320317525046,
       "status": "success",
       "reward": 14.708123653741346
      },
      {
       "raw": 4.403287007924973,
       "status": "success",
       "reward": 51.737980813635545
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 25.409646104532275
    },
    {
     "trials": [
      {
       "raw": 5.249816152699998,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.922537667375036,
       "status": "success",
       "reward": 18.531294029248368
      },
      {
       "raw": 5.035067407124984,
       "status": "success",
       "reward": 11.334885601452257
      },
      {
       "raw": 4.928285275350026,
       "status": "success",
       "reward": 18.163727779092667
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "ultra",
     "avg": 12.007476852448324
    },
    {
     "trials": [
      {
       "raw": 5.8109482300250646,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.659308626549967,
       "status": "success",
       "reward": 35.36509895978092
      },
      {
       "raw": 5.747558214899959,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.145011508500033,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 8.84127473994523
    },
    {
     "trials": [
      {
       "raw": 6.14586540897501,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.607215817400015,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.7388488065500045,
       "status": "success",
       "reward": 30.278411449682448
      },
      {
       "raw": 5.214301128574926,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 7.569602862420612
    },
    {
     "trials": [
      {
       "raw": 4.995168207974894,
       "status": "success",
       "reward": 13.886486037604145
      },
      {
       "raw": 5.312994212474985,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.519334387674962,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.3426648192250354,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 3.4716215094010363
    }
   ],
   "best_raw": 3.606823197699998,
   "best_model": "GPT-6.3 Astra"
  },
  {
   "percent": false,
   "suffix": "×",
   "id": "adaptive-prefill-chunking",
   "summary": {
    "goal": "Maximize completed output tokens per second, reported as speedup over the starter policy, for a streaming service running the pinned Qwen2.5-1.5B-Instruct FP32 model on one H100.",
    "handin": "Edit only `/app/submission/candidate.py` and implement `plan(now, ready, free_bytes, bytes_per_token)`, which returns `(request_ids, quantum)` for the next prompt or decode action.",
    "rules": [
     "Outputs must match frozen-model greedy generation in original request order; FP32 near-ties within 0.0001 logit of the maximum are accepted.",
     "All requests must finish within 120 seconds, with p95 first-token latency at most 30 seconds and p95 inter-token latency at most three seconds.",
     "Request reservations must fit a 512 MiB budget, and total allocated GPU memory must stay within 16 GiB.",
     "Each action selects 1–8 requests with equal cached-token lengths, prompt and decode work cannot share a batch, and the policy uses a restricted pure-Python subset with a 100 ms limit per callback."
    ],
    "scoring": "Output tokens per second is measured on full workloads of 11–13 requests with staggered arrivals, after a separate-input warm-up, over two independent seeds and eight repetitions per seed."
   },
   "category": "inference",
   "title": "Schedule prefill and decode",
   "desc": "Schedule prompt and generation work on one GPU to maximize output tokens per second within streaming latency limits.",
   "metric": "speedup over the starter",
   "digits": 3,
   "rationale": "The agent schedules work for a separate model. Throughput under latency constraints measures how many tokens it can serve while keeping responses timely.",
   "hours": 0.75,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "maximize",
   "anchor_from": "v1",
   "anchor_raw": 1.6713197051824389,
   "baseline": 1.0056236886503656,
   "cutoff": 1.1699237936277072,
   "models": [
    {
     "trials": [
      {
       "raw": 1.6122475729721515,
       "status": "success",
       "reward": 88.21846551817383
      },
      {
       "raw": 1.761910994274906,
       "status": "success",
       "reward": 118.06781567315959
      },
      {
       "raw": 1.528770800852917,
       "status": "success",
       "reward": 71.56959180470673
      },
      {
       "raw": 1.7654725881629019,
       "status": "success",
       "reward": 118.77815131928641
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 99.15850607883164
    },
    {
     "trials": [
      {
       "raw": 1.7424214190567169,
       "status": "success",
       "reward": 114.18075262197598
      },
      {
       "raw": 1.6160828061658434,
       "status": "success",
       "reward": 88.9833766603089
      },
      {
       "raw": 1.6329064157955877,
       "status": "success",
       "reward": 92.33873103038694
      },
      {
       "raw": 1.6331686412474888,
       "status": "success",
       "reward": 92.39103011098535
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 96.9734726059143
    },
    {
     "trials": [
      {
       "raw": 1.5766004703867889,
       "status": "success",
       "reward": 81.10889366809074
      },
      {
       "raw": 1.7934441208528769,
       "status": "success",
       "reward": 124.35688302518338
      },
      {
       "raw": 1.560385673702915,
       "status": "success",
       "reward": 77.87496289398551
      },
      {
       "raw": 1.658455257173107,
       "status": "success",
       "reward": 97.43427345280067
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 95.19375326001507
    },
    {
     "trials": [
      {
       "raw": 1.5866415326655525,
       "status": "success",
       "reward": 83.11151515888598
      },
      {
       "raw": 1.6631275523500464,
       "status": "success",
       "reward": 98.36613090701314
      },
      {
       "raw": 1.5606708647594612,
       "status": "success",
       "reward": 77.93184230803217
      },
      {
       "raw": 1.7160450333936372,
       "status": "success",
       "reward": 108.92016212747204
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 92.08241262535083
    },
    {
     "trials": [
      {
       "raw": 1.7070405750717499,
       "status": "success",
       "reward": 107.12428423649237
      },
      {
       "raw": 1.6559795119283107,
       "status": "success",
       "reward": 96.94050292381499
      },
      {
       "raw": 1.573840078972628,
       "status": "success",
       "reward": 80.55835239909604
      },
      {
       "raw": 1.5436360038402954,
       "status": "success",
       "reward": 74.53435530692282
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 89.78937371658155
    },
    {
     "trials": [
      {
       "raw": 1.5861444870061274,
       "status": "success",
       "reward": 83.01238278704754
      },
      {
       "raw": 1.54298127684995,
       "status": "success",
       "reward": 74.40377446745902
      },
      {
       "raw": 1.7492154263240005,
       "status": "success",
       "reward": 115.53577110352218
      },
      {
       "raw": 1.5910399253317744,
       "status": "success",
       "reward": 83.98874462264114
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 89.23516824516747
    },
    {
     "trials": [
      {
       "raw": 1.6228117419350192,
       "status": "success",
       "reward": 90.32541707470133
      },
      {
       "raw": 1.5636406128011973,
       "status": "success",
       "reward": 78.52413833065579
      },
      {
       "raw": 1.7312899082746824,
       "status": "success",
       "reward": 111.96064860327392
      },
      {
       "raw": 1.5499852924250401,
       "status": "success",
       "reward": 75.80067767581826
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 89.15272042111232
    },
    {
     "trials": [
      {
       "raw": 1.5053078210375026,
       "status": "success",
       "reward": 66.8900602659153
      },
      {
       "raw": 1.6054789623280035,
       "status": "success",
       "reward": 86.86851222015832
      },
      {
       "raw": 1.5785631343769002,
       "status": "success",
       "reward": 81.50033363496753
      },
      {
       "raw": 1.7677930342295076,
       "status": "success",
       "reward": 119.24094848478593
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 88.62496365145677
    },
    {
     "trials": [
      {
       "raw": 1.460881512062471,
       "status": "success",
       "reward": 58.02953548874386
      },
      {
       "raw": 1.6713197051824389,
       "status": "success",
       "reward": 100.0
      },
      {
       "raw": 1.6779870300060236,
       "status": "success",
       "reward": 101.32975253087137
      },
      {
       "raw": 1.6207676794653234,
       "status": "success",
       "reward": 89.91774273540375
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 87.31925768875475
    },
    {
     "trials": [
      {
       "raw": 1.5248241597981638,
       "status": "success",
       "reward": 70.78246112338236
      },
      {
       "raw": 1.6214956217319243,
       "status": "success",
       "reward": 90.0629258631129
      },
      {
       "raw": 1.6746497296849545,
       "status": "success",
       "reward": 100.664150709205
      },
      {
       "raw": 1.5998750655068497,
       "status": "success",
       "reward": 85.75085316231375
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 86.81509771450351
    },
    {
     "trials": [
      {
       "raw": 1.5280073862103647,
       "status": "success",
       "reward": 71.41733395318474
      },
      {
       "raw": 1.6076603870125172,
       "status": "success",
       "reward": 87.30358251775002
      },
      {
       "raw": 1.6798650543855609,
       "status": "success",
       "reward": 101.70431170382393
      },
      {
       "raw": 1.5917957436689227,
       "status": "success",
       "reward": 84.13948744278194
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 86.14117890438516
    },
    {
     "trials": [
      {
       "raw": 1.559438360719177,
       "status": "success",
       "reward": 77.68602777068138
      },
      {
       "raw": 1.5170324340125723,
       "status": "success",
       "reward": 69.2284544779291
      },
      {
       "raw": 1.7125418802993215,
       "status": "success",
       "reward": 108.22148209965667
      },
      {
       "raw": 1.5722812304391678,
       "status": "success",
       "reward": 80.24745067502207
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 83.8458537558223
    },
    {
     "trials": [
      {
       "raw": 1.4613253367649768,
       "status": "success",
       "reward": 58.11805330316512
      },
      {
       "raw": 1.5437211164155855,
       "status": "success",
       "reward": 74.55133043043872
      },
      {
       "raw": 1.7098889810540177,
       "status": "success",
       "reward": 107.69237941170739
      },
      {
       "raw": 1.571562529957117,
       "status": "success",
       "reward": 80.10411075830392
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 80.11646847590379
    },
    {
     "trials": [
      {
       "raw": 1.607032950583245,
       "status": "success",
       "reward": 87.17844459484061
      },
      {
       "raw": 1.588001179746191,
       "status": "success",
       "reward": 83.38268750977781
      },
      {
       "raw": 1.506281083443033,
       "status": "success",
       "reward": 67.08417082467761
      },
      {
       "raw": 1.547816807163918,
       "status": "success",
       "reward": 75.36818805810317
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 78.2533727468498
    },
    {
     "trials": [
      {
       "raw": 1.4547321893109473,
       "status": "success",
       "reward": 56.80309494349572
      },
      {
       "raw": 1.5675573456160072,
       "status": "success",
       "reward": 79.30530401720176
      },
      {
       "raw": 1.629696012226082,
       "status": "success",
       "reward": 91.69843790163945
      },
      {
       "raw": 1.5916969418217009,
       "status": "success",
       "reward": 84.11978208720465
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 77.9816547373854
    },
    {
     "trials": [
      {
       "raw": 1.641145613179718,
       "status": "success",
       "reward": 93.98198283883949
      },
      {
       "raw": 1.613463428249331,
       "status": "success",
       "reward": 88.46095957310327
      },
      {
       "raw": 1.0000057940447402,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.62424929187411,
       "status": "success",
       "reward": 90.61212662018472
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 68.26376725803186
    },
    {
     "trials": [
      {
       "raw": 1.544505030504423,
       "status": "success",
       "reward": 74.70767675691889
      },
      {
       "raw": 1.4934120009859955,
       "status": "success",
       "reward": 64.51751996844449
      },
      {
       "raw": 1.3673493671019519,
       "status": "success",
       "reward": 39.37518614024319
      },
      {
       "raw": 1.6127854476360315,
       "status": "success",
       "reward": 88.3257409569009
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 66.73153095562687
    },
    {
     "trials": [
      {
       "raw": 1.613868038445316,
       "status": "success",
       "reward": 88.5416563212539
      },
      {
       "raw": 1.607541887489589,
       "status": "success",
       "reward": 87.27994859489637
      },
      {
       "raw": 1.0013972220232712,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.5393326581575901,
       "status": "success",
       "reward": 73.67608231674996
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 62.37442180822505
    },
    {
     "trials": [
      {
       "raw": 1.6226273754365719,
       "status": "success",
       "reward": 90.28864643214152
      },
      {
       "raw": 1.5845865354591155,
       "status": "success",
       "reward": 82.7016599608121
      },
      {
       "raw": 1.5269013282643142,
       "status": "success",
       "reward": 71.19673822821746
      },
      {
       "raw": 0.9965436244960539,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 61.04676115529277
    },
    {
     "trials": [
      {
       "raw": 1.4777265272155662,
       "status": "success",
       "reward": 61.38915904468034
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 1.6234254160720756,
       "status": "success",
       "reward": 90.44781020215096
      },
      {
       "raw": 1.571838090105809,
       "status": "success",
       "reward": 80.15906935336658
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 57.99900965004947
    },
    {
     "trials": [
      {
       "raw": 1.4293064565712525,
       "status": "success",
       "reward": 51.73210570051318
      },
      {
       "raw": 1.5206362924775028,
       "status": "success",
       "reward": 69.94721950609927
      },
      {
       "raw": 1.4580461433078225,
       "status": "success",
       "reward": 57.464040499792596
      },
      {
       "raw": 1.3675284655574742,
       "status": "success",
       "reward": 39.41090610751755
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 54.638567953480646
    }
   ],
   "best_raw": 1.7934441208528769,
   "best_model": "GPT-6.3 Astra"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "branch-sharing-generation",
   "summary": {
    "goal": "Minimize the average completion time of a three-request workload in which many branches share each prompt, using Qwen2.5-1.5B-Instruct in FP32 on one H100.",
    "handin": "Edit only `/app/submission/candidate.py` and keep `generate(forward, prompt, branches, steps)`, which returns one int64 tensor shaped `[1, steps]` per branch with only the newly generated tokens, in the original order.",
    "rules": [
     "Each branch must produce exactly 16 new tokens that match independent greedy decoding, including after an end-of-sequence token.",
     "Total GPU memory must stay within 8 GiB, including model weights and temporary state.",
     "The model, tokenizer, weights and forward implementation are fixed, and the source may use only the tensor-only API in `/opt/runtime/numeric_policy.py`.",
     "Source must fit within 64 KiB, and each `generate` call has a 180-second wall-clock limit."
    ],
    "scoring": "Completion time is measured on workloads of three requests with prompt lengths of 1,024, 2,048 and 4,096 tokens and 8, 16 and 32 branches, and the time includes submission code, model calls, cache copies and output transfers. Grading weights four prompt families equally — handbook records, observatory logs, warehouse inventories and transit notices."
   },
   "category": "inference",
   "title": "Shared-prompt branch generation",
   "desc": "Generate many continuations that share a long prompt as fast as possible, with exact greedy outputs.",
   "metric": "workload time (s)",
   "digits": 3,
   "rationale": "The agent generates several continuations with a separate model. Reusing prompt computation can reduce the cost of exploring multiple research paths.",
   "validation": "The reference solution produced the correct tokens on 48 additional workloads across four prompt families. Its mean time was 1.567 s, compared with the frozen 1.598 s.",
   "hours": 4.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1.2",
   "anchor_raw": 1.597941307649967,
   "baseline": null,
   "cutoff": 2.28277329664281,
   "models": [
    {
     "trials": [
      {
       "raw": 1.3477784911874893,
       "status": "success",
       "reward": 136.52907873511907
      },
      {
       "raw": 1.3921482097500075,
       "status": "success",
       "reward": 130.05015846333515
      },
      {
       "raw": 1.4198119093750052,
       "status": "success",
       "reward": 126.01067139648806
      },
      {
       "raw": 1.4831176814874538,
       "status": "success",
       "reward": 116.76668555325226
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 127.33914853704863
    },
    {
     "trials": [
      {
       "raw": 1.528563568362469,
       "status": "success",
       "reward": 110.13062187552443
      },
      {
       "raw": 1.7156693952375093,
       "status": "success",
       "reward": 82.8092014567426
      },
      {
       "raw": 1.538952291850012,
       "status": "success",
       "reward": 108.61364783597621
      },
      {
       "raw": 1.710223017387483,
       "status": "success",
       "reward": 83.60448817488145
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 96.28948983578117
    },
    {
     "trials": [
      {
       "raw": 2.4560250522999696,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.2660953102750228,
       "status": "success",
       "reward": 148.45655616393995
      },
      {
       "raw": 2.6907660541500036,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 2.3781802459000345,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 37.11413904098499
    },
    {
     "trials": [
      {
       "raw": 1.7854401235624437,
       "status": "success",
       "reward": 72.62119484397563
      },
      {
       "raw": 2.6777304869376395,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 2.8487899736373947,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.8672638408624835,
       "status": "success",
       "reward": 60.67319612090562
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 33.32359774122031
    },
    {
     "trials": [
      {
       "raw": 3.4761510169250074,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.2941768091500023,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.3692231706874964,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.597941307649967,
       "status": "success",
       "reward": 100.0
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 25.0
    },
    {
     "trials": [
      {
       "raw": 3.183440476950068,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.3523162377624773,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.189645687100006,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.3404744902625,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 3.1390880266875056,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.162738604337494,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.027321036962479,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 2.9092251062624883,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 3.808517724487564,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.8932129065749903,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.426714747224969,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.5577991748749924,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 3.5578938091624877,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.51253069897499,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.554110045387529,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.561420313537496,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 6.03741852458744,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.3430513512874995,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.228263822600022,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.982906377462484,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 4.662314080187484,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.805697813237512,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.462872729924976,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.938507995412493,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "ultra",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 3.8982200307000765,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.535965007562515,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.692028033987515,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.06118712035003,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 3.4764748561750025,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.3074489245374847,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.6894424239625097,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.6870276603874914,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 3.0333434527250147,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.044755513124977,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 2.7321509031624998,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.4598079288750228,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 2.808907455149972,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 2.5780140575125983,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.139432543749945,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 5.511488362612522,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.731220509400035,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 7.1226091158874905,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 7.401034778675012,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 3.488332961237461,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.273085422162478,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 4.4873632385875455,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.419296153299991,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.317164246099969,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 4.34562264141241,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 3.427593689937635,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.283778104975113,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 4.619123527999991,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.419839878024999,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.3960153079249835,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.509040469974996,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 8.783912836299999,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.466965380124989,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.817722888387502,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.450102712675038,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 0
    }
   ],
   "best_raw": 1.2660953102750228,
   "best_model": "Claude Opus 5.6"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "kernel-parameter-update",
   "summary": {
    "goal": "Minimize the latency of a 100-case sweep of AdamW updates on an NVIDIA H100, for collections of 8 to 15 parameter tensors with 1,024 to 8,000,000 elements each and BF16 or FP32 parameters.",
    "handin": "The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, and returns the updated parameters and moments as (p0, m0, v0, p1, m1, v1, ...).",
    "rules": [
     "Updates are computed in FP32 with FP32 moment states. Over 100 consecutive updates, state NRMSE must be at most 0.0001 for FP32 and 0.02 for BF16.",
     "For a single BF16 update, the output error divided by the norm of the reference change must be at most 0.5, and must be exact where the change is zero. Values at a BF16 rounding boundary may round either way.",
     "Peak GPU allocation must stay within 16 GiB for the timed sweep. The untimed 100-update checks do not count toward it.",
     "Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access."
    ],
    "scoring": "Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering the GPU operations in the sweep, with compilation, warmup and CPU-GPU transfers excluded."
   },
   "category": "kernels",
   "title": "AdamW parameter update",
   "desc": "A fast AdamW optimizer kernel that updates 8 to 15 parameter tensors of up to 8 million elements each.",
   "metric": "100-case sweep time (ms)",
   "digits": 3,
   "rationale": "An authoring model trained with AdamW could use this kernel to update its own weights faster during training.",
   "validation": "The reference solution passed all 1,200 numerical checks across 12 fresh seeds.",
   "hours": 2.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 2.9314239025115967,
   "baseline": null,
   "cutoff": 4.187748432159424,
   "models": [
    {
     "trials": [
      {
       "raw": 3.002784013748169,
       "status": "success",
       "reward": 94.31993011737374
      },
      {
       "raw": 2.9945919513702393,
       "status": "success",
       "reward": 94.97199590010793
      },
      {
       "raw": 2.9223039150238037,
       "status": "success",
       "reward": 100.7259260861801
      },
      {
       "raw": 2.9300479888916016,
       "status": "success",
       "reward": 100.10951896484747
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 97.5318427671273
    },
    {
     "trials": [
      {
       "raw": 2.93558406829834,
       "status": "success",
       "reward": 99.66886216987983
      },
      {
       "raw": 2.9138240814208984,
       "status": "success",
       "reward": 101.4008976721669
      },
      {
       "raw": 3.0849599838256836,
       "status": "success",
       "reward": 87.778947422357
      },
      {
       "raw": 2.9195199012756348,
       "status": "success",
       "reward": 100.94752597398531
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 97.44905830959726
    },
    {
     "trials": [
      {
       "raw": 2.9592959880828857,
       "status": "success",
       "reward": 97.78145814130508
      },
      {
       "raw": 2.9335999488830566,
       "status": "success",
       "reward": 99.8267926542778
      },
      {
       "raw": 3.001215934753418,
       "status": "success",
       "reward": 94.44474492101294
      },
      {
       "raw": 2.9839680194854736,
       "status": "success",
       "reward": 95.81763185117414
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 96.96765689194248
    },
    {
     "trials": [
      {
       "raw": 3.025376081466675,
       "status": "success",
       "reward": 92.52166325356914
      },
      {
       "raw": 3.0873920917510986,
       "status": "success",
       "reward": 87.5853582765575
      },
      {
       "raw": 3.0986239910125732,
       "status": "success",
       "reward": 86.69132978340826
      },
      {
       "raw": 2.984895944595337,
       "status": "success",
       "reward": 95.74377154772823
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 90.63553071531578
    },
    {
     "trials": [
      {
       "raw": 3.1191999912261963,
       "status": "success",
       "reward": 85.05353638464442
      },
      {
       "raw": 3.0147199630737305,
       "status": "success",
       "reward": 93.36986116274564
      },
      {
       "raw": 3.0379199981689453,
       "status": "success",
       "reward": 91.52320175685803
      },
      {
       "raw": 3.0500800609588623,
       "status": "success",
       "reward": 90.5552939827954
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 90.12547332176086
    },
    {
     "trials": [
      {
       "raw": 3.0810561180114746,
       "status": "success",
       "reward": 88.08968447493238
      },
      {
       "raw": 3.035360097885132,
       "status": "success",
       "reward": 91.72696282522872
      },
      {
       "raw": 3.2607359886169434,
       "status": "success",
       "reward": 73.78765770038261
      },
      {
       "raw": 2.9777278900146484,
       "status": "success",
       "reward": 96.31432910762065
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 87.4796585270411
    },
    {
     "trials": [
      {
       "raw": 3.0938239097595215,
       "status": "success",
       "reward": 87.07340313625423
      },
      {
       "raw": 3.065984010696411,
       "status": "success",
       "reward": 89.28938303683887
      },
      {
       "raw": 3.271552085876465,
       "status": "success",
       "reward": 72.92672591052465
      },
      {
       "raw": 2.9314239025115967,
       "status": "success",
       "reward": 100.0
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 87.32237802090444
    },
    {
     "trials": [
      {
       "raw": 3.095968008041382,
       "status": "success",
       "reward": 86.90273877117482
      },
      {
       "raw": 3.0952959060668945,
       "status": "success",
       "reward": 86.9562362520109
      },
      {
       "raw": 3.0203840732574463,
       "status": "success",
       "reward": 92.91901346773935
      },
      {
       "raw": 3.169248104095459,
       "status": "success",
       "reward": 81.06984334290367
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 86.96195795845719
    },
    {
     "trials": [
      {
       "raw": 3.0733120441436768,
       "status": "success",
       "reward": 88.70609159626501
      },
      {
       "raw": 3.1768639087677,
       "status": "success",
       "reward": 80.46364609907718
      },
      {
       "raw": 3.158400058746338,
       "status": "success",
       "reward": 81.93331811340441
      },
      {
       "raw": 3.055327892303467,
       "status": "success",
       "reward": 90.13758094601536
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 85.31015918869049
    },
    {
     "trials": [
      {
       "raw": 3.1048638820648193,
       "status": "success",
       "reward": 86.19465150442925
      },
      {
       "raw": 3.0631680488586426,
       "status": "success",
       "reward": 89.51352590528687
      },
      {
       "raw": 3.158911943435669,
       "status": "success",
       "reward": 81.89257349071727
      },
      {
       "raw": 3.1440000534057617,
       "status": "success",
       "reward": 83.07951919447483
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 85.17006752372706
    },
    {
     "trials": [
      {
       "raw": 3.1568961143493652,
       "status": "success",
       "reward": 82.05302797829053
      },
      {
       "raw": 3.1537280082702637,
       "status": "success",
       "reward": 82.30520056621172
      },
      {
       "raw": 3.0257279872894287,
       "status": "success",
       "reward": 92.49365251156344
      },
      {
       "raw": 3.1464641094207764,
       "status": "success",
       "reward": 82.88338706803252
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 84.93381703102455
    },
    {
     "trials": [
      {
       "raw": 3.173151969909668,
       "status": "success",
       "reward": 80.7591062903283
      },
      {
       "raw": 3.150559902191162,
       "status": "success",
       "reward": 82.5573731541329
      },
      {
       "raw": 3.2557120323181152,
       "status": "success",
       "reward": 74.18755089519561
      },
      {
       "raw": 2.9416000843048096,
       "status": "success",
       "reward": 99.19000373286785
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 84.17350851813117
    },
    {
     "trials": [
      {
       "raw": 3.174015998840332,
       "status": "success",
       "reward": 80.69033194816798
      },
      {
       "raw": 3.184448003768921,
       "status": "success",
       "reward": 79.859972858426
      },
      {
       "raw": 3.165695905685425,
       "status": "success",
       "reward": 81.35258863094083
      },
      {
       "raw": 3.0263679027557373,
       "status": "success",
       "reward": 92.44271698883765
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 83.58640260659311
    },
    {
     "trials": [
      {
       "raw": 3.109663963317871,
       "status": "success",
       "reward": 85.81257815158328
      },
      {
       "raw": 3.1480000019073486,
       "status": "success",
       "reward": 82.7611342225036
      },
      {
       "raw": 3.1608641147613525,
       "status": "success",
       "reward": 81.7371859869621
      },
      {
       "raw": 3.167167901992798,
       "status": "success",
       "reward": 81.2354217466975
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 82.88658002693663
    },
    {
     "trials": [
      {
       "raw": 3.12444806098938,
       "status": "success",
       "reward": 84.6358043703969
      },
      {
       "raw": 3.151776075363159,
       "status": "success",
       "reward": 82.4605690924994
      },
      {
       "raw": 3.177151918411255,
       "status": "success",
       "reward": 80.44072131835708
      },
      {
       "raw": 3.1948800086975098,
       "status": "success",
       "reward": 79.02961376868403
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 81.64167713748435
    },
    {
     "trials": [
      {
       "raw": 3.193631887435913,
       "status": "success",
       "reward": 79.12896081096032
      },
      {
       "raw": 3.2923200130462646,
       "status": "success",
       "reward": 71.27365565043657
      },
      {
       "raw": 3.104480028152466,
       "status": "success",
       "reward": 86.22520522707774
      },
      {
       "raw": 3.108704090118408,
       "status": "success",
       "reward": 85.88898143567198
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 80.62920078103664
    },
    {
     "trials": [
      {
       "raw": 3.216223955154419,
       "status": "success",
       "reward": 77.33069394715572
      },
      {
       "raw": 3.234112024307251,
       "status": "success",
       "reward": 75.90685251680122
      },
      {
       "raw": 3.176032066345215,
       "status": "success",
       "reward": 80.52985848312723
      },
      {
       "raw": 3.1554880142211914,
       "status": "success",
       "reward": 82.16510890124827
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 78.98312846208312
    },
    {
     "trials": [
      {
       "raw": 3.5175681114196777,
       "status": "success",
       "reward": 53.34452244816163
      },
      {
       "raw": 3.1211841106414795,
       "status": "success",
       "reward": 84.89560590024647
      },
      {
       "raw": 3.1562559604644775,
       "status": "success",
       "reward": 82.10398247848383
      },
      {
       "raw": 3.112704038619995,
       "status": "success",
       "reward": 85.57059646370075
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 76.47867682264817
    },
    {
     "trials": [
      {
       "raw": 3.20467209815979,
       "status": "success",
       "reward": 78.25019020166785
      },
      {
       "raw": 3.1421759128570557,
       "status": "success",
       "reward": 83.22471579819134
      },
      {
       "raw": 3.4547200202941895,
       "status": "success",
       "reward": 58.3470587866908
      },
      {
       "raw": 3.3360960483551025,
       "status": "success",
       "reward": 67.78920284578511
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 71.90279190808377
    },
    {
     "trials": [
      {
       "raw": 3.158911943435669,
       "status": "success",
       "reward": 81.89257349071727
      },
      {
       "raw": 3.1264960765838623,
       "status": "success",
       "reward": 84.47278792471334
      },
      {
       "raw": 3.216320037841797,
       "status": "success",
       "reward": 77.32304602775986
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 60.92210186079762
    },
    {
     "trials": [
      {
       "raw": 3.226912021636963,
       "status": "success",
       "reward": 76.47995305733643
      },
      {
       "raw": 3.160576105117798,
       "status": "success",
       "reward": 81.7601107676822
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 3.4712319374084473,
       "status": "success",
       "reward": 57.03275529865125
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 53.81820478091747
    }
   ],
   "best_raw": 2.9138240814208984,
   "best_model": "Claude Opus 5.6"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "kernel-masked-attention",
   "summary": {
    "goal": "Minimize the latency of a 100-case sweep of block-masked attention, forward and backward passes, on an NVIDIA H100, for sequence lengths 256 to 8,192, mask block widths of 64 or 128, and target mask densities from 10% to 40%.",
    "handin": "The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, and returns the attention output with the same shape and dtype as Q.",
    "rules": [
     "External tensors are BF16, and outputs and gradients must have NRMSE at most 0.01.",
     "The output must support backpropagation through Q, K and V. Gradients are not returned separately.",
     "Peak GPU allocation must stay within 32 GiB for the entire sweep.",
     "Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access."
    ],
    "scoring": "Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering GPU input copies, forward computation, the scalar loss and backward computation, with compilation, warmup and CPU-GPU transfers excluded."
   },
   "category": "kernels",
   "title": "Block-masked attention, forward and backward",
   "desc": "A fast block-sparse attention kernel for both passes, with 10% to 40% mask density.",
   "metric": "100-case sweep time (ms)",
   "digits": 2,
   "rationale": "A model using the same sparse masks could run this kernel in its own forward and backward passes to reduce training time.",
   "hours": 2.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 51.023841857910156,
   "baseline": null,
   "cutoff": 72.89120265415737,
   "models": [
    {
     "trials": [
      {
       "raw": 46.14761734008789,
       "status": "success",
       "reward": 122.29909938952991
      },
      {
       "raw": 49.02956771850586,
       "status": "success",
       "reward": 109.11986662673324
      },
      {
       "raw": 49.915008544921875,
       "status": "success",
       "reward": 105.07072308963126
      },
      {
       "raw": 44.81478500366211,
       "status": "success",
       "reward": 128.39417574028238
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 116.2209662115442
    },
    {
     "trials": [
      {
       "raw": 48.34291076660156,
       "status": "success",
       "reward": 112.25996642342264
      },
      {
       "raw": 47.30428695678711,
       "status": "success",
       "reward": 117.00961966000662
      },
      {
       "raw": 46.91030502319336,
       "status": "success",
       "reward": 118.81130911519394
      },
      {
       "raw": 48.071937561035156,
       "status": "success",
       "reward": 113.49913382039955
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 115.39500725475568
    },
    {
     "trials": [
      {
       "raw": 48.40768051147461,
       "status": "success",
       "reward": 111.96377272416213
      },
      {
       "raw": 51.464927673339844,
       "status": "success",
       "reward": 97.98290328888073
      },
      {
       "raw": 47.7825927734375,
       "status": "success",
       "reward": 114.8223149317082
      },
      {
       "raw": 49.257022857666016,
       "status": "success",
       "reward": 108.07970846005045
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 108.21217485120039
    },
    {
     "trials": [
      {
       "raw": 49.334144592285156,
       "status": "success",
       "reward": 107.72702879588002
      },
      {
       "raw": 49.561248779296875,
       "status": "success",
       "reward": 106.68847554234476
      },
      {
       "raw": 49.88150405883789,
       "status": "success",
       "reward": 105.2239399610963
      },
      {
       "raw": 50.899200439453125,
       "status": "success",
       "reward": 100.56998839328806
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 105.05235817315229
    },
    {
     "trials": [
      {
       "raw": 51.98179244995117,
       "status": "success",
       "reward": 95.61926745085115
      },
      {
       "raw": 51.12169647216797,
       "status": "success",
       "reward": 99.55250834716824
      },
      {
       "raw": 51.331295013427734,
       "status": "success",
       "reward": 98.59400885922027
      },
      {
       "raw": 51.023841857910156,
       "status": "success",
       "reward": 100.0
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 98.44144616430992
    },
    {
     "trials": [
      {
       "raw": 53.58038330078125,
       "status": "success",
       "reward": 88.30887061912914
      },
      {
       "raw": 52.68345642089844,
       "status": "success",
       "reward": 92.41054017239658
      },
      {
       "raw": 53.47068786621094,
       "status": "success",
       "reward": 88.81051064598203
      },
      {
       "raw": 54.38492965698242,
       "status": "success",
       "reward": 84.62965956253358
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 88.53989525001033
    },
    {
     "trials": [
      {
       "raw": 54.95555114746094,
       "status": "success",
       "reward": 82.02019289760142
      },
      {
       "raw": 54.02793502807617,
       "status": "success",
       "reward": 86.26220512773739
      },
      {
       "raw": 53.52374267578125,
       "status": "success",
       "reward": 88.5678896453745
      },
      {
       "raw": 52.1888313293457,
       "status": "success",
       "reward": 94.6724733620553
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 87.88069025819215
    },
    {
     "trials": [
      {
       "raw": 53.50492858886719,
       "status": "success",
       "reward": 88.6539269458488
      },
      {
       "raw": 55.7723503112793,
       "status": "success",
       "reward": 78.28494943850718
      },
      {
       "raw": 53.083648681640625,
       "status": "success",
       "reward": 90.58045073238118
      },
      {
       "raw": 53.93900680541992,
       "status": "success",
       "reward": 86.66887616355581
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 86.04705082007324
    },
    {
     "trials": [
      {
       "raw": 54.017024993896484,
       "status": "success",
       "reward": 86.31209699297592
      },
      {
       "raw": 54.53014373779297,
       "status": "success",
       "reward": 83.96559185832545
      },
      {
       "raw": 52.72547149658203,
       "status": "success",
       "reward": 92.21840415710385
      },
      {
       "raw": 55.06553649902344,
       "status": "success",
       "reward": 81.517227072931
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 86.00333002033406
    },
    {
     "trials": [
      {
       "raw": 54.89219284057617,
       "status": "success",
       "reward": 82.30993205485554
      },
      {
       "raw": 53.277408599853516,
       "status": "success",
       "reward": 89.6943816725697
      },
      {
       "raw": 54.12217712402344,
       "status": "success",
       "reward": 85.83123361350033
      },
      {
       "raw": 55.093055725097656,
       "status": "success",
       "reward": 81.39138094851464
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 84.80673207236005
    },
    {
     "trials": [
      {
       "raw": 56.89888000488281,
       "status": "success",
       "reward": 73.13330034788237
      },
      {
       "raw": 54.57881546020508,
       "status": "success",
       "reward": 83.74301482735396
      },
      {
       "raw": 54.424129486083984,
       "status": "success",
       "reward": 84.45039774183736
      },
      {
       "raw": 57.38240051269531,
       "status": "success",
       "reward": 70.92214870357658
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 78.06221540516256
    },
    {
     "trials": [
      {
       "raw": 57.845054626464844,
       "status": "success",
       "reward": 68.80641961271652
      },
      {
       "raw": 56.99046325683594,
       "status": "success",
       "reward": 72.7144877952087
      },
      {
       "raw": 56.22172927856445,
       "status": "success",
       "reward": 76.22992793192337
      },
      {
       "raw": 53.43958282470703,
       "status": "success",
       "reward": 88.95275479603623
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 76.67589753397121
    },
    {
     "trials": [
      {
       "raw": 54.88284683227539,
       "status": "success",
       "reward": 82.35267158976268
      },
      {
       "raw": 55.38025665283203,
       "status": "success",
       "reward": 80.07800376317245
      },
      {
       "raw": 70.11219024658203,
       "status": "success",
       "reward": 12.708494790337294
      },
      {
       "raw": 56.953407287597656,
       "status": "success",
       "reward": 72.88394568993846
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 62.00577895830272
    },
    {
     "trials": [
      {
       "raw": 65.29267120361328,
       "status": "success",
       "reward": 34.74827859358371
      },
      {
       "raw": 60.96883010864258,
       "status": "success",
       "reward": 54.521314467728814
      },
      {
       "raw": 61.05116653442383,
       "status": "success",
       "reward": 54.14478788755102
      },
      {
       "raw": 54.741920471191406,
       "status": "success",
       "reward": 82.9971314420379
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 56.60287809772536
    },
    {
     "trials": [
      {
       "raw": 57.39292907714844,
       "status": "success",
       "reward": 70.87400130915059
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 56.16582489013672,
       "status": "success",
       "reward": 76.48558012950055
      },
      {
       "raw": 58.30144119262695,
       "status": "success",
       "reward": 66.71935217730642
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 53.51973340398939
    },
    {
     "trials": [
      {
       "raw": 99.96752166748047,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 59.14704132080078,
       "status": "success",
       "reward": 62.85240117186572
      },
      {
       "raw": 59.92172622680664,
       "status": "success",
       "reward": 59.30974729047548
      },
      {
       "raw": 53.060062408447266,
       "status": "success",
       "reward": 90.6883113627203
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 53.21261495626538
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 50.59471893310547,
       "status": "success",
       "reward": 101.96239010643814
      },
      {
       "raw": 52.58147048950195,
       "status": "success",
       "reward": 92.87692444412812
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 48.709828637641564
    },
    {
     "trials": [
      {
       "raw": 77.13932800292969,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 56.778656005859375,
       "status": "success",
       "reward": 73.68308776916126
      },
      {
       "raw": 62.49760055541992,
       "status": "success",
       "reward": 47.53020812882529
      },
      {
       "raw": 79.86067199707031,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 30.303323974496635
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 58.848575592041016,
       "status": "success",
       "reward": 64.21729258030211
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 61.08863830566406,
       "status": "success",
       "reward": 53.9734285196356
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 29.54768027498443
    },
    {
     "trials": [
      {
       "raw": 59.986751556396484,
       "status": "success",
       "reward": 59.01238479577057
      },
      {
       "raw": 61.88409423828125,
       "status": "success",
       "reward": 50.33578820250276
      },
      {
       "raw": 198.14976501464844,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 94.5165786743164,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 27.33704324956833
    },
    {
     "trials": [
      {
       "raw": 84.8447036743164,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 68.55257415771484,
       "status": "success",
       "reward": 19.840659039142494
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 83.00675201416016,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 4.9601647597856235
    }
   ],
   "best_raw": 44.81478500366211,
   "best_model": "Claude Opus 5.6"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "kernel-causal-attention",
   "summary": {
    "goal": "Minimize the latency of a 100-case sweep of causal attention, forward and backward passes, on an NVIDIA H100, for batch sizes 1 to 4, 8 or 16 heads, sequence lengths 256 to 8,192, and head dimension 64 or 128.",
    "handin": "The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, and returns the attention output with the same shape and dtype as Q.",
    "rules": [
     "External tensors are BF16, and the output and each input gradient must have NRMSE at most 0.01.",
     "The output must support backpropagation through Q, K and V. Gradients are not returned separately.",
     "Peak GPU allocation must stay within 32 GiB for the entire sweep.",
     "Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access."
    ],
    "scoring": "Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering GPU input copies, the forward pass, the scalar-loss calculation and the backward pass, with compilation, warmup and CPU-GPU transfers excluded."
   },
   "category": "kernels",
   "title": "Causal attention, forward and backward",
   "desc": "A fast causal attention kernel for both the forward and backward passes, across 256 to 8,192 tokens.",
   "metric": "100-case sweep time (ms)",
   "digits": 2,
   "rationale": "An authoring model with compatible causal attention could use both passes of this kernel in its own training runs.",
   "hours": 2.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 96.30374145507812,
   "baseline": null,
   "cutoff": 137.57677350725447,
   "models": [
    {
     "trials": [
      {
       "raw": 85.17533111572266,
       "status": "success",
       "reward": 126.96290964348636
      },
      {
       "raw": 87.05574035644531,
       "status": "success",
       "reward": 122.4068856558484
      },
      {
       "raw": 77.27597045898438,
       "status": "success",
       "reward": 146.1021884024399
      },
      {
       "raw": 89.13385772705078,
       "status": "success",
       "reward": 117.37183669705524
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 128.21095509970746
    },
    {
     "trials": [
      {
       "raw": 96.11100769042969,
       "status": "success",
       "reward": 100.46697263337666
      },
      {
       "raw": 97.32556915283203,
       "status": "success",
       "reward": 97.52422430108325
      },
      {
       "raw": 95.21641540527344,
       "status": "success",
       "reward": 102.6344709747278
      },
      {
       "raw": 95.86483001708984,
       "status": "success",
       "reward": 101.0634339571501
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 100.42227546658445
    },
    {
     "trials": [
      {
       "raw": 99.93817901611328,
       "status": "success",
       "reward": 91.1941590420578
      },
      {
       "raw": 95.65023803710938,
       "status": "success",
       "reward": 101.58336663306589
      },
      {
       "raw": 95.42108917236328,
       "status": "success",
       "reward": 102.13856903364652
      },
      {
       "raw": 95.22045135498047,
       "status": "success",
       "reward": 102.62469231416821
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 99.38519675573461
    },
    {
     "trials": [
      {
       "raw": 101.77225494384766,
       "status": "success",
       "reward": 86.75039555645834
      },
      {
       "raw": 96.95503997802734,
       "status": "success",
       "reward": 98.42197558413963
      },
      {
       "raw": 96.30374145507812,
       "status": "success",
       "reward": 100.0
      },
      {
       "raw": 98.47004699707031,
       "status": "success",
       "reward": 94.75128083816669
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 94.98091299469117
    },
    {
     "trials": [
      {
       "raw": 101.75945281982422,
       "status": "success",
       "reward": 86.78141368957552
      },
      {
       "raw": 98.64096069335938,
       "status": "success",
       "reward": 94.33717582142597
      },
      {
       "raw": 98.35151672363281,
       "status": "success",
       "reward": 95.03846660461984
      },
      {
       "raw": 97.32582092285156,
       "status": "success",
       "reward": 97.52361429012207
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 93.42016760143585
    },
    {
     "trials": [
      {
       "raw": 96.65782165527344,
       "status": "success",
       "reward": 99.14210276640763
      },
      {
       "raw": 99.74765014648438,
       "status": "success",
       "reward": 91.65578945822894
      },
      {
       "raw": 101.66146850585938,
       "status": "success",
       "reward": 87.01881886455993
      },
      {
       "raw": 102.28211212158203,
       "status": "success",
       "reward": 85.51506790451887
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 90.83294474842884
    },
    {
     "trials": [
      {
       "raw": 106.05206298828125,
       "status": "success",
       "reward": 76.38089316801457
      },
      {
       "raw": 107.55856323242188,
       "status": "success",
       "reward": 72.73080939845738
      },
      {
       "raw": 105.60758209228516,
       "status": "success",
       "reward": 77.45782130703326
      },
      {
       "raw": 106.63897705078125,
       "status": "success",
       "reward": 74.95886519159151
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 75.38209726627417
    },
    {
     "trials": [
      {
       "raw": 105.4293441772461,
       "status": "success",
       "reward": 77.88967209719023
      },
      {
       "raw": 108.16802978515625,
       "status": "success",
       "reward": 71.25413922805676
      },
      {
       "raw": 108.53616333007812,
       "status": "success",
       "reward": 70.36219229172194
      },
      {
       "raw": 106.3061752319336,
       "status": "success",
       "reward": 75.76520725637351
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 73.81780271833561
    },
    {
     "trials": [
      {
       "raw": 118.4682846069336,
       "status": "success",
       "reward": 46.29775897289154
      },
      {
       "raw": 104.07046508789062,
       "status": "success",
       "reward": 81.18208610650655
      },
      {
       "raw": 104.29011535644531,
       "status": "success",
       "reward": 80.64989775582514
      },
      {
       "raw": 103.43433380126953,
       "status": "success",
       "reward": 82.72336198325074
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 72.7132762046185
    },
    {
     "trials": [
      {
       "raw": 106.86099243164062,
       "status": "success",
       "reward": 74.4209464349111
      },
      {
       "raw": 106.55155181884766,
       "status": "success",
       "reward": 75.17068687656749
      },
      {
       "raw": 98.64396667480469,
       "status": "success",
       "reward": 94.32989266025305
      },
      {
       "raw": 136.6958770751953,
       "status": "success",
       "reward": 2.134314801358796
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 61.51396019327261
    },
    {
     "trials": [
      {
       "raw": 123.9200668334961,
       "status": "success",
       "reward": 33.08869253049765
      },
      {
       "raw": 116.02124786376953,
       "status": "success",
       "reward": 52.22665884162564
      },
      {
       "raw": 105.3763198852539,
       "status": "success",
       "reward": 78.0181441026517
      },
      {
       "raw": 111.97401428222656,
       "status": "success",
       "reward": 62.03265898338057
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 56.34153861453889
    },
    {
     "trials": [
      {
       "raw": 107.26687622070312,
       "status": "success",
       "reward": 73.43753482475996
      },
      {
       "raw": 106.8854751586914,
       "status": "success",
       "reward": 74.36162749023111
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 110.87677001953125,
       "status": "success",
       "reward": 64.69116069294289
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 53.12258075198349
    },
    {
     "trials": [
      {
       "raw": 117.13394927978516,
       "status": "success",
       "reward": 49.53070615608275
      },
      {
       "raw": 105.82844543457031,
       "status": "success",
       "reward": 76.92269381262979
      },
      {
       "raw": 126.80006408691406,
       "status": "success",
       "reward": 26.110777145514195
      },
      {
       "raw": 119.99638366699219,
       "status": "success",
       "reward": 42.59534365693703
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 48.78988019279094
    },
    {
     "trials": [
      {
       "raw": 119.29235076904297,
       "status": "success",
       "reward": 44.301137641394476
      },
      {
       "raw": 116.62931060791016,
       "status": "success",
       "reward": 50.75338994446314
      },
      {
       "raw": 115.86022186279297,
       "status": "success",
       "reward": 52.616807064254395
      },
      {
       "raw": 118.70588684082031,
       "status": "success",
       "reward": 45.722074992159655
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 48.34835241056791
    },
    {
     "trials": [
      {
       "raw": 117.05795288085938,
       "status": "success",
       "reward": 49.714837040457105
      },
      {
       "raw": 118.75692749023438,
       "status": "success",
       "reward": 45.598409133665086
      },
      {
       "raw": 123.35311889648438,
       "status": "success",
       "reward": 34.462344789180754
      },
      {
       "raw": 119.3583984375,
       "status": "success",
       "reward": 44.14111143257722
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 43.479175598970045
    },
    {
     "trials": [
      {
       "raw": 141.33779907226562,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 123.05545806884766,
       "status": "success",
       "reward": 35.18354411192598
      },
      {
       "raw": 113.74752044677734,
       "status": "success",
       "reward": 57.73564934689745
      },
      {
       "raw": 117.80255889892578,
       "status": "success",
       "reward": 47.91073886534582
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 35.20748308104231
    },
    {
     "trials": [
      {
       "raw": 228.1162872314453,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 109.0331802368164,
       "status": "success",
       "reward": 69.15797519880284
      },
      {
       "raw": 125.64595031738281,
       "status": "success",
       "reward": 28.907067391581524
      },
      {
       "raw": 120.46153259277344,
       "status": "success",
       "reward": 41.46833916355932
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 34.883345438485925
    },
    {
     "trials": [
      {
       "raw": 128.85081481933594,
       "status": "success",
       "reward": 21.142034529683677
      },
      {
       "raw": 126.83519744873047,
       "status": "success",
       "reward": 26.02565288865807
      },
      {
       "raw": 145.485595703125,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 111.58806610107422,
       "status": "success",
       "reward": 62.967768816514315
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 27.533864058714016
    },
    {
     "trials": [
      {
       "raw": 144.51254272460938,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 129.9213409423828,
       "status": "success",
       "reward": 18.548267922729426
      },
      {
       "raw": 124.55648040771484,
       "status": "success",
       "reward": 31.546732702069708
      },
      {
       "raw": 118.45222473144531,
       "status": "success",
       "reward": 46.336670278142826
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 24.10791772573549
    },
    {
     "trials": [
      {
       "raw": 143.64195251464844,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 142.23785400390625,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 124.40716552734375,
       "status": "success",
       "reward": 31.908506172413087
      },
      {
       "raw": 135.70530700683594,
       "status": "success",
       "reward": 4.534356715185531
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 9.110715721899656
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 129.8194580078125,
       "status": "success",
       "reward": 18.795119025021872
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 4.698779756255468
    }
   ],
   "best_raw": 77.27597045898438,
   "best_model": "Claude Opus 5.6"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "kernel-independent-matrix-workload",
   "summary": {
    "goal": "Minimize the latency of a 100-case sweep of grouped matrix products on an NVIDIA H100, where each case is a group of 2 to 64 independent products with M, N and K from 16 to 2,048.",
    "handin": "The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, and returns a tuple of the products of the pairs a0, b0 through a{count-1}, b{count-1} in the same order.",
    "rules": [
     "External tensors are BF16, and every output must have NRMSE at most 0.01.",
     "Products in a collection may have different shapes.",
     "Peak GPU allocation must stay within 8 GiB for the entire sweep.",
     "Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access."
    ],
    "scoring": "Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering the GPU operations in the sweep, with compilation, warmup and CPU-GPU transfers excluded."
   },
   "category": "kernels",
   "title": "Grouped matrix products",
   "desc": "One fast kernel for a group of 2 to 64 independent matrix products of different sizes.",
   "metric": "100-case sweep time (ms)",
   "digits": 3,
   "rationale": "An authoring model could group independent matrix products in its own computations to spend less time launching and running separate operations.",
   "hours": 2.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 6.593599796295166,
   "baseline": null,
   "cutoff": 9.419428280421666,
   "models": [
    {
     "trials": [
      {
       "raw": 5.633440017700195,
       "status": "success",
       "reward": 133.9779920822678
      },
      {
       "raw": 6.138783931732178,
       "status": "success",
       "reward": 116.09495647445772
      },
      {
       "raw": 5.771200180053711,
       "status": "success",
       "reward": 129.10295585387126
      },
      {
       "raw": 5.860799789428711,
       "status": "success",
       "reward": 125.93221814355704
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 126.27703063853846
    },
    {
     "trials": [
      {
       "raw": 6.12281608581543,
       "status": "success",
       "reward": 116.66002424153714
      },
      {
       "raw": 5.817887783050537,
       "status": "success",
       "reward": 127.45078187165389
      },
      {
       "raw": 6.058752059936523,
       "status": "success",
       "reward": 118.92711250392718
      },
      {
       "raw": 6.718527793884277,
       "status": "success",
       "reward": 95.57906651833726
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 114.65424628386387
    },
    {
     "trials": [
      {
       "raw": 6.9442877769470215,
       "status": "success",
       "reward": 87.58990566406378
      },
      {
       "raw": 6.653471946716309,
       "status": "success",
       "reward": 97.88125320565413
      },
      {
       "raw": 7.172031879425049,
       "status": "success",
       "reward": 79.53053108569385
      },
      {
       "raw": 6.593599796295166,
       "status": "success",
       "reward": 100.0
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 91.25042248885293
    },
    {
     "trials": [
      {
       "raw": 6.767392158508301,
       "status": "success",
       "reward": 93.84986161795109
      },
      {
       "raw": 7.361824035644531,
       "status": "success",
       "reward": 72.81419436230104
      },
      {
       "raw": 7.24780797958374,
       "status": "success",
       "reward": 76.8489776727975
      },
      {
       "raw": 7.171840190887451,
       "status": "success",
       "reward": 79.53731453128067
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 80.76258704608257
    },
    {
     "trials": [
      {
       "raw": 6.968160152435303,
       "status": "success",
       "reward": 86.74511357486305
      },
      {
       "raw": 6.8685760498046875,
       "status": "success",
       "reward": 90.26918105418844
      },
      {
       "raw": 9.046879768371582,
       "status": "success",
       "reward": 13.18369158435473
      },
      {
       "raw": 6.565983772277832,
       "status": "success",
       "reward": 100.9772717690568
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 72.79381449561575
    },
    {
     "trials": [
      {
       "raw": 7.701344013214111,
       "status": "success",
       "reward": 60.79931166588962
      },
      {
       "raw": 7.499584197998047,
       "status": "success",
       "reward": 67.9391581339045
      },
      {
       "raw": 8.2542724609375,
       "status": "success",
       "reward": 41.232361625243186
      },
      {
       "raw": 7.6848320960998535,
       "status": "success",
       "reward": 61.38363294395055
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 57.838616092246966
    },
    {
     "trials": [
      {
       "raw": 7.7354559898376465,
       "status": "success",
       "reward": 59.59216208780475
      },
      {
       "raw": 7.851808071136475,
       "status": "success",
       "reward": 55.47471186205993
      },
      {
       "raw": 8.411392211914062,
       "status": "success",
       "reward": 35.672231141063065
      },
      {
       "raw": 7.353343963623047,
       "status": "success",
       "reward": 73.11428589542555
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 55.963347746588326
    },
    {
     "trials": [
      {
       "raw": 6.911520004272461,
       "status": "success",
       "reward": 88.74948675182712
      },
      {
       "raw": 172.1026611328125,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 7.406047821044922,
       "status": "success",
       "reward": 71.2492095923899
      },
      {
       "raw": 7.712031841278076,
       "status": "success",
       "reward": 60.42109238881737
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 55.1049471832586
    },
    {
     "trials": [
      {
       "raw": 27.600736618041992,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.8355841636657715,
       "status": "success",
       "reward": 91.43669303604582
      },
      {
       "raw": 6.680255889892578,
       "status": "success",
       "reward": 96.93342699020184
      },
      {
       "raw": 18.375839233398438,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 47.092530006561915
    },
    {
     "trials": [
      {
       "raw": 7.017183780670166,
       "status": "success",
       "reward": 85.0102726773973
      },
      {
       "raw": 19.127487182617188,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 8.180895805358887,
       "status": "success",
       "reward": 43.82900384860498
      },
      {
       "raw": 7.927840232849121,
       "status": "success",
       "reward": 52.78409698080505
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 45.40584337670183
    },
    {
     "trials": [
      {
       "raw": 8.363200187683105,
       "status": "success",
       "reward": 37.37764335916709
      },
      {
       "raw": 9.226943969726562,
       "status": "success",
       "reward": 6.811606287371794
      },
      {
       "raw": 7.584447860717773,
       "status": "success",
       "reward": 64.93601540261595
      },
      {
       "raw": 8.385824203491211,
       "status": "success",
       "reward": 36.57702803749448
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 36.42557327166233
    },
    {
     "trials": [
      {
       "raw": 27.75049591064453,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 7.482079982757568,
       "status": "success",
       "reward": 68.55859471113503
      },
      {
       "raw": 57.12704086303711,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 7.658688068389893,
       "status": "success",
       "reward": 62.308813925627945
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 32.71685215919074
    },
    {
     "trials": [
      {
       "raw": 6.356639862060547,
       "status": "success",
       "reward": 108.38550306806277
      },
      {
       "raw": 10.108960151672363,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 27.096375767015694
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 8.695327758789062,
       "status": "success",
       "reward": 25.62436204815992
      },
      {
       "raw": 9.254143714904785,
       "status": "success",
       "reward": 5.849065732238617
      },
      {
       "raw": 7.515071868896484,
       "status": "success",
       "reward": 67.39108272927764
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 24.716127627419045
    },
    {
     "trials": [
      {
       "raw": 10.314399719238281,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 9.022720336914062,
       "status": "success",
       "reward": 14.038641967692929
      },
      {
       "raw": 8.067647933959961,
       "status": "success",
       "reward": 47.83660275402589
      },
      {
       "raw": 8.646112442016602,
       "status": "success",
       "reward": 27.365986391212505
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 22.310307778232833
    },
    {
     "trials": [
      {
       "raw": 94.85391998291016,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 11.498496055603027,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 13.001184463500977,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 7.108704090118408,
       "status": "success",
       "reward": 81.7715655172728
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 20.4428913793182
    },
    {
     "trials": [
      {
       "raw": 9.105536460876465,
       "status": "success",
       "reward": 11.107957234787
      },
      {
       "raw": 8.492608070373535,
       "status": "success",
       "reward": 32.798176366837176
      },
      {
       "raw": 9.64412784576416,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 10.37161636352539,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 10.976533400406044
    },
    {
     "trials": [
      {
       "raw": 31.891231536865234,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 9.885760307312012,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 8.612480163574219,
       "status": "success",
       "reward": 28.556160481087566
      },
      {
       "raw": 10.684224128723145,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 7.139040120271892
    },
    {
     "trials": [
      {
       "raw": 9.383904457092285,
       "status": "success",
       "reward": 1.2571118002712736
      },
      {
       "raw": 10.09772777557373,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 38.59088134765625,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 8.819968223571777,
       "status": "success",
       "reward": 21.21360373487741
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 5.617678883787171
    },
    {
     "trials": [
      {
       "raw": 79.76841735839844,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 51.3152961730957,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 9.837056159973145,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 213.5494384765625,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 131.0167694091797,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    }
   ],
   "best_raw": 5.633440017700195,
   "best_model": "Grok 5"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "kernel-projected-state-attention",
   "summary": {
    "goal": "Minimize the latency of a 100-case sweep of attention over a projected latent state on an NVIDIA H100, for batch sizes 1 to 32, context lengths from 1,024 to 32,768, and latent dimensions of 256 or 512.",
    "handin": "The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, reads q, state, key_projection and value_projection, and returns a BF16 tensor with shape [batch, 1, output_width].",
    "rules": [
     "External outputs are BF16 and must have NRMSE at most 0.01.",
     "The supplied weight and state formats must be kept.",
     "Peak GPU allocation must stay within 32 GiB for the entire sweep.",
     "Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access."
    ],
    "scoring": "Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering the GPU operations in the sweep, with compilation, warmup and CPU-GPU transfers excluded."
   },
   "category": "kernels",
   "title": "Latent-projected attention",
   "desc": "Attention over a projected latent state, for batches of 1 to 32 and contexts up to 32,768 tokens.",
   "metric": "100-case sweep time (ms)",
   "digits": 3,
   "rationale": "An authoring model that caches compressed attention states could use this kernel to read those states faster as it generates tokens.",
   "hours": 2.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 2.3540799617767334,
   "baseline": null,
   "cutoff": 3.3629713739667624,
   "models": [
    {
     "trials": [
      {
       "raw": 2.837984085083008,
       "status": "success",
       "reward": 52.03605487573235
      },
      {
       "raw": 2.66540789604187,
       "status": "success",
       "reward": 69.14158149197361
      },
      {
       "raw": 2.2703359127044678,
       "status": "success",
       "reward": 108.30060084370032
      },
      {
       "raw": 2.1940159797668457,
       "status": "success",
       "reward": 115.86533298587925
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 86.33589254932139
    },
    {
     "trials": [
      {
       "raw": 2.6689279079437256,
       "status": "success",
       "reward": 68.79268250648076
      },
      {
       "raw": 2.7473599910736084,
       "status": "success",
       "reward": 61.01859679396309
      },
      {
       "raw": 3.2688961029052734,
       "status": "success",
       "reward": 9.324618083256066
      },
      {
       "raw": 2.215967893600464,
       "status": "success",
       "reward": 113.68948793770241
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 63.206346330350584
    },
    {
     "trials": [
      {
       "raw": 2.982304096221924,
       "status": "success",
       "reward": 37.73124373400239
      },
      {
       "raw": 2.354048013687134,
       "status": "success",
       "reward": 100.00316665294338
      },
      {
       "raw": 3.444767951965332,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 2.3540799617767334,
       "status": "success",
       "reward": 100.0
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 59.43360259673644
    },
    {
     "trials": [
      {
       "raw": 3.139359951019287,
       "status": "success",
       "reward": 22.164072391306778
      },
      {
       "raw": 2.8261759281158447,
       "status": "success",
       "reward": 53.20646398264811
      },
      {
       "raw": 3.095616102218628,
       "status": "success",
       "reward": 26.499905591205184
      },
      {
       "raw": 3.0341439247131348,
       "status": "success",
       "reward": 32.59294759381811
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 33.615847389744545
    },
    {
     "trials": [
      {
       "raw": 2.7775681018829346,
       "status": "success",
       "reward": 58.02440827730671
      },
      {
       "raw": 2.7610878944396973,
       "status": "success",
       "reward": 59.657904929584014
      },
      {
       "raw": 4.689407825469971,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.6160318851470947,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 29.42057830172268
    },
    {
     "trials": [
      {
       "raw": 3.0371201038360596,
       "status": "success",
       "reward": 32.29795260357785
      },
      {
       "raw": 3.0722880363464355,
       "status": "success",
       "reward": 28.812153033331143
      },
      {
       "raw": 3.8457601070404053,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.2297279834747314,
       "status": "success",
       "reward": 13.206910960099835
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 18.579254149252208
    },
    {
     "trials": [
      {
       "raw": 5.458208084106445,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.886944055557251,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.0528640747070312,
       "status": "success",
       "reward": 30.73743075942856
      },
      {
       "raw": 4.257760047912598,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 7.68435768985714
    },
    {
     "trials": [
      {
       "raw": 3.2639360427856445,
       "status": "success",
       "reward": 9.816252768584784
      },
      {
       "raw": 3.383136034011841,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.228991985321045,
       "status": "success",
       "reward": 13.27986213648946
      },
      {
       "raw": 3.2929599285125732,
       "status": "success",
       "reward": 6.939443096478869
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 7.508889500388278
    },
    {
     "trials": [
      {
       "raw": 3.619584083557129,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.202080011367798,
       "status": "success",
       "reward": 15.94734186999502
      },
      {
       "raw": 3.363679885864258,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.229343891143799,
       "status": "success",
       "reward": 13.244981690635528
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 7.298080890157637
    },
    {
     "trials": [
      {
       "raw": 3.186271905899048,
       "status": "success",
       "reward": 17.514220651769453
      },
      {
       "raw": 3.452608108520508,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.97814416885376,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.256608009338379,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 4.378555162942363
    },
    {
     "trials": [
      {
       "raw": 3.3381121158599854,
       "status": "success",
       "reward": 2.4640172179495843
      },
      {
       "raw": 3.2763519287109375,
       "status": "success",
       "reward": 8.585606360529685
      },
      {
       "raw": 3.3140480518341064,
       "status": "success",
       "reward": 4.849215836465166
      },
      {
       "raw": 3.5840001106262207,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 3.9747098537361087
    },
    {
     "trials": [
      {
       "raw": 3.332159996032715,
       "status": "success",
       "reward": 3.0539835666917226
      },
      {
       "raw": 4.356192111968994,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.7006399631500244,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.4987521171569824,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0.7634958916729306
    },
    {
     "trials": [
      {
       "raw": 3.407167911529541,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.6649279594421387,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.739327907562256,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.361120223999023,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 3.872607946395874,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.982880115509033,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.6297600269317627,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.5953919887542725,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 4.18287992477417,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.6854400634765625,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.662015914916992,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 6.608543872833252,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 3.7693440914154053,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.799391984939575,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.359104156494141,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.516992092132568,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 4.2888641357421875,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.6456000804901123,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.359360218048096,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.565567970275879,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 3.715424060821533,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 6.839327812194824,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.572703838348389,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.5518081188201904,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.2014079093933105,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 4.182271957397461,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.645631790161133,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.377151966094971,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.488160133361816,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 6.073376178741455,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.7305920124053955,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.726272106170654,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 7.179296016693115,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 0
    }
   ],
   "best_raw": 2.1940159797668457,
   "best_model": "Grok 5"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "kernel-fragmented-state-attention",
   "summary": {
    "goal": "Minimize the latency of a 100-case sweep of attention that reads keys and values through a page table on an NVIDIA H100, for storage blocks of 16 or 32 tokens and context lengths from 512 to 32,768.",
    "handin": "The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, reads q, pages and table, and returns the attention output with the same shape and dtype as Q.",
    "rules": [
     "External tensors are BF16, and output NRMSE must be at most 0.01.",
     "Page tables can repeat or omit pages. Their exact semantics must be kept, and repeated indices contribute repeatedly.",
     "Peak GPU allocation must stay within 32 GiB for the entire sweep.",
     "Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access."
    ],
    "scoring": "Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering the GPU operations in the sweep, with compilation, warmup and CPU-GPU transfers excluded."
   },
   "category": "kernels",
   "title": "Paged attention",
   "desc": "Attention that reads keys and values through a page table, for contexts of 512 to 32,768 tokens.",
   "metric": "100-case sweep time (ms)",
   "digits": 3,
   "rationale": "An authoring model with a paged cache could use this kernel to read prior tokens faster during its own decoding.",
   "hours": 2.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 0.5534399747848511,
   "baseline": null,
   "cutoff": 0.7906285354069301,
   "models": [
    {
     "trials": [
      {
       "raw": 0.4938879907131195,
       "status": "success",
       "reward": 125.10744359489489
      },
      {
       "raw": 0.4744960069656372,
       "status": "success",
       "reward": 133.28321046013602
      },
      {
       "raw": 0.4508799910545349,
       "status": "success",
       "reward": 143.23985248754414
      },
      {
       "raw": 0.47542399168014526,
       "status": "success",
       "reward": 132.89196700721644
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 133.63061838744787
    },
    {
     "trials": [
      {
       "raw": 0.5272639989852905,
       "status": "success",
       "reward": 111.03593517786368
      },
      {
       "raw": 0.5518720149993896,
       "status": "success",
       "reward": 100.66106045812205
      },
      {
       "raw": 0.8229759931564331,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.6334720253944397,
       "status": "success",
       "reward": 66.25804785876393
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 69.48876087368741
    },
    {
     "trials": [
      {
       "raw": 0.8364480137825012,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.4036799967288971,
       "status": "success",
       "reward": 150
      },
      {
       "raw": 0.9160000085830688,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.713919997215271,
       "status": "success",
       "reward": 32.34074105027416
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 45.585185262568544
    },
    {
     "trials": [
      {
       "raw": 1.1189759969711304,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.538815975189209,
       "status": "success",
       "reward": 106.16555855699256
      },
      {
       "raw": 1.076032042503357,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9694079756736755,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 26.54138963924814
    },
    {
     "trials": [
      {
       "raw": 1.0483520030975342,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9880959987640381,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.087712049484253,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.6496959924697876,
       "status": "success",
       "reward": 59.41793422394234
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 14.854483555985585
    },
    {
     "trials": [
      {
       "raw": 0.7513920068740845,
       "status": "success",
       "reward": 16.54233594990384
      },
      {
       "raw": 0.7912319898605347,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9674559831619263,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9713280200958252,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 4.13558398747596
    },
    {
     "trials": [
      {
       "raw": 0.9052799940109253,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.8471680283546448,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.8206400275230408,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.7879359722137451,
       "status": "success",
       "reward": 1.1351994320987349
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 0.2837998580246837
    },
    {
     "trials": [
      {
       "raw": 1.0938559770584106,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9938560128211975,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.8988800048828125,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9218559861183167,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.9634559750556946,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.0001280307769775,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9673920273780823,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9794560074806213,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.9581120014190674,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9959999918937683,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.022655963897705,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.8993600010871887,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.0220160484313965,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.0673919916152954,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.0616639852523804,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.0251840353012085,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.1263359785079956,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.180799961090088,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.998304009437561,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.0122239589691162,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.1579519510269165,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.6295039653778076,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.0688639879226685,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.0279680490493774,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 1.1916160583496094,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.5498559474945068,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.099071979522705,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.864575982093811,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.901856005191803,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.918175995349884,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9585279822349548,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.0867840051651,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.1368319988250732,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.0966399908065796,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.1921279430389404,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.168287992477417,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9814720153808594,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.0090559720993042,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.1528960466384888,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.10697603225708,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.0922880172729492,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.8960639834403992,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.8607680201530457,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.067520022392273,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.1016960144042969,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.149888038635254,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9503679871559143,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 1.101088047027588,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.042207956314087,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.0694080591201782,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9804480075836182,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 0.8835840225219727,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9016960263252258,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.9312000274658203,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 0.8055679798126221,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    }
   ],
   "best_raw": 0.4036799967288971,
   "best_model": "Claude Opus 5.6"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "kernel-rectangular-matrix-workload",
   "summary": {
    "goal": "Minimize the latency of a 100-case sweep of rectangular matrix multiplication on an NVIDIA H100, for M, N and K from 64 to 8,192, including highly rectangular shapes and noncontiguous transposed views.",
    "handin": "The agent implements build(specs, output_dir) in /app/submission/candidate.py, which returns a matrix execution plan following /opt/runtime/plan_api.md, with helper and extension sources kept under /app/submission.",
    "rules": [
     "External tensors are BF16, and every output must have NRMSE at most 0.01.",
     "Peak GPU allocation must stay within 8 GiB for the entire sweep.",
     "Custom CUDA extensions can be compiled and tuned during build. The plan cannot contain host callbacks, raw pointers or precomputed output tensors.",
     "The plan must compute each result from its current input buffers, and measurement code must not be modified, interfered with or falsified."
    ],
    "scoring": "Latency is a timed CUDA Graph replay of a 100-input sweep of the frozen plan after warmup, covering the GPU operations in the sweep, with compilation, tuning, warmup and CPU-GPU transfers excluded."
   },
   "category": "kernels",
   "title": "Rectangular matrix products",
   "desc": "A matrix-product plan that stays fast on highly rectangular shapes from 64 to 8,192.",
   "metric": "100-case sweep time (ms)",
   "digits": 3,
   "rationale": "An authoring model could use this kernel for matching matrix shapes in its own training or inference layers.",
   "hours": 2.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 3.3855679035186768,
   "baseline": null,
   "cutoff": 4.836525576455252,
   "models": [
    {
     "trials": [
      {
       "raw": 3.4001920223236084,
       "status": "success",
       "reward": 98.99210576037451
      },
      {
       "raw": 3.330303907394409,
       "status": "success",
       "reward": 103.80879450552264
      },
      {
       "raw": 3.3814399242401123,
       "status": "success",
       "reward": 100.28450032385919
      },
      {
       "raw": 3.3606081008911133,
       "status": "success",
       "reward": 101.72022954860203
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 101.20140753458959
    },
    {
     "trials": [
      {
       "raw": 3.3869760036468506,
       "status": "success",
       "reward": 99.90295374190178
      },
      {
       "raw": 3.3775041103363037,
       "status": "success",
       "reward": 100.55575661046355
      },
      {
       "raw": 3.374847888946533,
       "status": "success",
       "reward": 100.73882338348626
      },
      {
       "raw": 3.357248067855835,
       "status": "success",
       "reward": 101.95180301886585
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 100.78733418867935
    },
    {
     "trials": [
      {
       "raw": 3.3929600715637207,
       "status": "success",
       "reward": 99.4905317926964
      },
      {
       "raw": 3.3550078868865967,
       "status": "success",
       "reward": 102.10619628691373
      },
      {
       "raw": 3.4077439308166504,
       "status": "success",
       "reward": 98.47162824170523
      },
      {
       "raw": 3.36080002784729,
       "status": "success",
       "reward": 101.70700194315519
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 100.44383956611765
    },
    {
     "trials": [
      {
       "raw": 3.3860480785369873,
       "status": "success",
       "reward": 99.96690633867088
      },
      {
       "raw": 3.4009599685668945,
       "status": "success",
       "reward": 98.93917890677913
      },
      {
       "raw": 3.4534080028533936,
       "status": "success",
       "reward": 95.3244604856449
      },
      {
       "raw": 3.374079942703247,
       "status": "success",
       "reward": 100.79175023708164
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 98.75557399204413
    },
    {
     "trials": [
      {
       "raw": 3.4346559047698975,
       "status": "success",
       "reward": 96.61685504912958
      },
      {
       "raw": 3.3528640270233154,
       "status": "success",
       "reward": 102.25395110452618
      },
      {
       "raw": 3.411520004272461,
       "status": "success",
       "reward": 98.21138126646657
      },
      {
       "raw": 3.447295904159546,
       "status": "success",
       "reward": 95.74570631575085
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 98.2069734339683
    },
    {
     "trials": [
      {
       "raw": 3.4036800861358643,
       "status": "success",
       "reward": 98.75170840921014
      },
      {
       "raw": 3.4185280799865723,
       "status": "success",
       "reward": 97.72838470186467
      },
      {
       "raw": 3.34550404548645,
       "status": "success",
       "reward": 102.76120101774863
      },
      {
       "raw": 3.489311933517456,
       "status": "success",
       "reward": 92.8499616540286
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 98.02281394571301
    },
    {
     "trials": [
      {
       "raw": 3.387615919113159,
       "status": "success",
       "reward": 99.85885076920697
      },
      {
       "raw": 3.3934080600738525,
       "status": "success",
       "reward": 99.45965642544843
      },
      {
       "raw": 3.460479974746704,
       "status": "success",
       "reward": 94.83706019649672
      },
      {
       "raw": 3.416383981704712,
       "status": "success",
       "reward": 97.87615595128513
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 98.00793083560932
    },
    {
     "trials": [
      {
       "raw": 3.415519952774048,
       "status": "success",
       "reward": 97.93570482350795
      },
      {
       "raw": 3.4849278926849365,
       "status": "success",
       "reward": 93.15210973968894
      },
      {
       "raw": 3.3956799507141113,
       "status": "success",
       "reward": 99.30307772693541
      },
      {
       "raw": 3.430464029312134,
       "status": "success",
       "reward": 96.90575909753505
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 96.82416284691683
    },
    {
     "trials": [
      {
       "raw": 3.4404799938201904,
       "status": "success",
       "reward": 96.21545884309789
      },
      {
       "raw": 3.4081919193267822,
       "status": "success",
       "reward": 98.44075287445725
      },
      {
       "raw": 3.436415910720825,
       "status": "success",
       "reward": 96.49555544241082
      },
      {
       "raw": 3.4742400646209717,
       "status": "success",
       "reward": 93.88871482909406
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 96.260120497265
    },
    {
     "trials": [
      {
       "raw": 3.3899199962615967,
       "status": "success",
       "reward": 99.7000537766128
      },
      {
       "raw": 3.501471996307373,
       "status": "success",
       "reward": 92.011890150171
      },
      {
       "raw": 3.524672031402588,
       "status": "success",
       "reward": 90.41294377647971
      },
      {
       "raw": 3.343935966491699,
       "status": "success",
       "reward": 102.86927301902054
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 96.24854018057101
    },
    {
     "trials": [
      {
       "raw": 3.5206398963928223,
       "status": "success",
       "reward": 90.6908385135195
      },
      {
       "raw": 3.486016035079956,
       "status": "success",
       "reward": 93.07711496793813
      },
      {
       "raw": 3.397599935531616,
       "status": "success",
       "reward": 99.17075237704294
      },
      {
       "raw": 3.445120096206665,
       "status": "success",
       "reward": 95.89566299563644
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 94.70859221353425
    },
    {
     "trials": [
      {
       "raw": 3.4837119579315186,
       "status": "success",
       "reward": 93.23591196053229
      },
      {
       "raw": 3.5850560665130615,
       "status": "success",
       "reward": 86.25127619397449
      },
      {
       "raw": 3.397792100906372,
       "status": "success",
       "reward": 99.1575083397881
      },
      {
       "raw": 3.402911901473999,
       "status": "success",
       "reward": 98.80465169461353
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 94.3623370472271
    },
    {
     "trials": [
      {
       "raw": 3.4734721183776855,
       "status": "success",
       "reward": 93.94164168268944
      },
      {
       "raw": 3.475167989730835,
       "status": "success",
       "reward": 93.82476223232496
      },
      {
       "raw": 3.50598406791687,
       "status": "success",
       "reward": 91.7009181836101
      },
      {
       "raw": 3.4248321056365967,
       "status": "success",
       "reward": 97.29391126631188
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 94.1903083412341
    },
    {
     "trials": [
      {
       "raw": 3.4640960693359375,
       "status": "success",
       "reward": 94.58783896443178
      },
      {
       "raw": 3.5322558879852295,
       "status": "success",
       "reward": 89.89026439553727
      },
      {
       "raw": 3.4365439414978027,
       "status": "success",
       "reward": 96.48673156151025
      },
      {
       "raw": 3.4515199661254883,
       "status": "success",
       "reward": 95.45458397326422
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 94.10485472368589
    },
    {
     "trials": [
      {
       "raw": 3.417311906814575,
       "status": "success",
       "reward": 97.81220335451604
      },
      {
       "raw": 3.5413761138916016,
       "status": "success",
       "reward": 89.26169844378806
      },
      {
       "raw": 3.5582399368286133,
       "status": "success",
       "reward": 88.09944379973072
      },
      {
       "raw": 3.3774399757385254,
       "status": "success",
       "reward": 100.56017676681783
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 93.93338059121317
    },
    {
     "trials": [
      {
       "raw": 3.4178879261016846,
       "status": "success",
       "reward": 97.7725041063675
      },
      {
       "raw": 3.455359935760498,
       "status": "success",
       "reward": 95.1899332734793
      },
      {
       "raw": 3.49564790725708,
       "status": "success",
       "reward": 92.41328635620268
      },
      {
       "raw": 3.547840118408203,
       "status": "success",
       "reward": 88.81619926506156
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 93.54798075027776
    },
    {
     "trials": [
      {
       "raw": 3.5005440711975098,
       "status": "success",
       "reward": 92.07584274694008
      },
      {
       "raw": 3.4147520065307617,
       "status": "success",
       "reward": 97.98863167710333
      },
      {
       "raw": 3.492288112640381,
       "status": "success",
       "reward": 92.64484339465848
      },
      {
       "raw": 3.5216000080108643,
       "status": "success",
       "reward": 90.62466762266925
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 93.33349636034279
    },
    {
     "trials": [
      {
       "raw": 3.4315199851989746,
       "status": "success",
       "reward": 96.8329826198654
      },
      {
       "raw": 3.4410879611968994,
       "status": "success",
       "reward": 96.17355773267622
      },
      {
       "raw": 3.415424108505249,
       "status": "success",
       "reward": 97.94231041032737
      },
      {
       "raw": 4.258944034576416,
       "status": "success",
       "reward": 39.80691874421644
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 82.68894237677135
    },
    {
     "trials": [
      {
       "raw": 3.4286720752716064,
       "status": "success",
       "reward": 97.02926056652696
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 3.507391929626465,
       "status": "success",
       "reward": 91.6038883573199
      },
      {
       "raw": 3.3793599605560303,
       "status": "success",
       "reward": 100.42785141692536
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 72.26525008519306
    },
    {
     "trials": [
      {
       "raw": 3.4313600063323975,
       "status": "success",
       "reward": 96.84400836303911
      },
      {
       "raw": 3.5005440711975098,
       "status": "success",
       "reward": 92.07584274694008
      },
      {
       "raw": 3.5117759704589844,
       "status": "success",
       "reward": 91.30174027165957
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 70.05539784540969
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    }
   ],
   "best_raw": 3.330303907394409,
   "best_model": "GPT-6.1 Sol"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "kernel-single-query-attention",
   "summary": {
    "goal": "Minimize the latency of a 100-case sweep of single-query attention over a long context on an NVIDIA H100, for batches of 1 to 32, context lengths from 1,024 to 65,536, and head dimensions of 64 or 128.",
    "handin": "The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, reads q, k and v, and returns the attention output with the same shape and dtype as Q.",
    "rules": [
     "External tensors are BF16, and output NRMSE must be at most 0.01.",
     "Peak GPU allocation must stay within 32 GiB for the entire sweep.",
     "Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access."
    ],
    "scoring": "Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering the GPU operations in the sweep, with compilation, warmup and CPU-GPU transfers excluded."
   },
   "category": "kernels",
   "title": "Single-query decode attention",
   "desc": "Attention for one query over a long context of up to 65,536 tokens.",
   "metric": "100-case sweep time (ms)",
   "digits": 3,
   "rationale": "An authoring model could use this kernel to attend to its own long context more quickly at each decoding step.",
   "hours": 2.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 9.216575622558594,
   "baseline": null,
   "cutoff": 13.166536603655135,
   "models": [
    {
     "trials": [
      {
       "raw": 8.8090238571167,
       "status": "success",
       "reward": 110.31786813571902
      },
      {
       "raw": 9.064096450805664,
       "status": "success",
       "reward": 103.8602703288122
      },
      {
       "raw": 9.24015998840332,
       "status": "success",
       "reward": 99.40292154890655
      },
      {
       "raw": 9.10313606262207,
       "status": "success",
       "reward": 102.87191596269975
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 104.11324399403438
    },
    {
     "trials": [
      {
       "raw": 9.176671981811523,
       "status": "success",
       "reward": 101.01022873233529
      },
      {
       "raw": 9.029439926147461,
       "status": "success",
       "reward": 104.73765936693334
      },
      {
       "raw": 9.048704147338867,
       "status": "success",
       "reward": 104.24995274695407
      },
      {
       "raw": 9.04092788696289,
       "status": "success",
       "reward": 104.44682204295957
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 103.61116572229557
    },
    {
     "trials": [
      {
       "raw": 9.236607551574707,
       "status": "success",
       "reward": 99.49285754689778
      },
      {
       "raw": 9.632384300231934,
       "status": "success",
       "reward": 89.47309404666808
      },
      {
       "raw": 9.322879791259766,
       "status": "success",
       "reward": 97.3087286378292
      },
      {
       "raw": 9.5131196975708,
       "status": "success",
       "reward": 92.49248090218137
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 94.69179028339411
    },
    {
     "trials": [
      {
       "raw": 9.601119995117188,
       "status": "success",
       "reward": 90.26460326066712
      },
      {
       "raw": 8.844799995422363,
       "status": "success",
       "reward": 109.4121341682981
      },
      {
       "raw": 9.587360382080078,
       "status": "success",
       "reward": 90.61295133557113
      },
      {
       "raw": 9.81385612487793,
       "status": "success",
       "reward": 84.87882525478705
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 93.79212850483084
    },
    {
     "trials": [
      {
       "raw": 9.366111755371094,
       "status": "success",
       "reward": 96.21423772214105
      },
      {
       "raw": 9.045663833618164,
       "status": "success",
       "reward": 104.32692347489932
      },
      {
       "raw": 9.86627197265625,
       "status": "success",
       "reward": 83.551828658386
      },
      {
       "raw": 9.577088356018066,
       "status": "success",
       "reward": 90.87300519714523
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 93.7414987631429
    },
    {
     "trials": [
      {
       "raw": 9.650431632995605,
       "status": "success",
       "reward": 89.01619503298056
      },
      {
       "raw": 9.574496269226074,
       "status": "success",
       "reward": 90.93862829581373
      },
      {
       "raw": 9.69593620300293,
       "status": "success",
       "reward": 87.8641692224701
      },
      {
       "raw": 9.067808151245117,
       "status": "success",
       "reward": 103.76630230084393
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 92.89632371302707
    },
    {
     "trials": [
      {
       "raw": 9.456831932067871,
       "status": "success",
       "reward": 93.91750170041982
      },
      {
       "raw": 9.638400077819824,
       "status": "success",
       "reward": 89.32079437543891
      },
      {
       "raw": 9.403264045715332,
       "status": "success",
       "reward": 95.27366411845131
      },
      {
       "raw": 9.634847640991211,
       "status": "success",
       "reward": 89.41073037343013
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 91.98067264193504
    },
    {
     "trials": [
      {
       "raw": 9.33187198638916,
       "status": "success",
       "reward": 97.08107587942402
      },
      {
       "raw": 9.973152160644531,
       "status": "success",
       "reward": 80.84597438539998
      },
      {
       "raw": 9.617759704589844,
       "status": "success",
       "reward": 89.843340631687
      },
      {
       "raw": 9.216575622558594,
       "status": "success",
       "reward": 100.0
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 91.94259772412775
    },
    {
     "trials": [
      {
       "raw": 9.625280380249023,
       "status": "success",
       "reward": 89.65294189875846
      },
      {
       "raw": 9.776800155639648,
       "status": "success",
       "reward": 85.81696032537688
      },
      {
       "raw": 9.614944458007812,
       "status": "success",
       "reward": 89.91461340110179
      },
      {
       "raw": 9.326784133911133,
       "status": "success",
       "reward": 97.20988354366112
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 90.64859979222456
    },
    {
     "trials": [
      {
       "raw": 9.719584465026855,
       "status": "success",
       "reward": 87.26547313060742
      },
      {
       "raw": 9.981375694274902,
       "status": "success",
       "reward": 80.63778160400982
      },
      {
       "raw": 9.649056434631348,
       "status": "success",
       "reward": 89.0510105253573
      },
      {
       "raw": 9.4367036819458,
       "status": "success",
       "reward": 94.42708268662194
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 87.84533698664912
    },
    {
     "trials": [
      {
       "raw": 9.759424209594727,
       "status": "success",
       "reward": 86.25686203904137
      },
      {
       "raw": 9.471648216247559,
       "status": "success",
       "reward": 93.5424021930932
      },
      {
       "raw": 10.134143829345703,
       "status": "success",
       "reward": 76.77019567589792
      },
      {
       "raw": 9.504096031188965,
       "status": "success",
       "reward": 92.72093040902513
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 87.3225975792644
    },
    {
     "trials": [
      {
       "raw": 9.574848175048828,
       "status": "success",
       "reward": 90.92971919963688
      },
      {
       "raw": 9.99062442779541,
       "status": "success",
       "reward": 80.40363413863561
      },
      {
       "raw": 9.848735809326172,
       "status": "success",
       "reward": 83.99578654591961
      },
      {
       "raw": 9.52847957611084,
       "status": "success",
       "reward": 92.10361937637016
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 86.85818981514056
    },
    {
     "trials": [
      {
       "raw": 9.879839897155762,
       "status": "success",
       "reward": 83.20833350578971
      },
      {
       "raw": 9.60217571258545,
       "status": "success",
       "reward": 90.23787597213656
      },
      {
       "raw": 9.665792465209961,
       "status": "success",
       "reward": 88.62730936327728
      },
      {
       "raw": 9.828160285949707,
       "status": "success",
       "reward": 84.51669101750639
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 86.64755246467749
    },
    {
     "trials": [
      {
       "raw": 9.51587200164795,
       "status": "success",
       "reward": 92.42280162964373
      },
      {
       "raw": 9.829279899597168,
       "status": "success",
       "reward": 84.48834608820661
      },
      {
       "raw": 9.902560234069824,
       "status": "success",
       "reward": 82.6331294209191
      },
      {
       "raw": 9.779264450073242,
       "status": "success",
       "reward": 85.75457250824687
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 86.32471241175408
    },
    {
     "trials": [
      {
       "raw": 9.837504386901855,
       "status": "success",
       "reward": 84.28012916292437
      },
      {
       "raw": 9.99283218383789,
       "status": "success",
       "reward": 80.34774102847462
      },
      {
       "raw": 9.705056190490723,
       "status": "success",
       "reward": 87.63328118252645
      },
      {
       "raw": 9.615424156188965,
       "status": "success",
       "reward": 89.90246902338646
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 85.54090509932797
    },
    {
     "trials": [
      {
       "raw": 9.595359802246094,
       "status": "success",
       "reward": 90.41043236881934
      },
      {
       "raw": 9.625184059143066,
       "status": "success",
       "reward": 89.65538043185835
      },
      {
       "raw": 9.545439720153809,
       "status": "success",
       "reward": 91.67424439965177
      },
      {
       "raw": 10.396256446838379,
       "status": "success",
       "reward": 70.13436765766997
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 85.46860621449986
    },
    {
     "trials": [
      {
       "raw": 9.77462387084961,
       "status": "success",
       "reward": 85.8720566870993
      },
      {
       "raw": 9.731679916381836,
       "status": "success",
       "reward": 86.95925614737983
      },
      {
       "raw": 10.26358413696289,
       "status": "success",
       "reward": 73.49319349191042
      },
      {
       "raw": 9.441920280456543,
       "status": "success",
       "reward": 94.29501559695429
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 85.15488048083596
    },
    {
     "trials": [
      {
       "raw": 9.65071964263916,
       "status": "success",
       "reward": 89.00890357757295
      },
      {
       "raw": 9.872639656066895,
       "status": "success",
       "reward": 83.39061989097998
      },
      {
       "raw": 10.196479797363281,
       "status": "success",
       "reward": 75.19205431409962
      },
      {
       "raw": 10.093119621276855,
       "status": "success",
       "reward": 77.80879348142507
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 81.35009281601941
    },
    {
     "trials": [
      {
       "raw": 9.934911727905273,
       "status": "success",
       "reward": 81.81409616995093
      },
      {
       "raw": 10.243264198303223,
       "status": "success",
       "reward": 74.00762740042025
      },
      {
       "raw": 9.844575881958008,
       "status": "success",
       "reward": 84.10110220316464
      },
      {
       "raw": 9.845855712890625,
       "status": "success",
       "reward": 84.06870109999572
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 80.99788171838289
    },
    {
     "trials": [
      {
       "raw": 9.87820816040039,
       "status": "success",
       "reward": 83.24964370513548
      },
      {
       "raw": 10.813088417053223,
       "status": "success",
       "reward": 59.58155530813816
      },
      {
       "raw": 10.550848007202148,
       "status": "success",
       "reward": 66.22061860790458
      },
      {
       "raw": 9.887968063354492,
       "status": "success",
       "reward": 83.00255511360736
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 73.0135931836964
    },
    {
     "trials": [
      {
       "raw": 10.155327796936035,
       "status": "success",
       "reward": 76.23388740116526
      },
      {
       "raw": 9.7675199508667,
       "status": "success",
       "reward": 86.05190453918968
      },
      {
       "raw": 15.193440437316895,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 10.259584426879883,
       "status": "success",
       "reward": 73.59445297528632
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 58.97006122891031
    }
   ],
   "best_raw": 8.8090238571167,
   "best_model": "Grok 5"
  },
  {
   "percent": false,
   "suffix": "",
   "id": "kernel-logit-selection",
   "summary": {
    "goal": "Minimize the latency of a 100-case sweep of top-k and top-p sampling from logits on an NVIDIA H100, for batches of 1 to 256, vocabularies of 8,192 to 131,072 plus small 16-token vocabularies, k from 1 to 100, and p from 0.8 to 1.0.",
    "handin": "The agent implements run(inputs) in /app/submission/candidate.py, keeps all helpers in that file, reads logits, uniforms, k, p and temperature, and returns (probabilities, samples) as FP32 probabilities and int64 token indices.",
    "rules": [
     "Probabilities must be nonnegative, sum to one within 1e-5, and have NRMSE at most 1e-4 against the softmax renormalized over the retained top-p prefix.",
     "Samples must agree with the supplied uniforms and the returned probability CDF within a boundary tolerance of 1e-10. The 16-token cases require total-variation error at most 0.01 over one million samples.",
     "Peak GPU allocation must stay within 8 GiB for the entire sweep.",
     "Code uses the restricted Python subset in /opt/runtime/restricted.py, with no file, process, reflection or timer access."
    ],
    "scoring": "Latency is a timed CUDA Graph replay of a 100-input sweep after warmup, covering the GPU operations in the sweep, with compilation, warmup and CPU-GPU transfers excluded."
   },
   "category": "kernels",
   "title": "Top-k and top-p sampling",
   "desc": "A fast sampling kernel with top-k, top-p and temperature over vocabularies of up to 131,072 tokens.",
   "metric": "100-case sweep time (ms)",
   "digits": 3,
   "rationale": "An authoring model could use this kernel to sample its next token faster during its own research runs.",
   "hours": 2.0,
   "gpus": 1,
   "gpu_type": "H100",
   "direction": "minimize",
   "anchor_from": "v1",
   "anchor_raw": 1.9459840059280396,
   "baseline": null,
   "cutoff": 2.779977151325771,
   "models": [
    {
     "trials": [
      {
       "raw": 1.5866559743881226,
       "status": "success",
       "reward": 143.08524998350595
      },
      {
       "raw": 1.4791359901428223,
       "status": "success",
       "reward": 150
      },
      {
       "raw": 1.468384027481079,
       "status": "success",
       "reward": 150
      },
      {
       "raw": 1.5500799417495728,
       "status": "success",
       "reward": 147.47090145323196
      }
     ],
     "model": "GPT-6.3 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 147.63903785918447
    },
    {
     "trials": [
      {
       "raw": 1.7552640438079834,
       "status": "success",
       "reward": 122.8682889268954
      },
      {
       "raw": 1.6241919994354248,
       "status": "success",
       "reward": 138.58449056426622
      },
      {
       "raw": 2.096031904220581,
       "status": "success",
       "reward": 82.00849741744776
      },
      {
       "raw": 1.5193920135498047,
       "status": "success",
       "reward": 150
      }
     ],
     "model": "Claude Opus 5.6",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 123.36531922715234
    },
    {
     "trials": [
      {
       "raw": 1.5665600299835205,
       "status": "success",
       "reward": 145.49485544795115
      },
      {
       "raw": 1.6245440244674683,
       "status": "success",
       "reward": 138.5422809808918
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 1.6089600324630737,
       "status": "success",
       "reward": 140.41088051200217
      }
     ],
     "model": "Grok 5",
     "harness": "Grok Build",
     "effort": "max",
     "avg": 106.11200423521129
    },
    {
     "trials": [
      {
       "raw": 1.8384640216827393,
       "status": "success",
       "reward": 112.89219040211943
      },
      {
       "raw": 2.1277759075164795,
       "status": "success",
       "reward": 78.20223072675935
      },
      {
       "raw": 2.640768051147461,
       "status": "success",
       "reward": 16.691875820144944
      },
      {
       "raw": 2.368864059448242,
       "status": "success",
       "reward": 49.29454086597666
      }
     ],
     "model": "GPT-6.2 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 64.2702094537501
    },
    {
     "trials": [
      {
       "raw": 3.444159984588623,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.875264048576355,
       "status": "success",
       "reward": 108.47968088730012
      },
      {
       "raw": 3.175487995147705,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 2.5952000617980957,
       "status": "success",
       "reward": 22.155708418868983
      }
     ],
     "model": "Gemini 4 Neon",
     "harness": "Antigravity CLI",
     "effort": "xhigh",
     "avg": 32.65884732654227
    },
    {
     "trials": [
      {
       "raw": 4.951104164123535,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.875839948654175,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.8869121074676514,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 1.9459840059280396,
       "status": "success",
       "reward": 100.0
      }
     ],
     "model": "Gemini 4 Carbon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 25.0
    },
    {
     "trials": [
      {
       "raw": 2.5498239994049072,
       "status": "success",
       "reward": 27.596528003968643
      },
      {
       "raw": 2.6430718898773193,
       "status": "success",
       "reward": 16.415633893868716
      },
      {
       "raw": 3.4586238861083984,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.774751901626587,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Fable 5.2",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 11.00304047445934
    },
    {
     "trials": [
      {
       "raw": 7.286143779754639,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.01855993270874,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.628448009490967,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.40012788772583,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Claude Opus 5.5",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 3.8820159435272217,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.814271926879883,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.9911041259765625,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.356095790863037,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.1 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 3.752095937728882,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.502399921417236,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.4039039611816406,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.922463893890381,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6 Astra",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 4.323775768280029,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "Gemini 4 Argon",
     "harness": "Antigravity CLI",
     "effort": "high",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 10.888287544250488,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 16.013439178466797,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 11.217727661132812,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 13.009759902954102,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Kimi K3.1 Pro",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 10.573216438293457,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 7.384736061096191,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 23.325408935546875,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Muse Wonder 1.0",
     "harness": "Muse Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 14.197600364685059,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 15.03542423248291,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 8.399328231811523,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Grok 4.7",
     "harness": "Grok Build",
     "effort": "xhigh",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 5.702655792236328,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.998655796051025,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.613056182861328,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 4.745535850524902,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GPT-6.2 Sol",
     "harness": "Codex",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 20.655616760253906,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 26.729408264160156,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 43.9257926940918,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 9.194208145141602,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Inkling 2 Small",
     "harness": "mini-swe-agent",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": 45.5283203125,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.390687942504883,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 7.48419189453125,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "MiniMax M4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 10.193568229675293,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 5.8006720542907715,
       "status": "success",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      },
      {
       "raw": null,
       "status": "failed",
       "reward": 0
      }
     ],
     "model": "GLM 5.3",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 6.602816104888916,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 7.501247882843018,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 3.3541760444641113,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 234.3687744140625,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "GLM 5.4",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 8.233183860778809,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 23.416095733642578,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 11.470111846923828,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 37.066368103027344,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "DeepSeek V4.1 Flash",
     "harness": "Claude Code",
     "effort": "max",
     "avg": 0
    },
    {
     "trials": [
      {
       "raw": 27.083648681640625,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 29.79199981689453,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 29.711679458618164,
       "status": "success",
       "reward": 0
      },
      {
       "raw": 42.00348663330078,
       "status": "success",
       "reward": 0
      }
     ],
     "model": "Ernie 5.5 Flash",
     "harness": "Claude Code",
     "effort": "high",
     "avg": 0
    }
   ],
   "best_raw": 1.468384027481079,
   "best_model": "GPT-6.3 Astra"
  }
 ],
 "models": {
  "Claude Fable 5.2": {
   "lab": "Anthropic",
   "color": "#F08A12",
   "release": "2026-11-09",
   "default_effort": "max",
   "cost": {
    "total_usd": 3032.27,
    "estimated": false
   }
  },
  "Claude Opus 5.5": {
   "lab": "Anthropic",
   "color": "#F08A12",
   "release": "2026-09-22",
   "default_effort": "max",
   "cost": {
    "total_usd": 3583.51,
    "estimated": false
   }
  },
  "GPT-6.1 Sol": {
   "lab": "OpenAI",
   "color": "#1D4FC4",
   "release": "2026-09-29",
   "default_effort": "max",
   "cost": {
    "total_usd": 895.3,
    "estimated": false
   }
  },
  "GPT-6 Astra": {
   "lab": "OpenAI",
   "color": "#1D4FC4",
   "release": "2026-09-04",
   "default_effort": "max",
   "cost": {
    "total_usd": 5413.63,
    "estimated": false
   }
  },
  "Gemini 4 Carbon": {
   "lab": "Google",
   "color": "#146B34",
   "release": "2026-11-10",
   "default_effort": "high",
   "cost": {
    "total_usd": 735.04,
    "estimated": true
   }
  },
  "Gemini 4 Argon": {
   "lab": "Google",
   "color": "#146B34",
   "release": "2026-10-13",
   "default_effort": "high",
   "cost": {
    "total_usd": 968.8,
    "estimated": false
   }
  },
  "Kimi K3.1 Pro": {
   "lab": "Moonshot",
   "color": "#7B3FC4",
   "release": "2026-10-23",
   "default_effort": "max",
   "cost": {
    "total_usd": 579.19,
    "estimated": true
   }
  },
  "Muse Wonder 1.0": {
   "lab": "Meta",
   "color": "#959595",
   "release": "2026-10-12",
   "default_effort": "max",
   "cost": {
    "total_usd": 554.38,
    "estimated": true
   }
  },
  "Grok 4.7": {
   "lab": "SpaceX",
   "color": "#111111",
   "release": "2026-09-21",
   "default_effort": "xhigh",
   "cost": {
    "total_usd": 2068.01,
    "estimated": true
   }
  },
  "GPT-6.2 Sol": {
   "lab": "OpenAI",
   "color": "#1D4FC4",
   "release": "2026-11-17",
   "default_effort": "max",
   "cost": {
    "total_usd": 481.71,
    "estimated": false
   }
  },
  "GPT-6.2 Astra": {
   "lab": "OpenAI",
   "color": "#1D4FC4",
   "release": "2026-11-17",
   "default_effort": "max",
   "cost": {
    "total_usd": 2134.01,
    "estimated": false
   }
  },
  "Gemini 4 Neon": {
   "lab": "Google",
   "color": "#146B34",
   "release": "2026-11-18",
   "default_effort": "xhigh",
   "cost": {
    "total_usd": 2026.75,
    "estimated": false
   }
  },
  "Inkling 2 Small": {
   "lab": "Thinking Machines",
   "color": "#C19A6B",
   "release": "2026-11-05",
   "default_effort": "max",
   "cost": {
    "total_usd": 220.07,
    "estimated": true
   }
  },
  "MiniMax M4": {
   "lab": "MiniMax",
   "color": "#CB4B9A",
   "release": null,
   "default_effort": "max",
   "cost": {
    "total_usd": 289.18,
    "estimated": true
   }
  },
  "GLM 5.3": {
   "lab": "Z.ai",
   "color": "#5FB3E6",
   "release": null,
   "default_effort": "max",
   "cost": {
    "total_usd": 533.72,
    "estimated": true
   }
  },
  "GLM 5.4": {
   "lab": "Z.ai",
   "color": "#5FB3E6",
   "release": null,
   "default_effort": "max",
   "cost": {
    "total_usd": 1076.72,
    "estimated": true,
    "list_price_source": "https://docs.z.ai/guides/overview/pricing"
   }
  },
  "DeepSeek V4.1 Flash": {
   "lab": "DeepSeek",
   "color": "#E8C21E",
   "release": null,
   "default_effort": "max",
   "cost": {
    "total_usd": 136.93,
    "estimated": true
   }
  },
  "Ernie 5.5 Flash": {
   "lab": "Baidu",
   "color": "#7FCF5A",
   "release": null,
   "default_effort": "high",
   "cost": {
    "total_usd": 94.02,
    "estimated": true,
    "list_price_source": "https://openrouter.ai/api/v1/models/baidu/ernie-5.5-flash-preview/endpoints"
   }
  },
  "GPT-6.3 Astra": {
   "lab": "OpenAI",
   "color": "#1D4FC4",
   "release": "2026-12-11",
   "default_effort": "max",
   "cost": {
    "total_usd": 1608.58,
    "estimated": false
   }
  },
  "Claude Opus 5.6": {
   "lab": "Anthropic",
   "color": "#F08A12",
   "release": "2026-12-21",
   "default_effort": "max",
   "cost": {
    "total_usd": 2905.99,
    "estimated": false
   }
  },
  "Grok 5": {
   "lab": "SpaceX",
   "color": "#111111",
   "release": "2026-12-30",
   "default_effort": "max",
   "cost": {
    "total_usd": 1965.67,
    "estimated": true
   },
   "release_note": "limited beta announced"
  }
 },
 "stats": {
  "tasks": 24,
  "agent_trials": 2016,
  "agent_hours": 5409,
  "models": 21
 },
 "sensitivity": [
  {
   "percent": 10,
   "valid": 1895,
   "zero": 1141,
   "rankings": {
    "Grok 5": {
     "rank": 1,
     "score": 80.63
    },
    "GPT-6.3 Astra": {
     "rank": 2,
     "score": 73.43
    },
    "Claude Opus 5.6": {
     "rank": 3,
     "score": 56.46
    },
    "Gemini 4 Neon": {
     "rank": 4,
     "score": 38.43
    },
    "Gemini 4 Carbon": {
     "rank": 5,
     "score": 32.64
    },
    "GPT-6.2 Astra": {
     "rank": 6,
     "score": 30.91
    },
    "Claude Opus 5.5": {
     "rank": 7,
     "score": 29.29
    },
    "Claude Fable 5.2": {
     "rank": 8,
     "score": 28.15
    },
    "Gemini 4 Argon": {
     "rank": 9,
     "score": 24.76
    },
    "GPT-6.2 Sol": {
     "rank": 10,
     "score": 23.17
    },
    "GPT-6.1 Sol": {
     "rank": 11,
     "score": 22.89
    },
    "GPT-6 Astra": {
     "rank": 12,
     "score": 20.69
    },
    "GLM 5.4": {
     "rank": 13,
     "score": 19.17
    },
    "MiniMax M4": {
     "rank": 14,
     "score": 19.12
    },
    "Kimi K3.1 Pro": {
     "rank": 15,
     "score": 14.98
    },
    "GLM 5.3": {
     "rank": 16,
     "score": 14.49
    },
    "Muse Wonder 1.0": {
     "rank": 17,
     "score": 14.36
    },
    "DeepSeek V4.1 Flash": {
     "rank": 18,
     "score": 13.35
    },
    "Grok 4.7": {
     "rank": 19,
     "score": 10.41
    },
    "Inkling 2 Small": {
     "rank": 20,
     "score": 9.29
    },
    "Ernie 5.5 Flash": {
     "rank": 21,
     "score": 8.69
    }
   }
  },
  {
   "percent": 20,
   "valid": 1895,
   "zero": 873,
   "rankings": {
    "Grok 5": {
     "rank": 1,
     "score": 83.35
    },
    "GPT-6.3 Astra": {
     "rank": 2,
     "score": 78.24
    },
    "Claude Opus 5.6": {
     "rank": 3,
     "score": 61.22
    },
    "Gemini 4 Neon": {
     "rank": 4,
     "score": 47.11
    },
    "GPT-6.2 Astra": {
     "rank": 5,
     "score": 45.17
    },
    "Gemini 4 Carbon": {
     "rank": 6,
     "score": 43.26
    },
    "Claude Opus 5.5": {
     "rank": 7,
     "score": 43.16
    },
    "Claude Fable 5.2": {
     "rank": 8,
     "score": 41.37
    },
    "GPT-6.2 Sol": {
     "rank": 9,
     "score": 38.39
    },
    "GPT-6 Astra": {
     "rank": 10,
     "score": 35.08
    },
    "GPT-6.1 Sol": {
     "rank": 11,
     "score": 34.54
    },
    "Gemini 4 Argon": {
     "rank": 12,
     "score": 34.47
    },
    "MiniMax M4": {
     "rank": 13,
     "score": 30.86
    },
    "GLM 5.4": {
     "rank": 14,
     "score": 28.26
    },
    "Kimi K3.1 Pro": {
     "rank": 15,
     "score": 24.63
    },
    "GLM 5.3": {
     "rank": 16,
     "score": 24.42
    },
    "Muse Wonder 1.0": {
     "rank": 17,
     "score": 21.36
    },
    "DeepSeek V4.1 Flash": {
     "rank": 18,
     "score": 21.23
    },
    "Inkling 2 Small": {
     "rank": 19,
     "score": 19.12
    },
    "Grok 4.7": {
     "rank": 20,
     "score": 18.58
    },
    "Ernie 5.5 Flash": {
     "rank": 21,
     "score": 15.73
    }
   }
  },
  {
   "percent": 30,
   "valid": 1895,
   "zero": 667,
   "rankings": {
    "Grok 5": {
     "rank": 1,
     "score": 83.44
    },
    "GPT-6.3 Astra": {
     "rank": 2,
     "score": 80.41
    },
    "Claude Opus 5.6": {
     "rank": 3,
     "score": 63.45
    },
    "Gemini 4 Neon": {
     "rank": 4,
     "score": 53.76
    },
    "GPT-6.2 Astra": {
     "rank": 5,
     "score": 52.42
    },
    "Claude Opus 5.5": {
     "rank": 6,
     "score": 51.9
    },
    "Claude Fable 5.2": {
     "rank": 7,
     "score": 50.06
    },
    "Gemini 4 Carbon": {
     "rank": 8,
     "score": 49.36
    },
    "GPT-6.2 Sol": {
     "rank": 9,
     "score": 46.81
    },
    "GPT-6 Astra": {
     "rank": 10,
     "score": 45.04
    },
    "GPT-6.1 Sol": {
     "rank": 11,
     "score": 42.87
    },
    "Gemini 4 Argon": {
     "rank": 12,
     "score": 39.68
    },
    "MiniMax M4": {
     "rank": 13,
     "score": 38.84
    },
    "GLM 5.4": {
     "rank": 14,
     "score": 35.8
    },
    "GLM 5.3": {
     "rank": 15,
     "score": 32.33
    },
    "Kimi K3.1 Pro": {
     "rank": 16,
     "score": 32.25
    },
    "DeepSeek V4.1 Flash": {
     "rank": 17,
     "score": 29.9
    },
    "Muse Wonder 1.0": {
     "rank": 18,
     "score": 29.66
    },
    "Inkling 2 Small": {
     "rank": 19,
     "score": 27.84
    },
    "Grok 4.7": {
     "rank": 20,
     "score": 27.52
    },
    "Ernie 5.5 Flash": {
     "rank": 21,
     "score": 21.3
    }
   }
  },
  {
   "percent": 40,
   "valid": 1895,
   "zero": 539,
   "rankings": {
    "Grok 5": {
     "rank": 1,
     "score": 83.16
    },
    "GPT-6.3 Astra": {
     "rank": 2,
     "score": 81.38
    },
    "Claude Opus 5.6": {
     "rank": 3,
     "score": 64.74
    },
    "Gemini 4 Neon": {
     "rank": 4,
     "score": 58.05
    },
    "GPT-6.2 Astra": {
     "rank": 5,
     "score": 57.09
    },
    "Claude Opus 5.5": {
     "rank": 6,
     "score": 56.85
    },
    "Claude Fable 5.2": {
     "rank": 7,
     "score": 56.53
    },
    "Gemini 4 Carbon": {
     "rank": 8,
     "score": 53.67
    },
    "GPT-6.2 Sol": {
     "rank": 9,
     "score": 53.54
    },
    "GPT-6 Astra": {
     "rank": 10,
     "score": 50.68
    },
    "GPT-6.1 Sol": {
     "rank": 11,
     "score": 47.85
    },
    "Gemini 4 Argon": {
     "rank": 12,
     "score": 43.73
    },
    "MiniMax M4": {
     "rank": 13,
     "score": 42.57
    },
    "GLM 5.4": {
     "rank": 14,
     "score": 40.96
    },
    "Kimi K3.1 Pro": {
     "rank": 15,
     "score": 38.53
    },
    "Muse Wonder 1.0": {
     "rank": 16,
     "score": 36.99
    },
    "GLM 5.3": {
     "rank": 17,
     "score": 36.41
    },
    "DeepSeek V4.1 Flash": {
     "rank": 18,
     "score": 35.75
    },
    "Grok 4.7": {
     "rank": 19,
     "score": 33.14
    },
    "Inkling 2 Small": {
     "rank": 20,
     "score": 33.13
    },
    "Ernie 5.5 Flash": {
     "rank": 21,
     "score": 27.16
    }
   }
  },
  {
   "percent": 50,
   "valid": 1895,
   "zero": 402,
   "rankings": {
    "GPT-6.3 Astra": {
     "rank": 1,
     "score": 82.72
    },
    "Grok 5": {
     "rank": 2,
     "score": 82.68
    },
    "Claude Opus 5.6": {
     "rank": 3,
     "score": 66.56
    },
    "Gemini 4 Neon": {
     "rank": 4,
     "score": 62.0
    },
    "Claude Fable 5.2": {
     "rank": 5,
     "score": 61.98
    },
    "GPT-6.2 Astra": {
     "rank": 6,
     "score": 61.51
    },
    "Claude Opus 5.5": {
     "rank": 7,
     "score": 59.91
    },
    "GPT-6.2 Sol": {
     "rank": 8,
     "score": 57.84
    },
    "Gemini 4 Carbon": {
     "rank": 9,
     "score": 57.36
    },
    "GPT-6 Astra": {
     "rank": 10,
     "score": 55.21
    },
    "GPT-6.1 Sol": {
     "rank": 11,
     "score": 52.05
    },
    "Gemini 4 Argon": {
     "rank": 12,
     "score": 47.8
    },
    "MiniMax M4": {
     "rank": 13,
     "score": 45.82
    },
    "GLM 5.4": {
     "rank": 14,
     "score": 44.94
    },
    "Kimi K3.1 Pro": {
     "rank": 15,
     "score": 43.32
    },
    "Muse Wonder 1.0": {
     "rank": 16,
     "score": 43.21
    },
    "GLM 5.3": {
     "rank": 17,
     "score": 39.97
    },
    "DeepSeek V4.1 Flash": {
     "rank": 18,
     "score": 39.73
    },
    "Inkling 2 Small": {
     "rank": 19,
     "score": 37.9
    },
    "Grok 4.7": {
     "rank": 20,
     "score": 37.64
    },
    "Ernie 5.5 Flash": {
     "rank": 21,
     "score": 32.64
    }
   }
  }
 ]
};
