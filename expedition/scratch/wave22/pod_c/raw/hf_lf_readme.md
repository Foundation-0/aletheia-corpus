---
license: mit
language:
  - en
tags:
  - looped-models
  - flow-matching
  - reasoning
  - arc-agi
  - sudoku
  - maze
pipeline_tag: other
---

# Thinking with Looped Flows

**[Ayhan Suleymanzade](https://misakitaro0414.github.io/)**<sup>1,*</sup> &nbsp; **[Chanhyuk Lee](https://david3684.github.io/)**<sup>2</sup> &nbsp; **[Floor Eijkelboom](https://flooreijkelboom.github.io/)**<sup>3</sup> &nbsp; **[Nicholas M. Boffi](https://nmboffi.github.io/)**<sup>4</sup> &nbsp; **[İsmail İlkan Ceylan](https://www.cs.ox.ac.uk/people/ismaililkan.ceylan/)**<sup>5,6,7,†</sup> &nbsp; **[Jinwoo Kim](https://jw9730.github.io/)**<sup>2,†</sup>

<sup>1</sup>EPFL &nbsp; <sup>2</sup>KAIST &nbsp; <sup>3</sup>University of Amsterdam &nbsp; <sup>4</sup>Carnegie Mellon University &nbsp; <sup>5</sup>TU Wien &nbsp; <sup>6</sup>AITHYRA &nbsp; <sup>7</sup>University of Oxford &nbsp; <sup>*</sup>Work done while a visiting researcher at AITHYRA &nbsp; <sup>†</sup>Equal advising

[Paper](https://arxiv.org/abs/2609.11801) · [Code](https://github.com/MisakiTaro0414/looped-flows) · [Project page](https://misakitaro0414.github.io/looped-flows/)

## Overview

**Looped flows** train a looped model as a stateful denoiser with local denoising objectives at decreasing noise levels and a shared noise sample, so the recurrent state learns to carry computation across steps. Inference integrates the learned probability flow (ODE, or SDE with $\gamma>0$) coupled with the recurrent state: more steps give more computation, and different initial noise gives different valid solutions.

## Available Checkpoints

| File | Task | Size | Accuracy |
|:---|:---|:---:|:---:|
| `looped-flows-sudoku.pt` | Sudoku-Extreme | 21 MB | 98.2 |
| `looped-flows-maze.pt` | Maze-Hard 30x30 | 28 MB | 86.9 |
| `looped-flows-arc1.pt` | ARC-AGI-1 | 1.8 GB | 61.4 |
| `looped-flows-arc2.pt` | ARC-AGI-2 | 2.5 GB | 12.5 |

## Usage

```bash
git clone https://github.com/MisakiTaro0414/looped-flows.git
cd looped-flows                      # set up the environment and build the dataset as in the README

# Download one checkpoint (or scripts/download_checkpoints.sh for all four)
hf download MisakiTaro0414/looped-flows looped-flows-sudoku.pt --local-dir checkpoints

# Evaluate with the paper's inference setting for the task
CKPT=checkpoints/looped-flows-sudoku.pt TASK=sudoku bash scripts/eval.sbatch
```

## Training Details

- 2-layer, 512-wide stateful denoiser (5–7M parameters) built on the [TRM](https://github.com/SamsungSAILMontreal/TinyRecursiveModels) backbone
- Looped flow training with $k=16$ steps, shared noise, ACT halting, Adam-atan2, batch size 768, EMA 0.999
- Per-task recipes (noise scale, time sampler, pseudotargets, weight decay) in `scripts/task_recipe.sh` of the code repository
- Trained on single NVIDIA GPUs (H100, L40S, A40, A10, RTX 3090; 24–94 GB)

## Citation

```bibtex
@article{suleymanzade2026thinking,
  title={Thinking with looped flows},
  author={Suleymanzade, Ayhan and Lee, Chanhyuk and Eijkelboom, Floor and Boffi, Nicholas M and Ceylan, Ismail Ilkan and Kim, Jinwoo},
  journal={arXiv preprint arXiv:2609.11801},
  year={2026}
}
```

## License

MIT
