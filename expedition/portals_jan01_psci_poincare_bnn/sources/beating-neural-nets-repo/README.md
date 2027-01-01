# Beating Neural Nets with Code

[English](https://trinkle23897.github.io/beating-neural-nets/#en) · [中文](https://trinkle23897.github.io/beating-neural-nets/#zh) · [Appendix](https://trinkle23897.github.io/beating-neural-nets/#en-appendix) · [附录](https://trinkle23897.github.io/beating-neural-nets/#zh-appendix) · [ImageNet and Go prompts and skills](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-prompts) · [Prompt 和 skill](https://trinkle23897.github.io/beating-neural-nets/#zh-appendix-prompts)

Can a coding agent build a policy that beats it at Go? What about an ImageNet classifier without neural networks? These are the programs, trained policies and measurements behind Jiayi Weng’s follow-up to [Learning Beyond Gradients](https://trinkle23897.github.io/learning-beyond-gradients/).

Open [the article and its appendix](index.html) locally, or run these checks with Python 3.12. They need only the standard library and the recorded results.

~~~sh
python3 verify.py
python3 go/replay.py
~~~

| Experiment | What to inspect |
| --- | --- |
| [Atari](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-atari) | [Run the players](env/README.md#atari), [57 comparisons](results/atari57.csv) and [episode scores and seeds](results/atari-openings.csv) |
| [MuJoCo](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-mujoco) | [All 11 policies and commands](env/README.md#mujoco), [paired comparisons](results/mujoco11.csv), [2,816 episodes](results/mujoco-episodes.csv) and [five HalfCheetah starts](results/halfcheetah.csv) |
| [Pen spinning](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-unitree) | [365-byte policy](unitree/365b.py) and [how to compare your own](unitree/) on 128 fixed drops |
| [ImageNet](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-imagenet) | [`imagenet/`](imagenet/) contains both classifiers, training recipes, label maps, per-image ranks and latency. |
| [Beyond ImageNet](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-beyond-imagenet) | [`four-cv-tasks/`](four-cv-tasks/) compares the code policy with CNNs trained from scratch on classification, one-shot recognition, segmentation and depth prediction. |
| [19×19 Go](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-go) | [Development and held-out results](results/go.csv), selected C++ players, weights and records for the last fitted updates |
| [CIFAR-100](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-cifar100) | [Five standalone classifiers](cifar100/#readme), [per-image predictions](cifar100/predictions.csv.gz) and [source sizes and hashes](cifar100/sources.csv) |

The scores are archived observations. The appendix distinguishes recounting the measurements, running a fixed policy, and fitting it again. The repository excludes third-party datasets, ROMs and opponent executables. The [Atari and MuJoCo scripts](env/) import the policies directly from [EnvPool 1.4.0](https://github.com/sail-sg/envpool/releases/tag/v1.4.0). The [original LBG controller](env/lbg_halfcheetah.py) is the baseline for the five HalfCheetah starts.

## Updating the article

The source repository uses [Git LFS](https://git-lfs.com/) for weights, prediction arrays and compressed self-play data. Run `git lfs install` before cloning, or `git lfs pull` inside an existing checkout. Readers who just want to check the figures can skip the large downloads. See the [verification steps](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-verify).

Edit the article in [English](beating-neural-nets.en.md) and [中文](beating-neural-nets.md). Edit the appendix in [REPRODUCE.md](REPRODUCE.md) and [REPRODUCE.zh.md](REPRODUCE.zh.md). Keep corresponding sections in the same order. Run the following with Python 3.12 to embed both translations and their appendices in `index.html`.

~~~sh
python3 -m pip install -r requirements.txt
python3 build.py
~~~

The local `site/template.html` comes from the blog's `uv run build.py --article-template` command. It embeds the layout, language switcher and counter so this repository builds independently. Only the published site records visits. Both languages share one page count.

The deployment workflow verifies the results and builds the public site in an empty `_site/` directory with `python3 build.py --publish`. The public files include the article, its media, the linked results and the prompts, skills and task instructions listed in `build.py`. Old links to `reproduce.html` redirect to the corresponding appendix section.
