# Reproducing the experiments

You can check the ImageNet and CIFAR-100 scores and replay all 6,144 Go test games on a laptop. The [repository](https://github.com/Trinkle23897/beating-neural-nets) includes the code, weights and experiment records.

Start with the data for [Atari](results/atari57.csv), [MuJoCo](results/mujoco11.csv), [four more vision tasks](four-cv-tasks/scores.csv), [CIFAR-100](cifar100/no-imports/results/predictions.csv.gz) and [Go](results/go.csv). Individual ImageNet predictions and Go game records are linked below.

## Prompts and skills

To have Astra write a new program, start a separate session for each letter. 6.3 Astra wrote the initial ImageNet classifier from scratch. Z won the first round and became the starting point for the second. U won the second round and scored 66.0% in the article.

| Experiment | Prompt | Skill | Other inputs |
| :--- | :--- | :--- | :--- |
| ImageNet 6.2 Astra · 59.3% | [From scratch](prompts/imagenet/6.2/prompt.txt) | None | [task.md](prompts/imagenet/6.2/task.md) |
| ImageNet 6.3 Astra · Seed | [From scratch](prompts/imagenet/6.3/seed.md) | [Original](prompts/imagenet/6.3/original/explore-policy/SKILL.md) | [Full LBG](https://raw.githubusercontent.com/Trinkle23897/learning-beyond-gradients/01505855120ba5fe801fc0f701b42b7c4594ff81/learning-beyond-gradient.md) |
| 6.3 Astra · Round 1 | [W, Z](prompts/imagenet/6.3/base.md) / [X, Y](prompts/imagenet/6.3/extended.md) | [Original](prompts/imagenet/6.3/original/explore-policy/SKILL.md) | [task.md](prompts/imagenet/6.3/round-1/task.md) · [LBG excerpt](prompts/imagenet/6.3/lbg.md) |
| 6.3 Astra · Round 2 | [S, T](prompts/imagenet/6.3/base.md) | [Original](prompts/imagenet/6.3/original/explore-policy/SKILL.md) | [task.md](prompts/imagenet/6.3/round-2/task.md) · [LBG excerpt](prompts/imagenet/6.3/lbg.md) |
| 6.3 Astra · Round 2 | [R, U](prompts/imagenet/6.3/revised.md) | [Revised](prompts/imagenet/6.3/revised/explore-policy/SKILL.md) | [task.md](prompts/imagenet/6.3/round-2/task.md) · [LBG excerpt](prompts/imagenet/6.3/lbg.md) |
| Pen spinning · Independent run | [Initial prompt](prompts/unitree/prompt.txt) · [Follow-up](prompts/unitree/followup.txt) | No task-specific skill | [Task](prompts/unitree/TASK.md) · [Simulator](prompts/unitree/arena.py) · [Setup](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-unitree) |
| 19×19 Go · Both versions | [From scratch](prompts/go/prompt.txt) | [skill.md](prompts/go/skill.md) | [API.md](prompts/go/API.md) |

The Go prompt, all skills and the LBG readings are the original Chinese inputs. The longer ImageNet prompts and task files retain the search instructions, constraints and deliverables with machine and scheduling details removed. The Go API describes the public runner. See [ImageNet](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-imagenet) and [Go](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-go) for the setup. A new search can produce a different program. To verify the published scores, [check the recorded results](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-verify).

## Get the code and weights

The [repository](https://github.com/Trinkle23897/beating-neural-nets) uses [Git LFS](https://git-lfs.com/) for weights, prediction arrays and self-play training data. Install Git and Git LFS first. Access is required while the repository is private.

~~~sh
git lfs install
git clone https://github.com/Trinkle23897/beating-neural-nets.git
cd beating-neural-nets
git lfs pull
~~~

To check just the reported numbers, prefix the clone command with `GIT_LFS_SKIP_SMUDGE=1` and skip the last line. Run `git lfs pull` later when you need the models.

Run the commands below from the repository root. Use Linux, Bash and Python 3.12 with separate environments for each experiment. Supply your own datasets, game ROMs and third-party engines.

## Check the results on a laptop

The first two commands use only the Python standard library. The second checks the legality of the moves and independently scores completed games. Install NumPy and Matplotlib to redraw the plots.

~~~sh
python3 verify.py
python3 go/replay.py
python3 -m pip install numpy matplotlib
python3 figures/plot.py
~~~

The verifier recomputes [Atari 57](results/atari57.csv) means from the individual games, compares them with LBG and Agent57, and recomputes the [11 MuJoCo comparisons](results/mujoco11.csv) from [2,816 episodes](results/mujoco-episodes.csv). It checks the earlier CIFAR-100 KRR scripts against their sizes and checksums and tallies the predictions for each image. It also recomputes ImageNet accuracy and latency per image, reads the four CV tasks from their summary, and checks every point and denominator in the [Go results](results/go.csv). Pull the LFS files to verify all four CV tasks directly from the predictions. The plot script writes three figures to `runs/`.

## Atari and MuJoCo

[EnvPool](https://arxiv.org/abs/2206.10558) [1.4.0](https://pypi.org/project/envpool/1.4.0/) ships the [104 Atari policies](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/atari/heuristic.py) and [11 MuJoCo policies](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py) used here. Each policy can remember its own history and receives only the public observation and step count at runtime. LBG used [EnvPool 1.1.1](https://github.com/Trinkle23897/learning-beyond-gradients/blob/720eee2ea26ab72183c0f3614bd97439c0879b75/README.md?plain=1#L88).

### Atari

~~~sh
python3 -m pip install envpool==1.4.0 numpy==2.2.6 gymnasium==1.2.3 ale-py==0.11.2 opencv-python-headless==4.12.0.88
python3 env/atari.py Breakout --noops 0
python3 env/atari.py DoubleDunk
python3 env/atari.py all57
~~~

The script loads the players from `envpool.atari.heuristic`. Gymnasium and ALE handle resets and scoring.

Breakout scores 864 with no wait. Double Dunk averages about 23.4 across 31 starts. The [Breakout clip](figures/breakout.mp4) comes from an 864-point game with [the same player](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/atari/_paddle.py#L169) and a default reset (seed 743563, one frame of FIRE).

For the table, the discrete controller waits 0 through 30 frames with no automatic FIRE and no sticky actions. It takes one action every four frames given four 84 × 84 grayscale frames. The 108,000-frame cap includes the opening wait. LBG reported the best score in the batch run. Agent57 scores come from the [paper supplement](https://proceedings.mlr.press/v119/badia20a/badia20a-supp.pdf#page=16). The opening and preprocessing protocols differ across sources.

The [57-game table](results/atari57.csv) uses the discrete joystick means in the NOOP openings column of [PR #462](https://github.com/sail-sg/envpool/pull/462#user-content-sota-scores). The script looks up the seed for each opening. There are 31 starts for each of 104 NoFrameskip and eight Raw players, [3,472 games in all](results/atari-openings.csv). See the [original episode returns](https://github.com/sail-sg/envpool/pull/462#issuecomment-8087040439) and [revisions used for scoring](https://github.com/sail-sg/envpool/pull/462#user-content-score-versions). Some openings were also used during tuning. Some policies drew on [walkthroughs or emulator internals](https://github.com/sail-sg/envpool/blob/v1.4.0/examples/heuristic/atari_sources.md) during development.

Run `python3 env/atari.py MontezumaRevenge` for the [grayscale player](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/atari/_pyramid.py#L34) (mean 389,348). Add `--raw` for a decision on every RGB frame (mean 413,929). In a [separate test with a 400,000-frame cap and 25% sticky actions](https://github.com/sail-sg/envpool/pull/462#user-content-montezuma-at-the-papers-time-limit), the grayscale player averaged 15,973.

The same Centipede policy averaged 91,188 originally and 94,979 on a rerun with NumPy 2.3.5. The [OpenBLAS kernel](https://github.com/sail-sg/envpool/pull/462#user-content-across-machines) can affect which way the player moves even on identical frames. The table uses the PR measurements.

With zero NOOPs, Seaquest scored 615,070 on Linux x86-64 and 569,800 on macOS arm64. At frame 9,544, one pixel on the edge of the submarine had a gray value of exactly 161.5 after resizing. OpenCV returned 161 on Linux and 162 on macOS. [Changing that one pixel for a single frame](https://github.com/sail-sg/envpool/pull/462#issuecomment-8088625760) reproduced both scores on the same Linux machine. The player scored 45,270 more points when it mistook an enemy submarine for its own.

### MuJoCo

For the [11-task table](https://github.com/sail-sg/envpool/blob/v1.4.0/examples/heuristic/README.md#gymnasium-mujoco), use Linux x86-64, Python 3.12 and the MuJoCo 3.11.0 simulator bundled with EnvPool 1.4.0. Each task uses the v5 defaults and seeds 60,040,000 through 60,040,255, including failures.

~~~sh
python3 -m pip install envpool==1.4.0 numpy==2.2.6 gymnasium==1.2.3
export NPY_DISABLE_CPU_FEATURES=AVX512F
python3 env/mujoco_eval.py all11
~~~

[Policy source and individual commands for all 11 tasks](env/README.md#mujoco)

On the same machine, Ant averaged 6,546.49 by default and 6,572.79 with AVX-512 disabled in NumPy. With that setting, the return, step count and outcome matched the original records for all [2,816 episodes](results/mujoco-episodes.csv).

The NN column comes from [PR #461](https://github.com/sail-sg/envpool/pull/461). Add `--nn` to download the pinned [Minari checkpoints](results/mujoco11.csv) and rerun them on the same starts with deterministic actions. The HumanoidStandup network uses only the first 45 observation entries.

~~~sh
python3 -m pip install stable-baselines3 sb3-contrib huggingface-hub
NPY_DISABLE_CPU_FEATURES=AVX512F python3 env/mujoco_eval.py all11 --nn
~~~

The developers studied reference gaits and used [trajectory fitting, evolutionary search and policy gradients](https://github.com/sail-sg/envpool/blob/v1.4.0/examples/heuristic/README.md#gymnasium-mujoco) to tune the controllers. Some HumanoidStandup starts were used to select the controller. The [768 extra starts](https://github.com/sail-sg/envpool/pull/461) compare the old and new controllers. The gains over SAC on Pusher and Reacher were both within two paired standard errors.

A separate [five-start HalfCheetah experiment](results/halfcheetah.csv) compares the [original LBG controller](https://github.com/Trinkle23897/learning-beyond-gradients/blob/720eee2ea26ab72183c0f3614bd97439c0879b75/mujoco/halfcheetah/heuristic_halfcheetah_v5.py) with the one in `envpool.mujoco.gym.heuristic`. Both run in Gymnasium with seeds 100–104 and a 1,000-step limit.

~~~sh
python3 -m pip install envpool==1.4.0 numpy==2.2.6 'gymnasium[mujoco]==1.2.3' mujoco==3.6.0
python3 env/halfcheetah.py
~~~

The new controller averaged 14,921.29 on both macOS arm64 and Linux x86-64. The old controller without planning averaged 4,785.30 in the archived macOS run and 3,976.97 in the Linux replay. The 11,837 quoted in the article came from [LBG with online planning](https://trinkle23897.github.io/learning-beyond-gradients/#en-halfcheetah-staged-tree-mpc).

### Pen spinning

<details markdown="1">
<summary>How do I rerun the independent experiment with 6.3 Astra?</summary>

Use a fresh Python 3.12 environment on Linux with an NVIDIA GPU. From the repository root, install the [dependencies](prompts/unitree/requirements.txt) and run the [setup script](prompts/unitree/prepare.py) to put the task and the 16 mm pen simulator in a new directory.

~~~sh
git lfs pull -I unitree/scene.npz
python -m pip install -r prompts/unitree/requirements.txt
python prompts/unitree/prepare.py ../pen-run
~~~

Start a fresh session with access only to `pen-run` and send the [initial prompt](prompts/unitree/prompt.txt). The agent can try actions, inspect its own trajectories and design its own scoring function. Once it has a working version, send the [follow-up on speed and code size](prompts/unitree/followup.txt).

After the agent freezes its submission, evaluate `plan(eye)` from `freeze/nominal/policy.py` on 1,024 fresh drops using the [task rules](prompts/unitree/TASK.md). The CPU commands below run the programs from the video.

</details>

[The 365 bytes](unitree/365b.py) encode eight poses of 22 joints each. The pen’s height and orientation at release tell the hand where to start in the loop. It switches poses every 120 ms without looking again.

During iteration, the program scored its own attempts using the pen’s position, orientation and rotation in simulation. Unitree trained its network to follow a demonstration with the pen already in hand. In my test, the hand has to catch the pen first and can then spin it any way it likes. In the video, both controllers faced the same 1,024 drops. The 365-byte program passed 913 (89.2%). Unitree’s network with a reference selector passed 71 (6.9%).

On the same drops with a 17.6 mm pen in place of the 16 mm one, the original program passed 869 times (84.9%) and the [adjusted grip](unitree/365b-thick.py) passed 923 times (90.1%). The 1.3 seconds covered reading eight seconds of simulated motion with the original pen, computing new joint angles and writing the code. The hand got no practice drops with the thicker pen.

The [evaluator](unitree/eval.py) and both scenes are in the repository’s `unitree/` directory. Use a fresh Python 3.12 environment. The CPU evaluator defaults to a separate set of 128 drops, so expect some variation in the success rate.

~~~sh
git lfs pull -I unitree/scene.npz
python -m pip install numpy==2.2.6 mujoco==3.15.0
python unitree/eval.py
python unitree/eval.py --thick
python unitree/eval.py --thick unitree/365b-thick.py
~~~

The wrist stays fixed while the pen drops from a random height and angle. The hand must touch the pen, keep it off the floor for 60 seconds and make at least 10 effective turns. Reversals cancel and near-vertical spins barely count.

To try your own changes, copy `unitree/365b.py` to `unitree/mine.py`, edit it and run `python unitree/eval.py unitree/mine.py`. Both runs use seeds 845230–845357. Add `--view --trials 1` to watch one drop. Use `mjpython` for the viewer on macOS.

## ImageNet

<details markdown="1">
<summary>What goes into a fresh ImageNet search?</summary>

Start with an empty workspace for each session. Send the [prompt for that run](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-prompts), put its companion files in the workspace root and save the skill as `explore-policy/SKILL.md`. Keep the full repository, other candidates and validation images outside the workspace.

- 6.2 received the prompt, `task.md` and development data, with an optional reader in `imagenet/6.2/training/dataio.py`. It received no LBG reading or search skill.
- The initial 6.3 run read all of `learning-beyond-gradient.md` and used a separate split of 1,265,167 fit and 16,000 dev images. The two rounds reused source code, refitted the starting program on a new split and used only the excerpt in `lbg.md`.
- Start four independent sessions per round. Each gets the same seed code in `seed/`. Round two also gets the winner of round one in `start/`. Prepare the starting model and dev predictions as described in that round’s `task.md`. Freeze all four submissions. Rank by dev Top-1 hits, breaking ties by Top-5 hits and then alphabetically. Release the extra 20,000 training images only after selection.

Use these commands for 6.2 or the two 6.3 rounds. Give each session access only to its own `data/` output. For the full refit, omit `--development` and choose a fresh output directory.

~~~sh
python3 imagenet/prepare.py 6.2 train run62/data --development
python3 imagenet/prepare.py 6.3 train run63/data --development
~~~

The archive omits the initial 6.3 split, some round-one helpers and intermediate caches. To start at Z, take `start/`, `seed/` and `starter.npz` from `imagenet/6.3/training/`. Put the development `data/` in a writable copy of `start/` and rebuild the caches in the order listed in the second `task.md`. The refit commands below work directly with the selected program.

</details>

Download the per-image labels, ranks and latencies for [6.2 Astra](imagenet/6.2/evaluation/valid.csv.gz) and [6.3 Astra](imagenet/6.3/evaluation/valid.csv.gz), the [class mapping](imagenet/6.3/evaluation/classes.csv) or the [TorchVision timings](results/torchvision.csv.gz).

Both full fits used all 1,281,167 training images and seed 0. During development, 1,245,167 images were used for fitting, 16,000 for selection and 20,000 reserved until the full fit. The 6.3 run started from an earlier implementation and selected one of four candidates in each of two rounds. The 6.2 release includes the fix for memory use. Development weights are under `training/choice/`. Use `model/` for the final results.

### Inference and timing

Use PyTorch, NumPy and Pillow. Add matching TorchVision for AlexNet and ResNet-18. Supply one photo or put the 50,000 original validation JPEGs under `val/`, preserving filenames and bytes.

For the 6.3 heuristic classifier, `--device auto` (the default) tries **CUDA GPU → Apple GPU (MPS) → CPU** in that order. The script prints the selected device to stderr. Use `--device cuda`, `mps` or `cpu` to require a specific device. An unavailable explicit choice stops the run. Decoding still happens on CPU.

6.2, AlexNet and ResNet-18 still require CUDA. 6.2 also needs Triton.

~~~sh
git lfs pull -I imagenet/6.3/model/data.pt
python3 imagenet/evaluate.py 6.3 figures/pen-spin.jpg
python3 imagenet/evaluate.py 6.3 photo.jpg --device mps
python3 imagenet/evaluate.py 6.3 photo.jpg --device cpu
~~~

To try writing a new heuristic classifier on a Mac, use the optional [small-scale coding prompt](prompts/imagenet/6.3/mac.md) with a few classes from your own ImageNet training data. It keeps the original class IDs and uses a local development split. Only load trusted submission directories with `--weights` as this executes their Python code. The released model above needs no prompt or refit.

The published CUDA runs used Python 3.12, CUDA 13, PyTorch 2.11, NumPy 2.3.5 and Pillow 12. On other devices, 6.3 casts the rounded half-precision inputs to FP32 for two matrix products. Rankings and timing may vary across devices. To request the original CUDA path, add `--device cuda`.

~~~sh
python3 imagenet/evaluate.py 6.3 photo.jpg
python3 imagenet/evaluate.py 6.3 val --save predictions63.csv
python3 imagenet/evaluate.py 6.2 val --save predictions62.csv
python3 imagenet/evaluate.py alexnet val
python3 imagenet/evaluate.py resnet18 val
~~~

The zero-based class IDs follow sorted WNIDs in each model’s `evaluation/classes.csv`. The separate ImageNetV2 Matched Frequency predictions are excluded from the article’s 50,000-image validation scores. The 6.3 model gets 32,997 images right at Top-1 and 41,948 at Top-5.

Weight sizes count deployed parameter files in MiB, with 1,048,576 bytes per MiB. P95 was measured on H200 after warmup, one image at a time. The timer starts with decoded RGB on CPU and stops after the top five predictions return to CPU, including preprocessing and synchronization. Latency depends on the hardware and software stack. The article uses TorchVision’s V1 accuracy for AlexNet and ResNet-18 and measured latencies for both.

### Refit from the training images

Arrange [ImageNet-1K](https://www.image-net.org/challenges/LSVRC/2012/) as `train/n01440764/n01440764_10026.JPEG` and so on. Choose one of the commands below and a new output directory. The fitting code uses two visible CUDA devices. Allow several hundred GB for image shards and intermediate features.

~~~sh
bash imagenet/refit.sh 6.3 train work63
bash imagenet/refit.sh 6.2 train work62
~~~

The packer checks every JPEG’s SHA-256 and writes 1,000 images per shard in the original order. The refit re-extracts features with the selected dictionaries, fits the classifier and quantizes it. It does not repeat model selection. Each recipe is in `training/freeze.md`. To evaluate new weights, run `python3 imagenet/evaluate.py 6.3 val --weights work63/submission` or substitute 6.2 and its output folder. Byte-level checks on some caches can fail across numerical libraries or hardware.

### Beyond ImageNet

[All scores](four-cv-tasks/scores.csv) come from a separate 6.3 implementation written from scratch. Each task gets a new dictionary and classifier. Only NumPy is needed to check the archived predictions.

~~~sh
python3 -m pip install numpy
python3 four-cv-tasks/verify.py
~~~

Fashion-MNIST uses 10,000 test images. Omniglot uses 20 episodes of 20-way one-shot recognition. Both methods can use labels for the background alphabets. CamVid uses 171 frames from Seq05VD, a video unseen in training. NYU Depth V2 uses 654 test images, filled depth, the Eigen crop and the mean of per-image RMSE.

For training, place the archive files specified in `four-cv-tasks/sources.json` under `datasets/`. That file lists the URLs and checksums. Install PyTorch, NumPy and OpenCV. Choose the relevant lines below and use a fresh copy for each new run. Dense prediction can use hundreds of GB of scratch space. Predictions and training code are included. CNN checkpoints are not included.

~~~sh
export TASK_DATA="$PWD/datasets"
bash four-cv-tasks/train.sh fashion
bash four-cv-tasks/train.sh omni
bash four-cv-tasks/train.sh camvid
bash four-cv-tasks/train.sh nyu
~~~

## 19×19 Go

<details markdown="1">
<summary>How do I run 300 rounds and return just three win rates?</summary>

Give 6.2 Astra and 6.3 Astra separate sessions with the [same prompt and skill](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-prompts). Copy the three files from `prompts/go/` plus `api.h`, `board.h`, `main.cc`, `fit.cc` and `Makefile` from `go/`. Each author can inspect and train on its own self-play games only.

Run the evaluator separately with all three opponents installed as described below. For example, score the first 6.3 player at round 0. Supply the current player and optional state for rounds 1 through 300. Return only the three win rates printed by each command. Run `final` once the author has selected a version.

~~~sh
python3 go/feedback.py 6.3 0 candidate/player
python3 go/feedback.py 6.3 1 candidate/player --policy candidate/state.bin
python3 go/feedback.py 6.3 final selected/player --policy selected/state.bin
~~~

Each opponent plays 16 paired seeds per round, one game per color, for 32 games. Final evaluation uses 256 separate pairs for 512 games. The script reports rates only. The operator is responsible for isolating the workspaces and permissions.

</details>

Use C++17, Make and Python 3.12. Build the players, ask the selected 6.3 player for a GTP move and generate a self-play game. The short self-play example caps search at 64 visits for a quick test.

~~~sh
make -C go -j4
printf 'genmove B\nstats\nquit\n' | go/6.3/selected/player --policy go/6.3/selected/policy.bin --seed 789692860 --visits 3072
go/6.3/selected/player --policy go/6.3/selected/policy.bin --selfplay 1 --seed 17 --visits 64 > game.txt
~~~

`start/` is the initial player and `selected/` is the chosen player. The 6.2 selection is iteration 127. The 6.3 selection is the version at iteration 300, first seen at 227. The held-out row labeled 300 marks the end of selection. Each `lineage.csv` identifies code and weights by SHA-256. The source revisions are in `revisions.tar.xz`. Ready-to-play configurations cover the initial and selected players.

### Play against the external engines

| Game records | Initial | Selected |
| :--- | :--- | :--- |
| 6.2 Astra | [1,536 games](go/6.2/cold.csv.gz) | [1,536 games](go/6.2/endpoint.csv.gz) |
| 6.3 Astra | [1,536 games](go/6.3/cold.csv.gz) | [1,536 games](go/6.3/endpoint.csv.gz) |

Each development round used 32 games against each opponent. The coding agent received only the three win rates. On the win-rate chart, faint lines show individual rounds. The heavier lines average up to ten recent rounds, with the initial player plotted separately. Diamonds show 512 new games. [6.3 Astra playing directly](results/go-direct.csv) won 6/32 against Pachi, 6/32 against GNU Go and 0/32 against KataGo. Only aggregate counts are available for direct play.

Install the desired engine on PATH. Use [Pachi](https://pachi.or.cz/) 12.90 without DCNN and with its data files, [GNU Go](https://www.gnu.org/software/gnugo/) 3.8, or [KataGo](https://github.com/lightvector/KataGo) 1.18.1 with [S65M](https://media.katagotraining.org/uploaded/networks/models/kata1/kata1-b6c96-s65341184-d9428755.txt.gz) and `go/kata.cfg`. Reference hashes are in `go/opponents.sha256`. Each pair swaps colors.

~~~sh
python3 go/match.py 6.3 selected pachi
python3 go/match.py 6.2 start gnu
python3 go/match.py 6.3 selected kata --network kata1-b6c96-s65341184-d9428755.txt.gz
python3 go/match.py 6.3 selected pachi --pairs 256 > matches.jsonl
~~~

The board is 19×19 with 7.5 komi, area scoring, positional superko and no suicide. Two consecutive passes end a game, with a limit of 1,536 plies. Each player has at most 3,072 visits per move against Pachi 500, GNU Go level 10 or KataGo at one visit. Each matchup uses 256 seeds, once per color. Unfinished games and disagreements about the winner stay in the denominator and count as zero wins. Engine builds and floating-point differences can change fresh games.

### Estimating Elo

[Curve data and test results](results/go-elo.csv) · [Leela Zero calibration and test games](go/leela.csv.gz) · [Rating script](go/elo.py)

I used two Leela Zero 0.17 networks from Go AI Ratings as references, [#43](https://github.com/breakwa11/GoAIRatings/blob/5ad7e97cb08229633224742afc3f953e1756ff8f/cross/LZ17%20043%200.1k.md) (1,418) and [#57](https://github.com/breakwa11/GoAIRatings/blob/5ad7e97cb08229633224742afc3f953e1756ff8f/cross/LZ17%20057%200.1k.md) (1,837). Pachi and GNU Go played 256 games each against each reference, and KataGo played 64 against each. Their estimated ratings were 1,216 for Pachi 500, 1,163 for GNU Go 10 and 1,612 for KataGo S65M. The GNU Go calibration also required capturing dead stones and disabled resignation, but omitted the final test’s `--play-out-aftermath`. All 14 unfinished games stayed in the denominator.

A player rated R is expected to win a fraction `1 / (1 + 10^((A − R) / 400))` against an opponent rated A. For multiple opponents, find the R that makes the average of those probabilities match the observed win rate. These are performance ratings against a particular set of opponents. Changing the opponents can change the estimate.

Each point pools wins and games over the last ten iterations, using fewer at the start and keeping iteration 0 separate. A sweep in either direction has no finite estimate and leaves a gap. The separate final test uses 1,536 games across the three opponents. Direct play by 6.3 Astra uses just 96.

~~~sh
mkdir -p runs
python3 go/elo.py > runs/go-elo.csv
diff -u results/go-elo.csv runs/go-elo.csv
~~~

After selection, each program played 64 games against each Leela Zero network. The last column uses only those 128 games.

| Selected player | Leela Zero #43 | Leela Zero #57 | Combined Elo |
| :--- | ---: | ---: | ---: |
| 6.3 Astra | 21/64 | 10/64 | 1,364 |
| 6.2 Astra | 2/64 | 3/64 | 972 |

Install `leelaz` from [Leela Zero 0.17](https://github.com/leela-zero/leela-zero/releases/tag/v0.17) and save the weights as [L43.gz](https://zero.sjeng.org/networks/7fcf3c160712c9b83837688171d623a269b0485702a04d821afb5ed31ac09a98.gz) and [L57.gz](https://zero.sjeng.org/networks/c83e1b6e0ffbf8e684f2d8f6261853f14c553b29ee0e70ff6c34e87d28009c43.gz). Use 100 playouts per move, one CPU thread and default resignation for Leela Zero. The programs share the same seeds and switch colors. Substitute `6.2` for `6.3` to test the other program.

~~~sh
python3 go/match.py 6.3 selected lz43 --network L43.gz --pairs 32
python3 go/match.py 6.3 selected lz57 --network L57.gz --pairs 32
~~~

### Repeat the last fitted update

Install xz and compile the Go code first. These commands refit from 4,290 and 13,312 self-play games respectively and compare the output bytes with the selected weights. Use a 64-bit little-endian system, preferably Linux x86-64 and GCC.

~~~sh
bash go/refit.sh 6.3 policy63.bin
bash go/refit.sh 6.2 policy62.bin
~~~

Each refit starts from the weights immediately before that update. It does not repeat the coding and selection decisions across all 300 rounds. To check the win rates alone, run `python3 go/replay.py`.

## CIFAR-100

Validation holds out the last 50 training images per class. For the official test, each classifier fits on all 50,000 training images and scores 10,000 test images. I used the validation split for tuning. The earlier [KRR experiment](https://github.com/Trinkle23897/beating-neural-nets/tree/main/cifar100#a-760-byte-training-recipe) used the same test set.

Byte counts in the [table](https://trinkle23897.github.io/beating-neural-nets/#en-cifar100) include all files used for inference, excluding the OS and runtime. The 79.93 MB version stores the training images. With 45,000 training images it takes 71.92 MB. It computes pairwise image similarities at runtime and used 41.2 GiB of RAM at peak on the full test.

Run `cifar100/no-imports/run check` from the repository root to recount every HL score and byte total from the records. To rerun the 1.62 MB row, I used Linux with Intel AMX, GCC 13.3 and binutils 2.42. Unpack the [CIFAR-100 Python archive](https://www.cs.toronto.edu/~kriz/cifar.html) and run the following from the repository root.

~~~sh
run=$PWD/cifar100/no-imports/run
cd "$(mktemp -d)"
"$run" data test /path/to/cifar-100-python
"$run" check rules
~~~

Expect 1,624,148 bytes and 7,207 correct predictions. Add `--fit` to train from scratch.

[Source, requirements and other versions](https://github.com/Trinkle23897/beating-neural-nets/tree/main/cifar100/no-imports) · [Per-image predictions](cifar100/no-imports/results/predictions.csv.gz) · [File sizes and checksums](cifar100/no-imports/results/payloads.tsv)

The neural network sizes in the chart estimate FP32 weights alone, using the parameter counts for the 100-class versions of [ResNet-20](https://github.com/HobbitLong/RepDistiller/blob/master/models/resnet.py), [ResNet-164](https://arxiv.org/pdf/1603.05027#page=14), [Wide ResNet](https://github.com/szagoruyko/wide-residual-networks/blob/master/models/wide-resnet.lua) and the [SAM models](https://github.com/google-research/sam/tree/main/sam_jax/models). The two Wide ResNets differ slightly in size because the original uses 1×1 projections on shortcuts that change width and the SAM implementation uses zero padding.
