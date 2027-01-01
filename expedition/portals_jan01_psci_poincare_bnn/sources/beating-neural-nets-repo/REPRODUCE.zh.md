# 实验复现

用一台普通笔记本就能核对 ImageNet 和 CIFAR-100 的分数，也能把围棋的 6,144 盘测试棋逐盘回放一遍。代码、权重和实验记录都在[仓库](https://github.com/Trinkle23897/beating-neural-nets)里。

只想看看数据，可以直接查 [57 款 Atari](results/atari57.csv)、[11 项 MuJoCo](results/mujoco11.csv)、[四个视觉任务](four-cv-tasks/scores.csv)、[CIFAR-100 逐图预测](cifar100/no-imports/results/predictions.csv.gz)和[围棋逐轮胜率](results/go.csv)。下面也有两版 ImageNet 的逐图预测和围棋的测试棋谱。

## Prompt 和 skill

想让 Astra 重新写一遍程序，按下表给它文件。每个字母代表一次独立会话。6.3 Astra 从零写了第一版 ImageNet 分类器。第一轮四选一，Z 胜出。第二轮从 Z 接着改，胜出的 U 就是正文里 Top-1 达到 66.0% 的那版。

| 实验 | Prompt | Skill | 配套文件 |
| :--- | :--- | :--- | :--- |
| ImageNet 6.2 Astra · 59.3% | [从零开始](prompts/imagenet/6.2/prompt.txt) | 没用 skill | [task.md](prompts/imagenet/6.2/task.md) |
| ImageNet 6.3 Astra · 起点 | [从零开始](prompts/imagenet/6.3/seed.md) | [原版](prompts/imagenet/6.3/original/explore-policy/SKILL.md) | [LBG 全文](https://raw.githubusercontent.com/Trinkle23897/learning-beyond-gradients/01505855120ba5fe801fc0f701b42b7c4594ff81/learning-beyond-gradient.md) |
| 6.3 Astra · 第一轮 | [W、Z](prompts/imagenet/6.3/base.md) / [X、Y](prompts/imagenet/6.3/extended.md) | [原版](prompts/imagenet/6.3/original/explore-policy/SKILL.md) | [task.md](prompts/imagenet/6.3/round-1/task.md) · [LBG 节选](prompts/imagenet/6.3/lbg.md) |
| 6.3 Astra · 第二轮 | [S、T](prompts/imagenet/6.3/base.md) | [原版](prompts/imagenet/6.3/original/explore-policy/SKILL.md) | [task.md](prompts/imagenet/6.3/round-2/task.md) · [LBG 节选](prompts/imagenet/6.3/lbg.md) |
| 6.3 Astra · 第二轮 | [R、U](prompts/imagenet/6.3/revised.md) | [修订版](prompts/imagenet/6.3/revised/explore-policy/SKILL.md) | [task.md](prompts/imagenet/6.3/round-2/task.md) · [LBG 节选](prompts/imagenet/6.3/lbg.md) |
| 灵巧手转笔 · 独立实验 | [起始 prompt](prompts/unitree/prompt.txt) · [后续要求](prompts/unitree/followup.txt) | 无任务专用 skill | [任务](prompts/unitree/TASK.md) · [仿真](prompts/unitree/arena.py) · [准备步骤](https://trinkle23897.github.io/beating-neural-nets/#zh-appendix-unitree) |
| 十九路围棋 · 两版共用 | [从零开始](prompts/go/prompt.txt) | [skill.md](prompts/go/skill.md) | [API.md](prompts/go/API.md) |

围棋的 prompt、所有 skill 和 LBG 阅读材料都保留原文。ImageNet 的长 prompt 和任务说明保留了方法、限制和交付要求，删去了机器配置和调度细节。围棋的 API 按仓库里的接口重写。具体步骤见 [ImageNet](https://trinkle23897.github.io/beating-neural-nets/#zh-appendix-imagenet) 和[围棋](https://trinkle23897.github.io/beating-neural-nets/#zh-appendix-go)。每次生成的程序可能不同。如果只想[核对分数](https://trinkle23897.github.io/beating-neural-nets/#zh-appendix-verify)，不用重跑 HL。

## 获取代码和权重

[仓库](https://github.com/Trinkle23897/beating-neural-nets)用 [Git LFS](https://git-lfs.com/) 管理权重、预测数组和自弈训练数据。先安装 Git 和 Git LFS，再执行下面的命令。私有仓库需要访问权限。

~~~sh
git lfs install
git clone https://github.com/Trinkle23897/beating-neural-nets.git
cd beating-neural-nets
git lfs pull
~~~

如果只想核对分数，在 clone 命令前加 `GIT_LFS_SKIP_SMUDGE=1`，跳过最后一行即可。需要运行模型时再执行 `git lfs pull`。

下面的命令都从仓库根目录执行，建议用 Linux、Bash 和 Python 3.12。各组实验单独建虚拟环境。数据集原图、游戏 ROM 和第三方对手需另备。

## 在笔记本上核对分数

只用 Python 标准库。第二条命令会独立检查落子是否合法，重算终局得分。重新画图需要 NumPy 和 Matplotlib。

~~~sh
python3 verify.py
python3 go/replay.py
python3 -m pip install numpy matplotlib
python3 figures/plot.py
~~~

`verify.py` 从逐局成绩重算 [57 款 Atari](results/atari57.csv) 的均分，分别和 LBG、Agent57 比较，再从 [2,816 局记录](results/mujoco-episodes.csv)重算 [11 项 MuJoCo](results/mujoco11.csv) 的均分和胜平负。ImageNet 的准确率和延迟从逐图记录重算。之前的 CIFAR-100 KRR 实验会逐张重算准确率，核对源码长度和校验值。四项视觉任务在这里读取汇总结果，拉取 LFS 文件后可以从预测重新算。围棋核对 [完整曲线](results/go.csv)的每个点和表里每个分母。重画的三张图在 `runs/` 下。

## Atari 和 MuJoCo

[EnvPool](https://arxiv.org/abs/2206.10558) [1.4.0](https://pypi.org/project/envpool/1.4.0/) 收录了本文的 [104 个 Atari 策略](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/atari/heuristic.py)和 [11 个 MuJoCo 策略](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py)。每个策略都能记历史，运行时只接收公开观测和步数。LBG 的实验用的是 [EnvPool 1.1.1](https://github.com/Trinkle23897/learning-beyond-gradients/blob/720eee2ea26ab72183c0f3614bd97439c0879b75/README.md?plain=1#L88)。

### Atari

~~~sh
python3 -m pip install envpool==1.4.0 numpy==2.2.6 gymnasium==1.2.3 ale-py==0.11.2 opencv-python-headless==4.12.0.88
python3 env/atari.py Breakout --noops 0
python3 env/atari.py DoubleDunk
python3 env/atari.py all57
~~~

脚本从 `envpool.atari.heuristic` 加载策略，Gymnasium 和 ALE 负责开局和计分。

Breakout 零等待开局应得 864 分，Double Dunk 的 31 种开局均分约 23.4。正文的[打砖块录像](figures/breakout.mp4)用的是[同一个策略](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/atari/_paddle.py#L169)，默认开局（种子 743563，先按一帧 FIRE），也拿了 864 分。

表里每局先等 0 到 30 帧，不自动按 FIRE，关闭 sticky actions。每局最多 108,000 帧，含开局等待。策略每 4 帧根据 4 张 84 × 84 灰度图选一次离散动作。LBG 取批量实验最高分，Agent57 取[论文附录](https://proceedings.mlr.press/v119/badia20a/badia20a-supp.pdf#page=16)。三个来源的开局和预处理有差别。

[57 款游戏的对比表](results/atari57.csv)取 [PR #462](https://github.com/sail-sg/envpool/pull/462#user-content-sota-scores) 中 NOOP openings 一列的离散动作均分。脚本按等待帧数查找开局种子。104 款 NoFrameskip 和 8 款 Raw 各跑 31 局，[共 3,472 局](results/atari-openings.csv)。PR 里也能查到[原始分数和种子](https://github.com/sail-sg/envpool/pull/462#issuecomment-8087040439)以及[各游戏实测时的代码版本](https://github.com/sail-sg/envpool/pull/462#user-content-score-versions)。部分开局也用于调试，部分策略在开发时参考了[游戏攻略或模拟器内部信息](https://github.com/sail-sg/envpool/blob/v1.4.0/examples/heuristic/atari_sources.md)。

运行 `python3 env/atari.py MontezumaRevenge` 可复测[灰度版](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/atari/_pyramid.py#L34)，均分 389,348。加上 `--raw`，每帧都看原始 RGB 画面并做决策，均分 413,929。另一次测试把[上限改成 400,000 帧，开启 25% sticky actions](https://github.com/sail-sg/envpool/pull/462#user-content-montezuma-at-the-papers-time-limit)，灰度版均分只有 15,973。

Centipede 用同一策略复测（NumPy 2.3.5），均分从 91,188 变成了 94,979。[OpenBLAS 内核的差异](https://github.com/sail-sg/envpool/pull/462#user-content-across-machines)会影响它在同一帧画面里往左走还是往右走。表里统一用 PR 的实测值。

Seaquest 零等待开局，Linux x86-64 上得了 615,070 分，macOS arm64 上得了 569,800 分。第 9,544 帧，潜艇边缘有个像素，缩放后的灰度值正好是 161.5。OpenCV 在 Linux 上算出来是 161，在 macOS 上是 162。[只在这一帧改这一个像素](https://github.com/sail-sg/envpool/pull/462#issuecomment-8088625760)，就能在同一台 Linux 机器上跑出这两个分数。多拿 45,270 分的那局，策略反倒把敌艇认成了自己。

### MuJoCo

[11 项主表](https://github.com/sail-sg/envpool/blob/v1.4.0/examples/heuristic/README.md#gymnasium-mujoco)用 Linux x86-64、Python 3.12 和 EnvPool 1.4.0 自带的 MuJoCo 3.11.0。每项都用 v5 默认设置，从种子 60,040,000 跑到 60,040,255，失败局也算。

~~~sh
python3 -m pip install envpool==1.4.0 numpy==2.2.6 gymnasium==1.2.3
export NPY_DISABLE_CPU_FEATURES=AVX512F
python3 env/mujoco_eval.py all11
~~~

[11 个任务的策略源码和单项复现命令](env/README.md#mujoco)

在同一台机器上，Ant 默认跑出 6,546.49，关掉 NumPy 的 AVX-512 后是表里的 6,572.79。这时 11 项任务的 [2,816 局](results/mujoco-episodes.csv)都能逐局对上原始记录，包括回报、步数和结束状态。

NN 一列沿用 [PR #461](https://github.com/sail-sg/envpool/pull/461) 的结果。加 `--nn` 会下载表里指定版本的 [Minari checkpoint](results/mujoco11.csv)，用相同的起点和确定性动作复测。HumanoidStandup 的 NN 只看前 45 个观测量。

~~~sh
python3 -m pip install stable-baselines3 sb3-contrib huggingface-hub
NPY_DISABLE_CPU_FEATURES=AVX512F python3 env/mujoco_eval.py all11 --nn
~~~

开发这些策略时参考过已有的步态，也用过[轨迹拟合、进化搜索和策略梯度](https://github.com/sail-sg/envpool/blob/v1.4.0/examples/heuristic/README.md#gymnasium-mujoco)调参。HumanoidStandup 的部分起点也用来挑过策略。[另外 768 局](https://github.com/sail-sg/envpool/pull/461)比的是新旧策略。Pusher 和 Reacher 领先 SAC 的幅度都在两个配对标准误以内。

另有[五局 HalfCheetah 对照](results/halfcheetah.csv)，用 Gymnasium 跑 [LBG 的旧策略](https://github.com/Trinkle23897/learning-beyond-gradients/blob/720eee2ea26ab72183c0f3614bd97439c0879b75/mujoco/halfcheetah/heuristic_halfcheetah_v5.py)和 `envpool.mujoco.gym.heuristic` 里的新版。种子 100 到 104，每局最多 1,000 步。

~~~sh
python3 -m pip install envpool==1.4.0 numpy==2.2.6 'gymnasium[mujoco]==1.2.3' mujoco==3.6.0
python3 env/halfcheetah.py
~~~

新版在 macOS arm64 和 Linux x86-64 上的均分都是 14,921.29。旧版去掉规划后，原表记录的是 macOS 上的 4,785.30，Linux 上复测为 3,976.97。正文的 11,837 来自 [LBG 带在线规划的版本](https://trinkle23897.github.io/learning-beyond-gradients/#zh-halfcheetah-staged-tree-mpc)。

### 灵巧手转笔

<details markdown="1">
<summary>怎么让 6.3 Astra 从零做一遍？</summary>

在有 NVIDIA GPU 的 Linux 机器上，新建一个 Python 3.12 环境。从仓库根目录安装[依赖](prompts/unitree/requirements.txt)，再用[脚本](prompts/unitree/prepare.py)单独导出任务说明和 16 mm 笔的仿真环境。

~~~sh
git lfs pull -I unitree/scene.npz
python -m pip install -r prompts/unitree/requirements.txt
python prompts/unitree/prepare.py ../pen-run
~~~

新开一个会话，只让它访问 `pen-run`，发这份[起始 prompt](prompts/unitree/prompt.txt)。让它自己试动作、看轨迹、想办法打分。跑出第一版后，再发[关于转速和代码长度的补充要求](prompts/unitree/followup.txt)。

定稿后，用 `freeze/nominal/policy.py` 的 `plan(eye)` 在另外 1,024 次随机落笔上独立评测，按[任务说明](prompts/unitree/TASK.md)计分。下面的 CPU 命令用来跑视频里的成品。

</details>

[这 365 字节](unitree/365b.py)里存了 8 个手势，每个手势有 22 个关节角。程序根据笔刚下落时的高度和朝向，决定从哪儿开始循环。之后每 120 毫秒换一个手势，再也不用看笔。

迭代时，程序根据仿真里笔的位置、朝向和转过的角度给自己打分。宇树原来的任务是把笔放在手里，跟着示范转。我改成从空中接住笔，怎么转都行。视频里两边用的是同一组 1,024 次随机落笔，365 字节的程序成功了 913 次（89.2%），宇树的网络加上参考动作选择器成功了 71 次（6.9%）。

把笔从 16 mm 换成 17.6 mm，原版成功了 869 次（84.9%），[调整握法后](unitree/365b-thick.py)成功了 923 次（90.1%）。1.3 秒是脚本读取原笔的 8 秒仿真轨迹、计算新关节角并写出代码的用时。没拿粗笔练过一次。

[评测脚本](unitree/eval.py)和仿真场景都在仓库的 `unitree/` 目录下。单独建一个 Python 3.12 环境，用 CPU 就能跑。默认测另一组 128 次落笔，成功率会有波动。

~~~sh
git lfs pull -I unitree/scene.npz
python -m pip install numpy==2.2.6 mujoco==3.15.0
python unitree/eval.py
python unitree/eval.py --thick
python unitree/eval.py --thick unitree/365b-thick.py
~~~

手腕固定，每次从随机高度和角度松开笔。手要碰到笔，60 秒内笔不能落地，还得转够 10 个有效净圈。反着转会抵消，笔竖起来转几乎不算。

想自己迭代，把 `unitree/365b.py` 复制成 `unitree/mine.py`，改完跑 `python unitree/eval.py unitree/mine.py`，默认都用种子 845230 到 845357。加 `--view --trials 1` 看一次，macOS 上打开仿真窗口用 `mjpython`。

## ImageNet

<details markdown="1">
<summary>想重新跑 HL，给 Astra 哪些文件？</summary>

每个会话用一个空目录。把[表中](https://trinkle23897.github.io/beating-neural-nets/#zh-appendix-prompts)对应的 prompt 发给 Astra，配套文件放在根目录，skill 放在 `explore-policy/SKILL.md`。不要把整个仓库、别组的输出或验证集交给它。

- 6.2 只给题目、`task.md` 和开发数据，可附上 `imagenet/6.2/training/dataio.py`。不提供 LBG 或探索 skill。
- 6.3 的第一版读的是 `learning-beyond-gradient.md` 全文。那次单独划分了 1,265,167 张 fit 和 16,000 张 dev。后两轮沿用源码，换了数据划分，重新拟合起点。两轮都只读 `lbg.md` 节选。
- 每轮开四个独立会话。第一轮给同一份起点源码 `seed/`，第二轮再给第一轮胜出的 `start/`。先按当轮 `task.md` 准备起点和开发集预测。四份程序都定稿后，按 dev 上 Top-1 命中数选，平手再看 Top-5，仍平手按字母顺序。选完才能加入另外 20,000 张训练图。

以下命令给 6.2 或 6.3 后两轮准备开发数据。只给各自的会话提供对应的 `data/`。准备全量重训数据时去掉 `--development`，另选一个新目录。

~~~sh
python3 imagenet/prepare.py 6.2 train run62/data --development
python3 imagenet/prepare.py 6.3 train run63/data --development
~~~

仓库里没有 6.3 第一版的数据划分、第一轮的部分辅助脚本和中间缓存。想直接从第二轮起点 Z 开始，用 `imagenet/6.3/training/` 下的 `start/`、`seed/` 和 `starter.npz`。在 `start/` 的可写副本里放入开发数据 `data/`，按第二轮 `task.md` 的顺序重建缓存。下面的重训命令可以直接使用入选程序。

</details>

逐图记录包括真值、前五个预测和单图耗时。下载 [6.2 Astra](imagenet/6.2/evaluation/valid.csv.gz)、[6.3 Astra](imagenet/6.3/evaluation/valid.csv.gz)、[类别对照表](imagenet/6.3/evaluation/classes.csv)或 [TorchVision 的计时记录](results/torchvision.csv.gz)。

两版最终均使用 1,281,167 张训练图，种子 0。开发阶段用 1,245,167 张拟合，16,000 张选型，另外 20,000 张留到最后。6.3 从已有版本继续做了两轮四选一，再用全部训练图拟合。6.2 采用修复内存占用后的程序。程序目录里的 `choice/` 对应开发阶段，最终推理用 `model/`。

### 推理和计时

安装 PyTorch、NumPy 和 Pillow。AlexNet 和 ResNet-18 另需匹配的 TorchVision。准备一张照片，或把官方验证集的 50,000 张 JPEG 放在 `val/` 下，保留文件名和原始字节。

6.3 的启发式分类器默认使用 `--device auto`，按 **CUDA GPU → Apple GPU（MPS）→ CPU** 的顺序选择可用设备，并把所选设备打印到标准错误流。也可用 `--device cuda`、`mps` 或 `cpu` 指定设备。指定的设备不可用时会报错退出。图片仍在 CPU 上解码。

6.2、AlexNet 和 ResNet-18 仍需 CUDA。6.2 另需 Triton。

~~~sh
git lfs pull -I imagenet/6.3/model/data.pt
python3 imagenet/evaluate.py 6.3 figures/pen-spin.jpg
python3 imagenet/evaluate.py 6.3 photo.jpg --device mps
python3 imagenet/evaluate.py 6.3 photo.jpg --device cpu
~~~

想在 Mac 上从零写一个新分类器，可以用自己的 ImageNet 训练图挑几个类别，试试[小规模编程提示](prompts/imagenet/6.3/mac.md)。练习保留原始类别编号，单独划分开发集。`--weights` 会执行提交目录里的 Python 代码，请只加载可信的目录。直接运行上面的成品无需提示或重训。

原实验环境为 Python 3.12、CUDA 13、PyTorch 2.11、NumPy 2.3.5 和 Pillow 12。在其他设备上，6.3 的两处矩阵乘法会把已舍入的半精度输入转成 FP32 再计算。不同设备的排序和耗时可能有差异。要使用原实验的 CUDA 路径，加上 `--device cuda`。

~~~sh
python3 imagenet/evaluate.py 6.3 photo.jpg
python3 imagenet/evaluate.py 6.3 val --save predictions63.csv
python3 imagenet/evaluate.py 6.2 val --save predictions62.csv
python3 imagenet/evaluate.py alexnet val
python3 imagenet/evaluate.py resnet18 val
~~~

类别编号从 0 开始，按 WNID 排序，映射见各自的 `evaluation/classes.csv`。另外还保留了 ImageNetV2 Matched Frequency 的结果，单独计分。正文只用官方验证集 50,000 张。6.3 的 Top-1 命中 32,997 张，Top-5 命中 41,948 张。

权重按部署参数文件字节数除以 1,048,576 计算。P95 在 H200 上逐张测量，预热后从 CPU 已解码的 RGB 开始，到 CPU 拿到前五个类别为止，含预处理和同步。机器和软件版本会影响延迟。AlexNet 和 ResNet-18 的正文准确率来自 TorchVision V1，延迟来自实测。

### 从原图重新拟合

将 [ImageNet-1K](https://www.image-net.org/challenges/LSVRC/2012/) 训练集按 `train/n01440764/n01440764_10026.JPEG` 这样的结构解压。两条命令任选其一，输出目录必须尚不存在。脚本使用两张可见 CUDA 设备，需为分片和中间特征准备数百 GB 空间。

~~~sh
bash imagenet/refit.sh 6.3 train work63
bash imagenet/refit.sh 6.2 train work62
~~~

打包器逐张校验 SHA-256，按原顺序每千张写一片。代码使用选定的视觉词典重新提取特征、拟合并量化分类器，不重复开发阶段的选型。训练细节见各版 `training/freeze.md`。新模型在 `work63/submission/` 或 `work62/submission/`。配合推理包，使用 `python3 imagenet/evaluate.py 6.3 val --weights work63/submission` 测试。部分缓存有逐字节校验，数值库或硬件差异可能导致校验失败。

### ImageNet 之外的四项视觉任务

[查看全部分数](four-cv-tasks/scores.csv)。这里沿用 6.3 另一版从零实现的方法，各任务重新学习字典和分类器。核验只需 NumPy。

~~~sh
python3 -m pip install numpy
python3 four-cv-tasks/verify.py
~~~

Fashion-MNIST 用 10,000 张测试图。Omniglot 测 20 轮，每轮 20 选 1，两种方法都可用训练字母表的标签。CamVid 取训练时没见过的 Seq05VD 视频，共 171 帧。NYU Depth V2 用 654 张测试图、填补深度和 Eigen 裁剪，先逐图算 RMSE 再取平均。

重训时，按 `four-cv-tasks/sources.json` 的链接和校验值准备所需数据集的原始压缩文件，放进 `datasets/`。安装 PyTorch、NumPy 和 OpenCV。在没有旧训练输出的目录中，运行所需的行。密集预测的中间特征会占用数百 GB。仓库保留预测和训练代码，没有 CNN 检查点。

~~~sh
export TASK_DATA="$PWD/datasets"
bash four-cv-tasks/train.sh fashion
bash four-cv-tasks/train.sh omni
bash four-cv-tasks/train.sh camvid
bash four-cv-tasks/train.sh nyu
~~~

## 十九路围棋

<details markdown="1">
<summary>想从零跑 300 轮，怎么只把三个胜率告诉 Astra？</summary>

给 6.2 Astra 和 6.3 Astra 各开一个独立会话，使用[同一份 prompt 和 skill](https://trinkle23897.github.io/beating-neural-nets/#zh-appendix-prompts)。给它 `prompts/go/` 的三个文件和 `go/` 下的 `api.h`、`board.h`、`main.cc`、`fit.cc`、`Makefile`。自弈棋谱可以看，训练也只能用自己的自弈棋谱。

评测在独立目录执行。先按下文装好三个对手。以 6.3 为例，首版测第 0 轮，随后每轮换上当前棋手和可选权重，把轮号递增到 300。只把命令输出的三个胜率发回去。选定版本后才能运行 `final`。

~~~sh
python3 go/feedback.py 6.3 0 candidate/player
python3 go/feedback.py 6.3 1 candidate/player --policy candidate/state.bin
python3 go/feedback.py 6.3 final selected/player --policy selected/state.bin
~~~

每轮每个对手 16 组种子，交换黑白，共 32 盘。终测另用 256 组，共 512 盘。脚本只汇总胜率，目录和权限隔离由评测方负责。

</details>

使用 C++17、Make 和 Python 3.12。先编译，给 6.3 入选版发一条 GTP 指令，再让它自弈一局。自弈示例把搜索上限降到了 64，方便快速试跑。

~~~sh
make -C go -j4
printf 'genmove B\nstats\nquit\n' | go/6.3/selected/player --policy go/6.3/selected/policy.bin --seed 789692860 --visits 3072
go/6.3/selected/player --policy go/6.3/selected/policy.bin --selfplay 1 --seed 17 --visits 64 > game.txt
~~~

`start/` 是首版，`selected/` 是入选版。6.2 选中第 127 轮。6.3 选中第 300 轮的版本，它最早在第 227 轮出现。表里的 300 表示选型完成。每版的 `lineage.csv` 把每轮的源代码和权重对应到 SHA-256，`revisions.tar.xz` 保存历次源码。只提供首版和入选版可直接对弈的配置。

### 换对手测一遍

| 测试棋谱 | 首版 | 入选版 |
| :--- | :--- | :--- |
| 6.2 Astra | [1,536 盘](go/6.2/cold.csv.gz) | [1,536 盘](go/6.2/endpoint.csv.gz) |
| 6.3 Astra | [1,536 盘](go/6.3/cold.csv.gz) | [1,536 盘](go/6.3/endpoint.csv.gz) |

开发阶段每轮对每个对手下 32 盘，写代码的模型只看到三个胜率。胜率图上的细线是逐轮成绩，粗线取最近十轮均值，首版单列。菱形标出另外 512 盘独立测试的胜率。[6.3 Astra 裸下](results/go-direct.csv)对 Pachi、GNU Go 和 KataGo 分别赢了 6/32、6/32 和 0/32，只保留了汇总数字。

把 [Pachi](https://pachi.or.cz/) 12.90 无 DCNN 版及其数据文件、[GNU Go](https://www.gnu.org/software/gnugo/) 3.8 或 [KataGo](https://github.com/lightvector/KataGo) 1.18.1 安装好，确保相应命令在 PATH 中。KataGo 用 [S65M](https://media.katagotraining.org/uploaded/networks/models/kata1/kata1-b6c96-s65341184-d9428755.txt.gz) 和 `go/kata.cfg`。原文件校验值见 `go/opponents.sha256`。默认下两盘，交换黑白。

~~~sh
python3 go/match.py 6.3 selected pachi
python3 go/match.py 6.2 start gnu
python3 go/match.py 6.3 selected kata --network kata1-b6c96-s65341184-d9428755.txt.gz
python3 go/match.py 6.3 selected pachi --pairs 256 > matches.jsonl
~~~

十九路，贴 7.5 子，数子法，全局同形禁着，禁止自杀。双方连续停一手结束，上限 1,536 手。每手最多 3,072 次搜索，对手分别为 Pachi 500、GNU Go 10、KataGo 1 visit。每组 256 个种子，每个种子各执黑白一次。胜负判断不一致或未完成的棋计入分母，不计胜。程序版本和浮点实现会影响新对局。

### Elo 是怎么算的？

[逐轮 Elo 和独立测试](results/go-elo.csv) · [Leela Zero 标定赛和补测棋谱](go/leela.csv.gz) · [估分脚本](go/elo.py)

我用 Go AI Ratings 上的两档 Leela Zero 0.17 当参照，[#43](https://github.com/breakwa11/GoAIRatings/blob/5ad7e97cb08229633224742afc3f953e1756ff8f/cross/LZ17%20043%200.1k.md)（1,418 分）和 [#57](https://github.com/breakwa11/GoAIRatings/blob/5ad7e97cb08229633224742afc3f953e1756ff8f/cross/LZ17%20057%200.1k.md)（1,837 分）。Pachi 和 GNU Go 对这两档各下 256 盘，KataGo 各下 64 盘。用实战胜率反推，Pachi 500 约 1,216 分，GNU Go 10 约 1,163 分，KataGo S65M 约 1,612 分。给 GNU Go 估分时，和终测一样要求提净死子、禁止认输，但没开 `--play-out-aftermath`。14 盘未完成的对局也计入分母。

棋手的分数为 R，对手为 A，预期胜率为 `1 / (1 + 10^((A − R) / 400))`。同时对几家估分时，找一个 R，让对各家的预期胜率取平均后等于实际总胜率。图里的 Elo 是对这组对手的表现分，换一组对手可能会变。

每个点合并最近 10 轮的胜局和盘数再估分。前 9 轮有几轮算几轮，第 0 轮单列。全胜或全负无法得到有限的估计，留空。终测单独算，三家合计 1,536 盘。6.3 Astra 裸下只有 96 盘。

~~~sh
mkdir -p runs
python3 go/elo.py > runs/go-elo.csv
diff -u results/go-elo.csv runs/go-elo.csv
~~~

两版棋手定稿后，分别跟两档 Leela Zero 各下了 64 盘。最后一列只用这 128 盘估分。

| 终版 | Leela Zero #43 | Leela Zero #57 | 合计 Elo |
| :--- | ---: | ---: | ---: |
| 6.3 Astra | 21/64 | 10/64 | 1,364 |
| 6.2 Astra | 2/64 | 3/64 | 972 |

用 [Leela Zero 0.17](https://github.com/leela-zero/leela-zero/releases/tag/v0.17) 的 `leelaz`，把权重保存为 [L43.gz](https://zero.sjeng.org/networks/7fcf3c160712c9b83837688171d623a269b0485702a04d821afb5ed31ac09a98.gz) 和 [L57.gz](https://zero.sjeng.org/networks/c83e1b6e0ffbf8e684f2d8f6261853f14c553b29ee0e70ff6c34e87d28009c43.gz)。每手 100 次模拟，单线程，CPU，允许 Leela Zero 按默认设置认输。两版用相同种子交换黑白。测另一版，把下面的 `6.3` 改成 `6.2`。

~~~sh
python3 go/match.py 6.3 selected lz43 --network L43.gz --pairs 32
python3 go/match.py 6.3 selected lz57 --network L57.gz --pairs 32
~~~

### 重做最后一次拟合

安装 xz 并按上面的方法编译。两条命令分别回放入选版本最后一次更新用到的 4,290 和 13,312 盘自弈数据，比较新旧权重的字节。用 64 位小端系统，建议 Linux x86-64 配 GCC。

~~~sh
bash go/refit.sh 6.3 policy63.bin
bash go/refit.sh 6.2 policy62.bin
~~~

这一步从该次更新前的权重开始。300 轮里每次改代码、挑版本的决策没有自动重演。只想核对正文胜率，直接运行 `python3 go/replay.py` 即可。

## CIFAR-100

验证时从训练集每类留出最后 50 张，测试时用全部 5 万张重新拟合，再对官方 1 万张测试图打分。验证集用来调过参，之前的 [KRR 实验](https://github.com/Trinkle23897/beating-neural-nets/tree/main/cifar100#a-760-byte-training-recipe)也用过同一个测试集。

[表中](https://trinkle23897.github.io/beating-neural-nets/#zh-cifar100)的字节数包含推理用到的程序和数据，不含操作系统和运行时。79.93 MB 那版把训练图片也存了下来，验证时只存 45,000 张，大小是 71.92 MB。这版运行时会算图片两两之间的相似度，完整测试的峰值内存是 41.2 GiB。

在仓库根目录跑 `cifar100/no-imports/run check` 就能从记录里重算整张表的 HL 分数和字节数。复现 1.62 MB 这一行，我用的是支持 Intel AMX 的 Linux 机器、GCC 13.3 和 binutils 2.42。下载并解压 [CIFAR-100 Python 版](https://www.cs.toronto.edu/~kriz/cifar.html)，从仓库根目录运行下面的命令。

~~~sh
run=$PWD/cifar100/no-imports/run
cd "$(mktemp -d)"
"$run" data test /path/to/cifar-100-python
"$run" check rules
~~~

应该输出 1,624,148 字节，认对 7,207 张。加上 `--fit` 可以从头训练。

[源码、运行环境和其他版本](https://github.com/Trinkle23897/beating-neural-nets/tree/main/cifar100/no-imports) · [逐图预测](cifar100/no-imports/results/predictions.csv.gz) · [逐文件大小和校验值](cifar100/no-imports/results/payloads.tsv)

对照图中神经网络只算 FP32 权重，参数量按 [ResNet-20](https://github.com/HobbitLong/RepDistiller/blob/master/models/resnet.py)、[ResNet-164](https://arxiv.org/pdf/1603.05027#page=14)、[Wide ResNet](https://github.com/szagoruyko/wide-residual-networks/blob/master/models/wide-resnet.lua) 和 [SAM](https://github.com/google-research/sam/tree/main/sam_jax/models) 的 100 类模型结构估算。两版 Wide ResNet 的参数量略有差异，原版用 1×1 卷积给捷径升维，SAM 版补零。
