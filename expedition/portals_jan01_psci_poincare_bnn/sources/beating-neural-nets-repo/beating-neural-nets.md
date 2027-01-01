# Beating Neural Nets with Code

> [Jiayi Weng](https://trinkle23897.github.io/cv/)

Code 是人工智能最早的形式，而人工智能也终将回归到 code。

![笑眯眯的 code 拳打 AlexNet，脚踢 Deep RL。](figures/code-vs-nets.jpeg)

半年前，我在 [Learning Beyond Gradients](https://trinkle23897.github.io/learning-beyond-gradients/#zh)（LBG）里专门[提过 ImageNet](https://trinkle23897.github.io/learning-beyond-gradients/#zh-section-6)。

> 在我目前认知范围内，我想不出有个 agent 能搓出一个纯 Python code、不用神经网络去解决 ImageNet。

半年后，6.3 Astra 写出来了。

ImageNet Top-1 66.0%，超过了 AlexNet 的 56.5%，离 ResNet-18 的 69.8% 还差不到 4 个百分点。这个分类器从头到尾都没用神经网络（NN），也没用梯度下降。

这让我开始怀疑，半年前我测到的究竟是 Heuristic Learning 的上限，还是当时 coding agent 的上限？更进一步，神经网络真的是构成通用人工智能（AGI）的必要条件吗？

我觉得神经网络可能只是实现通用人工智能的一个中间态。假如我们有了第一代 NN AGI，那么我们完全可以让它通过 Heuristic Learning，手搓一个不依赖任何神经网络的 Heuristic AGI 出来。

听起来有点天方夜谭。虽然今天还不能用这么做，但是现在其实已经可以用 6.3 Astra 手搓一个 ImageNet 分类器，不用任何神经网络和梯度下降就可以暴打 AlexNet。

以下实验代码均由 6.2 Astra 和 6.3 Astra 生成，均用 max 档，意味着大家现在就可以复现。

## Heuristic Learning

比如让你写个程序玩[打砖块游戏](https://trinkle23897.github.io/learning-beyond-gradients/#zh-breakout)，你会怎么写？

<video src="figures/breakout.mp4" poster="figures/breakout.png" width="256" height="336" autoplay muted loop playsinline controls aria-label="打砖块实录。球还在往左飞，挡板已经往右移动，等球撞墙弹回来。"><a href="figures/breakout.mp4">打砖块实录。球还在往左飞，挡板已经往右移动，等球撞墙弹回来。</a></video>

一个简单的策略是先让挡板追着球跑。然后玩两把发现不对：球都撞墙弹回来了，为啥还追它？不如算算它会落在哪儿，提前过去等着。于是改了几行代码，又玩了两把。

接球的办法就是 policy，整个过程就叫 [Heuristic Learning](https://trinkle23897.github.io/learning-beyond-gradients/#zh)（HL）。用梯度下降训练一个 policy，每一步更新的是神经网络的权重。用 HL 训练一个 policy，一次更新是由任何形式的智能提供反馈，直接修改 policy 本身的代码。

## Why Not Just Write Code?

[Vals AI](https://www.vals.ai/research/hand-built-language-model) 让 coding agent 写代码生成一个 NN 来解决问题。我看完的第一反应是，为啥不直接写代码解决问题，而是还要绕一层不必要的 NN？为什么几乎当前所有 AI researchers 都会下意识地有这种思维惯性，认为有些任务只能用 NN 解决？

我觉得 NN 可能是人类智力稀缺条件下的一个 workaround。

让一个人判断一张照片里有没有猫，可能只需要一秒钟。让他写一个能认猫的程序，可能够他研究一辈子。

神经网络提供了一种非常经济地使用人类智力的方式。我们只需要收集大量这样的判断，写一些比较粗粒度的代码，定义好网络结构，剩下的事情就可以交给梯度下降了。整个过程是以最小化人类操作数为目的，达成拟合目标。

但假如我们生活在一个拥有无限人类智力的平行宇宙呢？我既可以找 100 万个人，每人花一秒钟，帮我标注 100 万张图片；也可以让这 100 万个人每人花一辈子，从不同的角度研究怎么把这个程序写出来。前者是 NN 的路径，后者是 HL 的路径。

虽然现在还没有 100 万个 research scientist 可以用，但是多开几个 Codex 会话倒是挺容易的，并且随着时间的推移，Codex提供的智能水平会不断指数上升，也就意味着 HL 的成本会指数下降，直到有一天 HL 可以彻底替代 NN 写出来一个 Heuristic AGI。

## Some Evidence

半年前我在 LBG 里专门举了两个例子来说明 Heuristic Learning 的局限性：一个是 Montezuma’s Revenge，折腾了半天，最高打了 400 分；另一个是 ImageNet，我连怎么下手都没想出来。半年过去了，我决定都再试一次。

### Beating Deep RL on Atari and MuJoCo

用 [DQN](https://arxiv.org/abs/1312.5602) 玩 Atari 游戏是一项划时代的工作。

之前我用 GPT-5.4 做这些任务，还得一个个费劲地啃。这次我直接让 6.3 Astra 把 [EnvPool 1.4.0](https://github.com/sail-sg/envpool/releases/tag/v1.4.0) 里的 [104 款 Atari 游戏](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/atari/heuristic.py)和 [11 个 MuJoCo 任务](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py)都平推了一遍。

我在 [LBG](https://trinkle23897.github.io/learning-beyond-gradients/#zh-montezuma) 里专门拿 Montezuma’s Revenge 来讲 heuristic 的局限。当时最高打了 400 分，这次平均打了 389,348 分。只看两次都测过的 [57 款 Atari 游戏](results/atari57.csv)，拿今天的平均分去打半年前的最高分，53 胜 2 平 2 负。

<details markdown="1">
<summary>Atari 实验结果</summary>

| Atari | [LBG 批量最高分](https://trinkle23897.github.io/learning-beyond-gradients/#zh-atari57) | NN 均分 · [Agent57](https://proceedings.mlr.press/v119/badia20a.html) | [HL 均分（6.3 Astra）](https://github.com/sail-sg/envpool/pull/462#user-content-sota-scores) |
| :--- | ---: | ---: | ---: |
| Beam Rider | 4,834 | **300,509.80** | 122,030 |
| Breakout | 435 | 790.40 | **864** |
| Enduro | 138 | 2,367.71 | **2,372** |
| Pong | 21 | 20.67 | **21** |
| Q*bert | 29,525 | **580,328.14** | 146,528 |
| Seaquest | 760 | **999,997.63** | 632,103 |
| Space Invaders | 2,270 | 48,680.86 | **70,345** |
| Montezuma’s Revenge | 400 | 9,352.01 | **389,348** |

前 7 款是 [2013 年那篇 DQN 论文](https://arxiv.org/pdf/1312.5602#page=6)选的。最后一款是我加的。拿全部 57 款的均分和 Agent57 比，19 胜 1 平 37 负。

*LBG 取批量实验最高分，不含单独调试打砖块的成绩。Agent57 取自[论文附录](https://proceedings.mlr.press/v119/badia20a/badia20a-supp.pdf#page=16)。HL 用灰度图，每 4 帧做一次决策，关闭 sticky actions，每局最多 108,000 帧，取 [31 种开局](results/atari-openings.csv)的均分。三组实验的开局和预处理有差异。*

同样是这 31 种开局，如果让 policy [看原始 RGB 画面，每帧做一次决策](https://github.com/sail-sg/envpool/pull/462#user-content-raw-scores)，Montezuma’s Revenge 的均分能到 413,929。

</details>

到了 MuJoCo，我让 [Minari 的 NN](results/mujoco11.csv) 和 heuristic 从[相同的 256 个起点](results/mujoco-episodes.csv)各跑一遍。按平均回报算，11 个任务里，heuristic 7 胜 1 平 3 负。

<details markdown="1">
<summary>MuJoCo 实验结果</summary>

| MuJoCo v5 | [LBG 均分](https://trinkle23897.github.io/learning-beyond-gradients/#zh-ant-halfcheetah) | NN 均分 | [HL 均分（6.3 Astra）](https://github.com/sail-sg/envpool/blob/v1.4.0/examples/heuristic/README.md#gymnasium-mujoco) |
| :--- | ---: | ---: | ---: |
| Ant | 6,006 | [SAC](https://proceedings.mlr.press/v80/haarnoja18b.html) 5,829 | **6,573** |
| HalfCheetah | 11,837 | [TQC](https://proceedings.mlr.press/v119/kuznetsov20a.html) **17,634** | 14,720 |
| Hopper | — | [SAC](https://proceedings.mlr.press/v80/haarnoja18b.html) **4,108** | 3,794 |
| Humanoid | — | [TQC](https://proceedings.mlr.press/v119/kuznetsov20a.html) **10,370** | 9,717 |
| HumanoidStandup | — | [SAC](https://proceedings.mlr.press/v80/haarnoja18b.html) 391,702 | **393,579** |
| InvertedDoublePendulum | — | [SAC](https://proceedings.mlr.press/v80/haarnoja18b.html) 9,355.980 | **9,359.875** |
| InvertedPendulum | — | [SAC](https://proceedings.mlr.press/v80/haarnoja18b.html) 1,000 | 1,000 |
| Pusher | — | [SAC](https://proceedings.mlr.press/v80/haarnoja18b.html) −24.847 | **−24.747** |
| Reacher | — | [SAC](https://proceedings.mlr.press/v80/haarnoja18b.html) −3.297 | **−3.290** |
| Swimmer | — | [SAC](https://proceedings.mlr.press/v80/haarnoja18b.html) 316.08 | **378.99** |
| Walker2d | — | [SAC](https://proceedings.mlr.press/v80/haarnoja18b.html) 6,956 | **7,406** |

LBG 只报过 Ant 和 HalfCheetah，都是带在线规划的 5 局均分。HalfCheetah 当时是 11,837 分。这次拿掉额外的模拟器，只看姿态和速度，回到 [LBG 的 5 个起点](https://trinkle23897.github.io/learning-beyond-gradients/#zh-halfcheetah-staged-tree-mpc)上[单独复测](results/halfcheetah.csv)，均分 **14,921**。表里的 14,720 是 256 局的均分。

</details>

每个任务都有自己的 policy，调用起来都是同一行。

```python
action = policy(obs, step)
```

policy 只看公开的观测和当前步数，可以自己记历史。它读不到 `env` 的内部状态，不调用 NN，运行时连一个 token 都不用。

不过，Montezuma’s Revenge 我半年前好歹还打了 400 分。ImageNet 我当时连怎么下手都想不出来。

### Beating AlexNet Without a Neural Net

这次我给 6.2 Astra 和 6.3 Astra 各开了个新会话，让它们从零做 [ImageNet-1K](https://arxiv.org/abs/1409.0575) 分类，Top-1 越高越好。交出来的程序从训练到推理都不能用 NN、预训练特征或梯度下降。我没指定算法，结果它俩都选了 [Fisher Vector](https://link.springer.com/article/10.1007/s11263-013-0636-x) 来提特征，用 [ridge regression](https://homepages.math.uic.edu/~lreyzin/papers/ridge.pdf) 来分类。

这招放在 2012 年的 ImageNet 比赛里，能拿第几？我翻了下[比赛记录](https://arxiv.org/pdf/1409.0575#page=18)。那年 ISI 用 Fisher Vector 提特征，用 [Passive-Aggressive 算法](https://www.jmlr.org/papers/v7/crammer06a.html) 训练分类器，拿了第二。排在它前面的只有 [AlexNet](https://proceedings.neurips.cc/paper_files/paper/2012/hash/c399862d3b9d6b76c8436e924a68c45b-Abstract.html)。这俩神经网络居然想到一块儿去了，给当年的亚军换个分类器，再去打当年的冠军。

我拿 6.3 早先写的代码做了两轮四选一。每轮开 4 个新会话，让它们各改一版，拿开发集里的 16,000 张图比 Top-1。第一轮谁赢，第二轮就都从它那版接着改。

最后用完整训练集把第二轮胜出的那版重新训了一遍，在官方验证集上跑出了开头的 66.0%。我没有仔细调各种东西，相信 HL 的实力应该远不止于此。

#### 6.3 写的 ImageNet policy 长啥样？

![同一只猫，缩放到 9 个尺寸。图块的差异汇成 Fisher Vector，ridge 给 1,000 个类别打分。前 25 名各参考 512 个相关类别的分数复查，调分后再从全部 1,000 类里选前 5 名。](figures/imagenet-policy.webp)

整个推理过程一共 237 行 Python。拿波斯猫举个例子。

程序把照片缩放到 9 个尺寸，从像素算出颜色和边缘方向，再统计各个图块跟训练集里学到的 992 种常见图案的差异。这样一张照片就变成了 239,072 个数，也就是 Fisher Vector。

把这些数加权求和，就有了波斯猫的分数。权重哪来的？训练集里波斯猫标 1，其他标 0。用 ridge regression 可以把 1,000 个类别的权重一起直接解出来，而不是用梯度下降。伪代码如下：

```python
# X 是训练图的特征，Y 是标签
# D 是正则项，x 是新图的特征
W = solve(X.T @ X + D, X.T @ Y)
scores = x @ W
```

到这里就可以取 Top-5 了。但 6.3 还写了个挺有意思的 heuristic。

假如波斯猫进了前 25，盖住它自己的分数，光看另外 512 个类别的分数，还能认出波斯猫吗？

哪 512 个？拿训练集里所有波斯猫的照片，挑出除它自己以外平均分最高的 512 类。

```python
# S 是训练图在各个类别上的分数
other = {}
for c in range(1000):
    mask = Y[:, c] == 1
    avg = S[mask].mean(0)
    avg[c] = -float("inf")
    _, other[c] = avg.topk(512)
```

我把波斯猫这一行 dump 出来看了一眼，前四名居然是安哥拉兔、博美、京巴和仓鼠。第五名才是猫。

那越像兔子，波斯猫应该加分还是扣分？

打个比方。假如程序看到真波斯猫时，往往觉得既像兔子又像博美，认错时却只觉得像兔子，那下次两项一起高就给波斯猫加分，只有兔子高就扣分。

实际程序把 512 个分数放在一起，算这次更像真波斯猫还是更像以前的误报。给前 25 名调完分，再从全部 1,000 类里取 Top-5。

6.3 写的是怎么复查。至于认波斯猫得看它像不像兔子，这事是程序自己从 ImageNet 里学出来的。

| ImageNet-1K | Top-1 | Top-5 | 权重文件（MiB） | H200 单图 P95（ms） |
| :--- | ---: | ---: | ---: | ---: |
| [AlexNet](https://proceedings.neurips.cc/paper_files/paper/2012/hash/c399862d3b9d6b76c8436e924a68c45b-Abstract.html) · [TorchVision](https://docs.pytorch.org/vision/stable/models/generated/torchvision.models.alexnet.html) | 56.5% | 79.1% | 233.09 | 17.38 |
| HL（6.2 Astra） | 59.3% | 79.5% | 62.28 | 21.54 |
| HL（6.3 Astra） | 66.0% | 83.9% | 62.18 | 20.77 |
| [ResNet-18](https://arxiv.org/abs/1512.03385) · [TorchVision](https://docs.pytorch.org/vision/stable/models/generated/torchvision.models.resnet18.html) | 69.8% | 89.1% | 44.66 | 20.98 |

表里两版 HL policy 的 Top-1 和 Top-5 都超过了 AlexNet。

#### Does It Work Beyond ImageNet?

这套 Fisher + ridge 会不会只在 ImageNet 上 work？我拿 6.3 写的代码和卷积神经网络（CNN）比了 4 个 CV 任务。两边用同一批数据，都从零开始训。

| 任务 | 指标 | Fisher + ridge | CNN |
| :--- | :--- | ---: | ---: |
| [Fashion-MNIST](https://github.com/zalandoresearch/fashion-mnist) · 服饰分类 | 准确率 ↑ | 93.61% | 94.77% |
| [Omniglot](https://github.com/brendenlake/omniglot) · 单样本识字（20 选 1） | 准确率 ↑ | 90.00% | 93.25% |
| [CamVid](https://mi.eng.cam.ac.uk/research/projects/VideoRec/CamVid/) · 街景分割（未见视频） | mIoU ↑ | 45.1 | 55.2 |
| [NYU Depth V2](https://cs.nyu.edu/~fergus/datasets/nyu_depth_v2.html) · 单目深度估计 | 逐图 RMSE 均值（米）↓ | 0.83 | 0.71 |

半年前我在 LBG 里留了句「我想不出」，这次干脆留个可以被打脸的预测：

把 6.3 Astra 换成下一代模型，照样从零开始。我猜最后留下的 policy 依然不用 NN、不用梯度下降，ImageNet-1K 的 Top-1 就能超过 TorchVision 版 ResNet-18 的 69.8%，并且在其他 CV 任务上能超过 CNN。

### Beating the Teacher at Go in 2,000 Lines

[AlphaGo](https://www.nature.com/articles/nature16961) 是一项划时代的工作。

我让 6.3 Astra (max) 跟一个还算可以的围棋 AI [Pachi 500](https://pachi.or.cz/) 下了 32 盘十九路围棋。每一手都把棋盘发给它，让它回一个坐标。6 胜 26 负，花了一共两天时间。

那让它从零写个程序替自己下呢？更惨。第一版跟同一档 Pachi 下了 512 盘，只赢了 1 盘。

[AlphaGo Zero](https://www.nature.com/articles/nature24270) 里，NN 负责两件事。policy 告诉蒙特卡洛树搜索（MCTS）优先算哪几手，value 估计当前局面有多大胜算。棋手在 MCTS 的指导下跟自己下棋，再拿每一步的搜索结果和最后的输赢训练 NN。

如果把 MCTS 和 self-play 都留下，单把 NN 拿掉，换成 HL 呢？

6.3 写的 Heuristic 棋手用棋形统计表和决策树给落点打分。想知道局面好不好，就快速模拟双方接下来怎么走，再数子估分。它把搜索时好不容易算出来的结论记下来，变成下次的条件反射。比如，碰到某种棋形，程序一开始总给某一手打低分，仔细一算却又总觉得这手棋值得下。程序就根据这些自弈记录调高它的分数。上次想了半天才找到的好棋，成了下次的第一反应。

Heuristic 棋手只用自弈棋谱训练，全程不用 NN 和梯度下降，只改代码，每一轮自行决定如何晋级。每轮结束，我让 Heuristic 棋手和外部固定对手 Pachi 500 / GNU Go 10 / KataGo S65M 各下 32 盘。6.3 能拿到的外部反馈只有对这三个对手的胜率，这 96 盘棋的棋谱它一盘都看不到，它拿着这三个数回去看自弈棋谱、改代码。

我给 6.2 Astra 也发了同一份 prompt，两边各跑 300 轮，蓝线和橙线分别是 6.3 和 6.2 写的棋手，紫红色虚线是 6.3 Astra 裸下。

![Win rate against Pachi 500 over 300 iterations of 19×19 self-play. 6.3 Astra playing directly won 6/32 games (18.75%).](figures/go19-pachi.png)

6.3 这边一共下了 36,000 盘自弈。选好版本，关掉 6.3，再跟 Pachi 下 512 盘。这次赢了 384 盘，胜率 75%。

连 MCTS 算在内，棋手的代码一共约 2,000 行 C++。自弈学到的东西存在一份 34.9 MiB 的文件里，包括不同棋形下各个落点的分数、怎么应对上一手的统计，以及用来判断每块地最后归谁的决策树和统计表。

换个对手呢？选好版本后，我把两边的首版和终版都拿去独立测试，跟三个对手各下 512 盘。表里是胜率（胜局数/总局数）。

| 十九路棋手 | Pachi 500 | [GNU Go](https://www.gnu.org/software/gnugo/) 10 | [KataGo](https://github.com/lightvector/KataGo) S65M（1 visit） |
| :--- | ---: | ---: | ---: |
| 6.2 Astra · 首版 | 0%（0/512） | 0%（0/512） | 0%（0/512） |
| 6.2 Astra · 终版 | 15.6%（80/512） | 15.8%（81/512） | 0.6%（3/512） |
| 6.3 Astra · 首版 | 0.2%（1/512） | 0.6%（3/512） | 0.2%（1/512） |
| 6.3 Astra · 终版 | **75.0%**（384/512） | **54.5%**（279/512） | **12.5%**（64/512） |

这大概是多少 Elo？我拿两档 [Leela Zero](https://github.com/leela-zero/leela-zero) 给这三个对手[估了个分](https://trinkle23897.github.io/beating-neural-nets/#zh-appendix-elo)，再用胜率倒推。按这三个对手的战绩算，6.3 Astra 裸下大概 920 分，它写的棋手大概 1,290 分。

![十九路围棋 300 轮的 Elo 曲线。蓝线和橙线分别是 6.3 和 6.2 Astra 写的棋手，右侧标出五个对手的 Elo 和 6.3 Astra 裸下的 923 分。](figures/go19-elo.png)

我猜换成下一代模型，用 HL 从 0 开始训，应该用不了 300 轮就能把对这三个对手的胜率再往上提一大截，搞不好 Elo 能直接上 5000。

## Some Thoughts

我重新翻了一下 [LBG](https://trinkle23897.github.io/learning-beyond-gradients/#zh-section-6)，本文开头引用的那句话前面还有一句。

> 它受制于代码的表达能力，比如复杂感知和长程泛化。

仔细想想，我当时怎么拿一个 coding agent 写不出来的例子，去论证 code 的表达能力有问题呢？这半年 Python 的表达能力好像并没有什么变化。

Atari 和 MuJoCo 的实验告诉我们，如果 env 足够简单，外部智能提供的反馈足够有效，我们甚至可以在一个小时内用代码迭代出一个拿满分的 policy。

ImageNet 的实验告诉我们，随着外部智能水平的提升，原来觉得很难用 heuristic 解决的问题，也开始可以被解决了。

围棋实验更有意思。同样是烧 6.3 Astra 的 token，让它自己去下棋，对 Pachi 的胜率只有 18.75%。让它去迭代一个下棋的 policy，迭代完了连 token 都不用烧了，胜率反而有 75%。

从这个角度来看，当前 LLM 生成 code 的过程，其实就是在编译智能。

那么 Heuristic Learning 的上限究竟在哪里？

### Heuristic AGI

回到前面那个平行宇宙。

假如我真的有 100 万个 research scientist 可以用，我为啥只让他们研究怎么认猫？

我能不能直接让他们研究怎么造 AGI？

这个宇宙里的人可以投入任意多的智能，直接在程序构成的离散空间里搜索、验证、修改、组合各种解决问题的方法。

我觉得在这样的一个平行宇宙里，他们很有可能真的会从 0 开始手搓一个巨大无比的专家系统，实现一个完全不依赖 NN 的 AGI。姑且把它叫做 Heuristic AGI。

### Beyond Model, Neural Network and LLM

首先一个问题，什么是 model？

比如前面实验里，ImageNet 分类器有 62.2 MiB，Heuristic 棋手的 model size 是 34.9 MiB。假如我把里面某个权重和棋形对应的分数拿出来，直接 hardcode 到代码里面，那么这个 model 就变小了吗？假如我把所有的决策树都展开成 if-else 写到代码里呢？

所以 code 也是 model。比如 CNN 里面，weight 是学出来的，有些 rule 在我手搓网络结构的时候就已经写进去了。这种 heuristic 大家一般管它叫 inductive bias。

假如我知道怎么把所有的 rule 都写进 code 里面，那我就可以直接手搓一个 Heuristic AGI 了。

反过来，假如我们把一个 AGI 理解为一个掌握了所有 rule 的程序，那么可以尝试用这个视角重新理解一下目前大家在做的事情：

- Pretraining 相当于从海量数据中抽取 rule，往 NN 里面塞，看看能塞进去多少。
- Architecture search 相当于给这些 rule 找一个合适的表示方式，让同一个规模的 NN 能容纳更多的 rule，并且更容易从数据里面提取这些 rule。
- Scaling law 里面，除了算力，还有什么在 scale？我猜是 NN 学会的 rule 的个数。把这个数画出来，放大了看应该是一级一级的台阶。只不过 rule 实在太多了，反映在 loss 上就像一条连续的曲线。
- RL 相当于在不断试错的过程中发现一些很有用的 rule，再把它们写进 policy 里面。
- Distillation 相当于把大模型学到的 rule 教给小模型。如果有些 rule 小模型的结构本身就表达不出来，那么这部分误差怎么训也消不掉。

更进一步，prompt、skills 和模型权重也可以统一起来看：比如我想让 Codex 每次改完代码都跑一遍测试。这条 rule 可以写进 prompt，写进 skill，也可以用 RL 训进 weight 里，他们的执行效果应该是一样的。

按这个思路推下去，RL as a Service 是个伪命题。一个成熟的 AGI 理论上应该有能力自己从 customized context 里面提取出解决问题所需要的 rule。如果我把同样的信息提供给它，它却一定要经过 RL finetune 才能学会怎么做，那么我会觉得这个 NN 的那套 rule 还没 train 到位，离 AGI 还有距离。

<span id="zh-how-small"></span>
以及为什么 NN 还能被压缩？我猜是因为用当前的 NN 结构去表示一套 rule，本身就有大量的冗余。比如 [SqueezeNet](https://arxiv.org/abs/1602.07360) 换了个 arch，用 AlexNet 1/50 的参数就达到了相近的准确率。最近 [Wenhao Chai](https://wenhaochai.com/blogs/swe-pretrain.html) 甚至从 0 开始训了一个几十 M 参数的 model，就已经能解出一些 SWE-bench Verified 的题目了。换一个 arch，同样的一堆 rule 可能只需要原来几十分之一的参数就能表示。

那假如连 NN 这个限制都去掉呢？假如我们可以从 0 开始手搓一个 code，用 HL 的方式以 test + 重构的方法，能最小化表示这些 rule set 的话，那么理论上我们可以得到智能的最小表示，也许可能非常小，和人脑功耗差不多。

<span id="zh-cifar100"></span>受 [Dmitry](https://x.com/DmitryRybin1/status/2136751578006909082) 启发，我用 HL 写了个 [CIFAR-100](https://www.cs.toronto.edu/~kriz/cifar.html) 分类器。没 import 任何东西，也没用 kernel ridge regression。连程序带学出来的 rule 一共才 [1.62 MB](https://github.com/Trinkle23897/beating-neural-nets/tree/main/cifar100/no-imports#results-without-reference-photos)，在测试集上居然跑到了 72.07%，比 [ResNet-20](https://arxiv.org/pdf/1910.10699#page=6) 的 69.06% 还高。另一版把训练图片也存了下来，一共 [79.93 MB](https://github.com/Trinkle23897/beating-neural-nets/tree/main/cifar100/no-imports#results-that-require-the-training-photos)，跑到了 79.66%，只比 [2016 年的 Wide ResNet-28-10](https://arxiv.org/pdf/1605.07146#page=10) 低 1.49 个百分点。

[![CIFAR-100 测试集 Top-1。1.62 MB 的 HL 分类器是 72.07%，介于 ResNet-20 的 69.06% 和 ResNet-164 的 75.67% 之间。HL 统计推理所需的全部文件，神经网络只估算 FP32 权重。下表列出了完整分数。](cifar100/no-imports/results/published.svg)](cifar100/no-imports/results/published.svg)

<details markdown="1">
<summary>CIFAR-100 实验结果</summary>

| [CIFAR-100](https://trinkle23897.github.io/beating-neural-nets/#zh-appendix-cifar100) | Val Top-1 | Test Top-1 |
| :--- | ---: | ---: |
| HL · [758 B](https://github.com/Trinkle23897/beating-neural-nets/blob/main/cifar100/no-imports/python/triples.py) | 12.30% | 11.90% |
| HL · [1,696 B](https://github.com/Trinkle23897/beating-neural-nets/blob/main/cifar100/no-imports/wasm/predict.c) | 21.88% | 21.85% |
| HL · [4,079 B](https://github.com/Trinkle23897/beating-neural-nets/blob/main/cifar100/no-imports/python/patches.py) | 31.36% | 31.99% |
| HL · [16,380 B](https://github.com/Trinkle23897/beating-neural-nets/blob/main/cifar100/no-imports/python/cooccur.py) | 42.24% | 43.47% |
| HL · [21,192 B](https://github.com/Trinkle23897/beating-neural-nets/blob/main/cifar100/no-imports/native/pairs.s) | 48.12% | 50.09% |
| HL · [69,240 B](https://github.com/Trinkle23897/beating-neural-nets/blob/main/cifar100/no-imports/native/pairs.s) | 54.44% | 56.96% |
| [ResNet-20](https://arxiv.org/pdf/1910.10699#page=6) | — | 69.06% |
| HL · [1,624,148 B](https://github.com/Trinkle23897/beating-neural-nets/blob/main/cifar100/no-imports/native/rules.c) | 72.02% | 72.07% |
| [ResNet-164](https://arxiv.org/pdf/1603.05027#page=10) · Pre-activation | — | 75.67% |
| HL · [79,925,292 B](https://github.com/Trinkle23897/beating-neural-nets/blob/main/cifar100/no-imports/native/photos.c) | 79.32% | 79.66% |
| [Wide ResNet-28-10](https://arxiv.org/pdf/1605.07146#page=10) · Dropout | — | 81.15% |
| [Wide ResNet-28-10](https://arxiv.org/pdf/2010.01412#page=6) · AutoAugment + SAM | — | 87.2% |
| [PyramidNet + ShakeDrop](https://arxiv.org/pdf/2010.01412#page=6) · AutoAugment + SAM | — | 89.7% |

存训练图片那版，跑验证集用 71,921,900 字节，跑测试集用 79,925,292 字节。

</details>

### Robotics

半年前我在 [LBG](https://trinkle23897.github.io/learning-beyond-gradients/#zh-section-6) 里设想，机器人可以先用 hierarchical HL 积累经验，再定期把这些经验训回 NN 里。现在，假如我已经有一段代码可以很好地解决这个问题了，我为啥还要再训一个 NN 去拟合这段代码？机器人可以用 HL 动态生成代码策略来解决问题。如果下次遇到相同的问题，就复用之前的解法，相当于有了一个 cache，可以节约智能。

前面 11 个 MuJoCo 任务，都可以用 HL 生成代码直接解决。我相信，随着前沿模型的智能水平提升，今天要花一个小时才能写出来的控制策略，以后可能只需要一分钟。再下一代，可能只需要一秒钟就能生成一个更好的控制策略。

如果上述情况可以实现，那么遇到一个新的场景，比如一段台阶高低不一的楼梯，机器人可以在走过去的十秒钟里写好一个 policy，再在模拟器里试几遍。刚看见这段楼梯的时候还不会上，走到跟前就会了。下次遇到类似的楼梯，直接复用这个 policy 就行了。

从这个角度来看，条件反射可能就是智能的 cache。

*12 月 28 日补记*　我发完这篇文章 4 天后，宇树[宣布开源灵巧手转笔的仿真环境](https://x.com/UnitreeRobotics/status/2137506962111955271)。[6.3 Astra](https://help.openai.com/en/articles/9624314-model-release-notes) 发布得更早，不用担心它在预训练时就见过[宇树这套代码](https://github.com/unitreerobotics/unitree_dex5s_pen_spin)。

我只给了个能交互的宇树的灵巧手环境，没给任何仓库里面的 human demo 和 reward。最后用 HL 搓了 [365 字节的 Python](unitree/365b.py)，让灵巧手接住从空中掉下来的笔，再转上一分钟，[成功率 89.2%](https://trinkle23897.github.io/beating-neural-nets/#zh-appendix-unitree)。甚至还具有一定的泛化能力，当笔粗了 10% 之后成功率还有 85%。拿之前的转笔轨迹，**只花了 1.3 秒**就算出了[新的握法](unitree/365b-thick.py)，成功率又到了 90%。

<video src="figures/pen-spin.mp4?v=11" poster="figures/pen-spin.jpg" width="1088" height="612" autoplay muted loop playsinline controls aria-label="灵巧手接住落笔，用 8 个手势循环转笔。笔加粗 10% 后，红字标出了为调整握法改动的关节角。"><a href="figures/pen-spin.mp4?v=11">灵巧手接住落笔，用 8 个手势循环转笔。笔加粗 10% 后，红字标出了为调整握法改动的关节角。</a></video>

### 当前的 RSI 路线是正确的吗？

我理解的 [recursive self-improvement（RSI）](https://www.sciencedirect.com/science/article/pii/S0065245808604180)，就是让 AI 自己发现更合适的结构和算法来改进自己。假如我们已经有了第一代 AGI，让它去做 research，研究怎么造第二代 AGI，那么第二代 AGI 还会是 NN 吗？

我觉得用 NN 做 RSI 最大的问题是迭代一次实在是太慢了。发现一个问题，收集数据，做实验，验证想法，再把这个想法 scale up 到 frontier model 上面，完全无法以秒级别来迭代。有些想法甚至需要重新跑一遍 pretraining 才能验证。

如果是一个 Heuristic AGI，理论上我可以直接去看解决这个问题的代码是怎么写的，哪里写得不对就改哪里，跑一下 regression test，可能几秒钟就完成了一次迭代。并且它还支持 continual learning，因为只需要修改特定的行为，其他无关行为可以使用 test 来确保依然保持不变，不会发生灾难性遗忘。

假如能把 Heuristic AGI 的行为 formalize，我既能解释它为啥这么做，也能验证它有没有遵守我定的 rule，align 起来应该也容易不少。

当然也有可能我们一直沿着 NN 这条路做下去。从一个很简单的 [Transformer](https://arxiv.org/abs/1706.03762) 开始，不断做 architecture search，结构越来越复杂，从数据里提取 rule 的效率越来越高。说不定到最后，光是结构本身就包含了足够多的 rule，连训练都省了，随机初始化就能 work。这不也相当于手搓了一个巨大的 Heuristic AGI 吗？

![coding agent 浇出一棵长代码的树。树上长出来的 code，能不能也拿起水壶，浇出下一棵树？](figures/code-grows-code.webp)

前面在讨论 Heuristic AGI 的可行性的时候，我假设了一个拥有无限人类智力的平行宇宙。其实假如我们真的用 NN 训练出来了一个 AGI，那么我能同时让多少个 AGI 帮我做 research，基本上就取决于我有多少算力了。如果算力足够的话，这个平行宇宙好像就近似实现了。

既然如此，那为啥不直接让第一代 NN AGI 帮我们手搓一个 Heuristic AGI 出来？如果这件事情可以 work 的话，那么接下来就可以直接用 code 迭代 code 了。

用神经网络造 AGI 是今天的最优解，是因为我们手上还没有 AGI。

## 免责声明

本文仅代表个人观点，不代表公司立场。文中讨论与任何公司具体项目、产品规划或内部工作无关。

## 致谢

感谢 [Siping Wang](https://github.com/wangsiping97)，本文的很多灵感都来自我们平时的讨论。

感谢 [Tairan He](https://tairanhe.com/)、[Chenyang Zhao](https://zhaochenyang20.github.io/Chayenne/)、[Zhezheng Luo](https://www.linkedin.com/in/zhezheng-luo-707394231)、[Jiashuo Liu](https://ljsthu.github.io/) 和 [Cheng Lu](https://luchengthu.github.io/) 的反馈。

## 引用

如果需要在 LaTeX 里引用这篇文章，可以用下面的 BibTeX。

```bibtex
@misc{weng2026beating_neural_networks_with_code,
  title = {{Beating Neural Nets with Code}},
  author = {Weng, Jiayi},
  year = {2026},
  month = dec,
  howpublished = {\url{https://trinkle23897.github.io/beating-neural-nets/}},
  note = {Blog post}
}
```

## [附录：实验复现](REPRODUCE.zh.md)

<nav class="adjacent" aria-label="继续阅读">
  <a rel="prev" href="https://trinkle23897.github.io/learning-beyond-gradients/#zh"><small>← 上一篇</small> Learning Beyond Gradients</a>
</nav>
