# Beating Neural Nets with Code

> [Jiayi Weng](https://trinkle23897.github.io/cv/)

Code was the first form of artificial intelligence. I think it’ll be the last, too.

![A smiling piece of code punches AlexNet and kicks Deep RL in one move.](figures/code-vs-nets.jpeg)

Six months ago, in [Learning Beyond Gradients](https://trinkle23897.github.io/learning-beyond-gradients/#en) (LBG), I [wrote this about ImageNet](https://trinkle23897.github.io/learning-beyond-gradients/#en-section-6).

> With what I know today, I cannot imagine an agent writing pure Python code, without a neural network, to solve ImageNet.

Six months later, 6.3 Astra wrote it.

It got 66.0% top-1 accuracy on ImageNet, ahead of AlexNet at 56.5% and less than four percentage points shy of ResNet-18 at 69.8%. The classifier used no neural networks (NNs) or gradient descent at any point from training through inference.

What had I measured six months ago? The limits of Heuristic Learning (HL), or the limits of the coding agents I had at the time? For that matter, do we need neural networks to build artificial general intelligence (AGI)?

My guess is that neural networks may just be a stepping stone to AGI. Once we’ve built our first AGI with neural nets, I think we can have it use Heuristic Learning to build a Heuristic AGI that doesn’t rely on neural nets at all.

Sounds a bit far-fetched. We can’t do that yet, but we can already get 6.3 Astra to write an ImageNet classifier that handily beats AlexNet without using neural nets or gradient descent.

6.2 Astra and 6.3 Astra wrote all the code for the experiments below. I used the max setting for both, so you can reproduce these experiments yourself today.

## Heuristic Learning

Say I asked you to write a program to play [Breakout](https://trinkle23897.github.io/learning-beyond-gradients/#en-breakout). Where would you start?

<video src="figures/breakout.mp4" poster="figures/breakout.png" width="256" height="336" autoplay muted loop playsinline controls aria-label="Breakout gameplay. The paddle heads right before the ball bounces off the left wall."><a href="figures/breakout.mp4">Breakout gameplay. The paddle heads right before the ball bounces off the left wall.</a></video>

You might have the paddle chase the ball. A couple of games in, you’d notice something. The ball’s about to bounce off the wall. Why am I still chasing it? I could just work out where it’ll land and be there waiting. So you change a few lines of code and play a couple more games.

The way you decide where to move the paddle is your policy. That whole process is [Heuristic Learning](https://trinkle23897.github.io/learning-beyond-gradients/#en). With gradient descent, each update changes the weights of a neural network. With HL, the feedback can come from any form of intelligence. Each update changes the policy’s code directly.

## Why Not Just Write Code?

[Vals AI](https://www.vals.ai/research/hand-built-language-model) had coding agents write code to build a neural net to solve a problem. My first thought was, why not just write code to solve the problem? Why bother with the neural net in the middle? And why do almost all of us doing AI research today instinctively assume that some problems can only be solved with neural nets?

I sometimes think neural networks are a workaround for the scarcity of human intelligence.

Ask someone whether there’s a cat in a photo. It might take them a second. Ask them to write a program that can do the same thing, and they might spend a lifetime on it.

Neural networks are an extraordinarily economical way to use human intelligence. We collect a lot of judgments like that, write some high-level code, pick an architecture, and leave the rest to gradient descent. The idea is to fit the data with as little human intervention as possible.

But what if we lived in a parallel universe with an unlimited supply of human intelligence? I could get a million photos labeled by asking a million people for a second apiece. Or I could ask each of those million people to spend a lifetime figuring out how to write that program, each from a different angle. The first is how we train neural nets. The second is HL.

I don’t have a million research scientists at my disposal yet. But it’s pretty easy to open a few more Codex sessions. I expect the intelligence I get from Codex to grow exponentially and the cost of HL to fall just as fast. Eventually, I think we’ll be able to use HL to write a Heuristic AGI that dispenses with neural nets altogether.

## Some Evidence

Six months ago in LBG, I picked two examples to illustrate the limits of Heuristic Learning. I spent ages on Montezuma’s Revenge and topped out at 400. On ImageNet, I didn’t even know where to start. Six months later, I decided to give both another try.

### Beating Deep RL on Atari and MuJoCo

Getting [DQN](https://arxiv.org/abs/1312.5602) to play Atari was a landmark in AI.

Back then, I was grinding through these tasks one at a time with GPT-5.4. This time I asked 6.3 Astra to tackle all [104 Atari games](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/atari/heuristic.py) and [11 MuJoCo tasks](https://github.com/sail-sg/envpool/blob/v1.4.0/envpool/mujoco/gym/heuristic.py) in [EnvPool 1.4.0](https://github.com/sail-sg/envpool/releases/tag/v1.4.0) in one go.

In [LBG](https://trinkle23897.github.io/learning-beyond-gradients/#en-montezuma), I used Montezuma’s Revenge to illustrate the limits of heuristics. My best score back then was 400. This time I averaged 389,348. On the [57 Atari games](results/atari57.csv) I tested both times, I put today’s average up against my previous best. 53 wins, 2 ties, 2 losses.

<details markdown="1">
<summary>Atari results</summary>

| Atari | [LBG best in batch](https://trinkle23897.github.io/learning-beyond-gradients/#en-atari57) | NN mean · [Agent57](https://proceedings.mlr.press/v119/badia20a.html) | [HL mean (6.3 Astra)](https://github.com/sail-sg/envpool/pull/462#user-content-sota-scores) |
| :--- | ---: | ---: | ---: |
| Beam Rider | 4,834 | **300,509.80** | 122,030 |
| Breakout | 435 | 790.40 | **864** |
| Enduro | 138 | 2,367.71 | **2,372** |
| Pong | 21 | 20.67 | **21** |
| Q*bert | 29,525 | **580,328.14** | 146,528 |
| Seaquest | 760 | **999,997.63** | 632,103 |
| Space Invaders | 2,270 | 48,680.86 | **70,345** |
| Montezuma’s Revenge | 400 | 9,352.01 | **389,348** |

The first seven games come from the [2013 DQN paper](https://arxiv.org/pdf/1312.5602#page=6). I added the last one. Comparing mean scores with Agent57 across all 57 games, I got 19 wins, 1 tie and 37 losses.

*LBG reports the best score from the batch runs, excluding the separate Breakout experiment. Agent57 scores come from the [paper’s supplement](https://proceedings.mlr.press/v119/badia20a/badia20a-supp.pdf#page=16). HL uses grayscale frames and acts every four frames. I averaged [31 starts](results/atari-openings.csv) per game with sticky actions off and a limit of 108,000 frames. The opening conditions and preprocessing differ across the three columns.*

On the same 31 starts, a [policy that acts on every raw RGB frame](https://github.com/sail-sg/envpool/pull/462#user-content-raw-scores) averaged 413,929 on Montezuma’s Revenge.

</details>

For each MuJoCo task, I ran a [Minari neural policy](results/mujoco11.csv) and the heuristic from the [same 256 starting states](results/mujoco-episodes.csv). Going by mean return across the 11 tasks, the heuristics had 7 wins, 1 tie and 3 losses.

<details markdown="1">
<summary>MuJoCo results</summary>

| MuJoCo v5 | [LBG mean](https://trinkle23897.github.io/learning-beyond-gradients/#en-ant-and-halfcheetah) | NN mean | [HL mean (6.3 Astra)](https://github.com/sail-sg/envpool/blob/v1.4.0/examples/heuristic/README.md#gymnasium-mujoco) |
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

LBG reported just Ant and HalfCheetah, each averaged over five episodes with online planning. On HalfCheetah I got 11,837 back then. This time I took out the extra simulator. The policy just looks at pose and velocity. I [ran it again](results/halfcheetah.csv) from [the original five starts](https://trinkle23897.github.io/learning-beyond-gradients/#en-halfcheetah-staged-tree-mpc) and got **14,921**. The 14,720 in the table is the average over 256 episodes.

</details>

Each task has its own policy. I call all of them the same way.

```python
action = policy(obs, step)
```

The policy sees the public observation and the step count. It can keep its own history. It can’t peek inside `env`, never calls a neural network and doesn’t use a single token at runtime.

At least I’d managed to score 400 points on Montezuma’s Revenge six months ago. With ImageNet, I didn’t even know where to start.

### Beating AlexNet Without a Neural Net

I opened two fresh sessions, one with 6.2 Astra and one with 6.3 Astra. I asked them to start from scratch on [ImageNet-1K](https://arxiv.org/abs/1409.0575) and get the highest top-1 accuracy they could. Their programs couldn’t use neural nets, pretrained features or gradient descent, even during training. I left the choice of algorithm up to them. Both picked [Fisher vectors](https://link.springer.com/article/10.1007/s11263-013-0636-x) to extract features and [ridge regression](https://homepages.math.uic.edu/~lreyzin/papers/ridge.pdf) for classification.

How far did Fisher vectors get you in the 2012 ImageNet competition? I [looked it up](https://arxiv.org/pdf/1409.0575#page=18). ISI paired Fisher vectors with a classifier trained using a [passive-aggressive algorithm](https://www.jmlr.org/papers/v7/crammer06a.html). It came in second, behind only [AlexNet](https://proceedings.neurips.cc/paper_files/paper/2012/hash/c399862d3b9d6b76c8436e924a68c45b-Abstract.html). Somehow both neural nets had the same idea. Give the runner-up a different classifier and a rematch with the champion.

I ran two rounds of selection starting from an earlier version of 6.3’s code. In each round I gave the same code to four fresh sessions and compared their revisions by top-1 accuracy on 16,000 development images. All four sessions in round two started from the winner of round one.

I retrained the winner of round two on the full training set. It scored 66.0% top-1 on the official validation set. I didn’t spend much time tuning all the details. I think HL can do a lot better.

#### What does 6.3 Astra’s ImageNet policy look like?

![Patches from nine scales of a cat photo form a Fisher vector. Ridge scores 1,000 classes. Each of the top 25 gets a second look using 512 related scores, then the top five come from all 1,000 classes.](figures/imagenet-policy.webp)

The inference code 6.3 wrote comes to 237 lines of Python. How does it recognize a Persian cat?

It resizes the photo to nine different scales, works out colors and edge directions from the pixels, then measures how the patches differ from 992 common patterns learned from the training set. That turns a photo into 239,072 numbers, or one Fisher vector.

A weighted sum of those numbers gives us the Persian cat score. Where do the weights come from? Give every Persian cat in the training set a 1 and everything else a 0. With ridge regression we can solve directly for the weights of all 1,000 classes at once, without gradient descent. Here’s the pseudocode.

```python
# X holds features, Y labels
# D sets the penalty
W = solve(X.T @ X + D, X.T @ Y)
scores = x @ W  # new photo x
```

We could take the top five and call it a day. But 6.3 came up with a neat heuristic for double-checking the top 25.

Say Persian cat makes the top 25. If I cover up its score, can you still tell it’s a Persian cat just by looking at the scores of 512 other classes?

Which 512? Take all the Persian cats in the training set and see which other classes score highest on average.

```python
# S holds training image scores
other = {}
for c in range(1000):
    mask = Y[:, c] == 1
    avg = S[mask].mean(0)
    avg[c] = -float("inf")
    _, other[c] = avg.topk(512)
```

I dumped the row for Persian cat. The first four entries were Angora rabbit, Pomeranian, Pekingese and hamster. I had to get to number five to find a cat.

So if the picture looks a lot like a rabbit, should the Persian cat score go up or down?

Suppose real Persian cats tend to score high on both rabbit and Pomeranian, while false alarms tend to score high on rabbit alone. Next time both scores are high, give Persian cat a boost. If only rabbit scores high, lower the Persian cat score.

The program uses all 512 scores together to decide whether the pattern looks more like a real Persian cat or a past false alarm. After adjusting the top 25, it picks the top five out of all 1,000 classes.

6.3 wrote the code for double-checking a prediction. The program learned from ImageNet that it helps to check for rabbits when you’re trying to spot a Persian cat.

| ImageNet-1K | Top-1 | Top-5 | Weights (MiB) | H200 single-image p95 (ms) |
| :--- | ---: | ---: | ---: | ---: |
| [AlexNet](https://proceedings.neurips.cc/paper_files/paper/2012/hash/c399862d3b9d6b76c8436e924a68c45b-Abstract.html) · [TorchVision](https://docs.pytorch.org/vision/stable/models/generated/torchvision.models.alexnet.html) | 56.5% | 79.1% | 233.09 | 17.38 |
| HL (6.2 Astra) | 59.3% | 79.5% | 62.28 | 21.54 |
| HL (6.3 Astra) | 66.0% | 83.9% | 62.18 | 20.77 |
| [ResNet-18](https://arxiv.org/abs/1512.03385) · [TorchVision](https://docs.pytorch.org/vision/stable/models/generated/torchvision.models.resnet18.html) | 69.8% | 89.1% | 44.66 | 20.98 |

Both HL policies beat AlexNet on both top-1 and top-5.

#### Does It Work Beyond ImageNet?

Could Fisher + ridge be a trick that only works on ImageNet? I tested 6.3’s code against convolutional neural networks (CNNs) on four more vision tasks. Both sides trained from scratch on the same data.

| Task | Metric | Fisher + ridge | CNN |
| :--- | :--- | ---: | ---: |
| [Fashion-MNIST](https://github.com/zalandoresearch/fashion-mnist) · Clothing classification | Accuracy ↑ | 93.61% | 94.77% |
| [Omniglot](https://github.com/brendenlake/omniglot) · One-shot character recognition (20-way) | Accuracy ↑ | 90.00% | 93.25% |
| [CamVid](https://mi.eng.cam.ac.uk/research/projects/VideoRec/CamVid/) · Street segmentation (unseen video) | mIoU ↑ | 45.1 | 55.2 |
| [NYU Depth V2](https://cs.nyu.edu/~fergus/datasets/nyu_depth_v2.html) · Monocular depth | Mean per-image RMSE (m) ↓ | 0.83 | 0.71 |

Six months ago, I put “I cannot imagine” in writing. This time I’ll make a prediction you can hold me to.

Replace 6.3 Astra with the next generation and start from scratch again. My bet is that the resulting policy will beat TorchVision’s ResNet-18 at 69.8% top-1 on ImageNet-1K, still without neural networks or gradient descent. I think it’ll beat CNNs on other vision tasks too.

### Beating the Teacher at Go in 2,000 Lines

[AlphaGo](https://www.nature.com/articles/nature16961) was a landmark in AI.

I had 6.3 Astra (max) play 32 games of 19×19 Go against a decent Go engine, [Pachi 500](https://pachi.or.cz/). Every turn I sent it the board and asked for a coordinate. Two days later, it had six wins and 26 losses.

What if I had it write a program from scratch to play in its place? Even worse. The first version won just one game in 512 against the same Pachi.

In [AlphaGo Zero](https://www.nature.com/articles/nature24270), the neural net has two jobs. The policy tells Monte Carlo tree search (MCTS) which moves to explore first. The value estimates how likely the player is to win from the current position. The program plays itself using MCTS, then trains the network on the search results at each move and the eventual outcome of the game.

What if we kept MCTS and self-play, took out just the neural net, and tried HL?

The heuristic player 6.3 wrote scores moves with tables of local patterns and decision trees. To judge the position, it quickly plays out continuations for both sides and counts the area each controls. It remembers what it took all that searching to figure out. The next time, it’s a reflex. Say the program keeps giving a move a low score in a certain shape. Every time it actually reads out the position, though, it likes the move. So it uses its self-play records to bump up the score. The move it had to think so hard to find last time is now the first one it considers.

The heuristic player trains only on its own games, without a neural net or gradient descent. At the end of each round it plays 32 games apiece against Pachi 500, GNU Go 10 and KataGo S65M. All 6.3 gets back is one win rate per opponent. It never sees the moves from any of those 96 games. With those three numbers and the self-play records, 6.3 edits the code and decides which version to keep.

I gave 6.2 Astra the same prompt. Both ran for 300 iterations. Blue and orange show the win rates of the programs written by 6.3 and 6.2. The dashed purple line shows 6.3 playing directly.

![Win rate against Pachi 500 over 300 iterations of 19×19 self-play. 6.3 Astra playing directly won 6/32 games (18.75%).](figures/go19-pachi.png)

The 6.3 program played 36,000 games against itself. I picked the version to keep, switched 6.3 off, and played another 512 games against Pachi. This time the program won 384. That’s 75%.

Including MCTS, the player is about 2,000 lines of C++. What it learned from self-play fits in a 34.9 MiB file. It stores move scores for different shapes, how to answer the previous move, and trees and tables for estimating who will own each point.

How about the other opponents? Once the selections were final, I tested the first and selected versions of both players independently, 512 games per matchup. Each cell shows the win rate (wins/games).

| 19×19 player | Pachi 500 | [GNU Go](https://www.gnu.org/software/gnugo/) 10 | [KataGo](https://github.com/lightvector/KataGo) S65M (1 visit) |
| :--- | ---: | ---: | ---: |
| 6.2 Astra · Initial | 0% (0/512) | 0% (0/512) | 0% (0/512) |
| 6.2 Astra · Selected | 15.6% (80/512) | 15.8% (81/512) | 0.6% (3/512) |
| 6.3 Astra · Initial | 0.2% (1/512) | 0.6% (3/512) | 0.2% (1/512) |
| 6.3 Astra · Selected | **75.0%** (384/512) | **54.5%** (279/512) | **12.5%** (64/512) |

What does that work out to in Elo? I used two versions of [Leela Zero](https://github.com/leela-zero/leela-zero) to [rate the three opponents](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-elo), then worked backward from the win rates. Across all three, 6.3 Astra scored about 920 Elo playing directly. The program it wrote scored about 1,290 on the held-out test.

![Estimated Elo over 300 iterations of 19×19 Go. The blue and orange lines show the programs written by 6.3 and 6.2 Astra. Dashed lines show the five opponents’ ratings and 6.3 Astra playing directly at 923 Elo.](figures/go19-elo.png)

I bet that with the next model running HL from scratch, we’ll get a player with much higher win rates against all three opponents in fewer than 300 iterations, maybe even a 5000 Elo player.

## Some Thoughts

I went back to [LBG](https://trinkle23897.github.io/learning-beyond-gradients/#en-section-6) and read the sentence right before the one I quoted at the top of this post.

> It is bounded by what code can express, especially in complex perception and long-horizon generalization.

Come to think of it, how did I get from “I can’t imagine a coding agent writing this” to “code can’t express this”? As far as I can tell, Python hasn’t gotten any more expressive in the last six months.

On Atari and MuJoCo, when the environment was simple enough and the agent writing the policy made good use of the feedback, we could sometimes get to a perfect score in an hour just by iterating on the code.

ImageNet suggests that as the agents writing the code get smarter, we can start to solve problems I’d thought would be really hard to tackle with heuristics.

Go was more interesting. When I spent 6.3 Astra’s tokens on picking moves, it won 18.75% of its games against Pachi. When I spent them on improving a Go policy, I ended up with a program that won 75% of its games against Pachi and didn’t need a single token to play.

In that sense, when today’s LLMs write code, they’re compiling intelligence.

So how far can Heuristic Learning go?

### Heuristic AGI

Back to that parallel universe.

If I really had a million research scientists at my disposal, why would I stop at getting a computer to recognize cats?

Could I just ask them to figure out how to build AGI?

People in that universe could spend as much intelligence as they wanted searching the discrete space of programs, testing, modifying, and combining different ways to solve a problem.

I think there’s a good chance people in that universe would build an enormous expert system from scratch and get to AGI without using a single neural network. Let’s call it Heuristic AGI.

### Beyond Model, Neural Network and LLM

For starters, what’s a model?

I reported a model size of 62.2 MiB for the ImageNet classifier and 34.9 MiB for the Go player. Suppose I hardcode one of the classifier’s weights or the score for a particular Go shape. Did I just make the model smaller? What if I turn all the decision trees into if-else statements?

So the code is part of the model too. A CNN learns its weights, but I’ve already written some of the rules into the architecture before training even starts. We usually call this kind of heuristic an inductive bias.

If I knew how to write all the rules in code, I could just build a Heuristic AGI.

Now flip that around. If we think of an AGI as a program that knows all the rules, how does that change the way we look at what we’re doing in machine learning today?

- Pretraining extracts rules from a mountain of data and sees how many we can cram into a neural net.
- Architecture search looks for a way to represent those rules that makes them easier to learn from data and lets us fit more of them into a network of the same size.
- Scaling laws make me wonder what else scales with compute. My guess is the number of rules a network learns. If we plotted that count against compute and zoomed in, I’d expect to see a staircase. There are just so many rules that the loss curve looks continuous.
- RL finds useful rules by trial and error and writes them into the policy.
- Distillation teaches a smaller model the rules a larger model learned. If the smaller model’s architecture can’t express some of those rules, there’s an error you can’t train away.

We can take this a step further and look at prompts, skills, and model weights the same way. Say I want Codex to run the tests after every code change. I can put that rule in the prompt, write it into a skill, or use RL to train it into the model’s weights. I’d expect the same behavior in all three cases.

If you follow this line of reasoning, RL as a Service makes little sense for a mature AGI. It should be able to work out the rules it needs from the context I give it for a particular task. If I give the network the same information and still have to fine-tune it with RL before it knows what to do, I’d say it still has some rules left to learn. It’s some way off AGI.

<span id="en-how-small"></span>
And why is there still so much room to compress neural nets? My guess is that there’s a lot of redundancy in how today’s architectures represent a set of rules. With a different architecture, [SqueezeNet](https://arxiv.org/abs/1602.07360) got about the same accuracy as AlexNet with just 1/50 as many parameters. More recently, [Wenhao Chai](https://wenhaochai.com/blogs/swe-pretrain.html) trained a model from scratch with just tens of millions of parameters, and it could already solve a few problems on SWE-bench Verified. A change in architecture might let us express the same rules with just a few percent of the original parameters.

What if we dropped the requirement that it be a neural net at all? Suppose we wrote a program from scratch and used HL to keep testing and refactoring it until we found the shortest way to express those rules. In principle, we’d have a minimal representation of intelligence. It might be surprisingly small and run on about as much power as the human brain.

<span id="en-cifar100"></span>Inspired by [Dmitry](https://x.com/DmitryRybin1/status/2136751578006909082), I used HL to write a [CIFAR-100](https://www.cs.toronto.edu/~kriz/cifar.html) classifier. With no imports or kernel ridge regression, [1.62 MB](https://github.com/Trinkle23897/beating-neural-nets/tree/main/cifar100/no-imports#results-without-reference-photos) of code and learned rules got 72.07% top-1 test accuracy, beating [ResNet-20](https://arxiv.org/pdf/1910.10699#page=6)’s 69.06%. A version that keeps the training images took [79.93 MB](https://github.com/Trinkle23897/beating-neural-nets/tree/main/cifar100/no-imports#results-that-require-the-training-photos) and got 79.66%, just 1.49 percentage points shy of [Wide ResNet-28-10 with dropout](https://arxiv.org/pdf/1605.07146#page=10) from 2016.

[![On the CIFAR-100 test set, the 1.62 MB HL classifier scores 72.07%, between ResNet-20 at 69.06% and ResNet-164 at 75.67%. Sizes count all inference files for HL and estimate FP32 weights alone for neural nets. The table below gives the exact scores.](cifar100/no-imports/results/published.svg)](cifar100/no-imports/results/published.svg)

<details markdown="1">
<summary>CIFAR-100 results</summary>

| [CIFAR-100](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-cifar100) | Val Top-1 | Test Top-1 |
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

The version that stores training images takes 71,921,900 bytes for validation and 79,925,292 bytes for the test.

</details>

### Robotics

Six months ago, I suggested in [LBG](https://trinkle23897.github.io/learning-beyond-gradients/#en-section-6) that a robot could accumulate experience through hierarchical HL, then periodically train that experience back into a neural network. Now, if I already have a piece of code that solves the problem perfectly well, why would I go train a neural net to approximate it? The robot could use HL to write a policy on the fly. If it runs into the same problem again, it can reuse the solution. It’s a cache that saves intelligence.

We could write code with HL to solve all 11 MuJoCo tasks above. As frontier models get smarter, a controller that takes an hour to write today might take a minute. A generation later, it might take a second to write a better one.

Suppose that works. A robot sees a flight of stairs with uneven steps. In the ten seconds it takes to walk over, it writes a policy and tries it a few times in a simulator. When it first saw the stairs, it didn’t know how to climb them. By the time it gets there, it does. Next time it sees a similar staircase, it can just reuse the policy.

Seen this way, a reflex might just be a cache for intelligence.

*Dec 28 update.* Four days after I published this post, [Unitree announced it was open-sourcing its pen-spinning environment](https://x.com/UnitreeRobotics/status/2137506962111955271). [6.3 Astra](https://help.openai.com/en/articles/9624314-model-release-notes) came out even earlier, so I’m not worried about it having seen [Unitree’s code](https://github.com/unitreerobotics/unitree_dex5s_pen_spin) during pretraining.

All I gave the agent was Unitree’s simulated hand to play with. No human demos or rewards from the repo. With HL, I got [365 bytes of Python](unitree/365b.py) to catch a falling pen and spin it for a minute [89.2% of the time](https://trinkle23897.github.io/beating-neural-nets/#en-appendix-unitree). It even generalized a bit. I made the pen 10% thicker and the same code still worked 85% of the time. I fed the script the trajectory from an earlier spin. In **1.3 seconds**, it worked out [a new grip](unitree/365b-thick.py) that brought the success rate back up to 90%.

<video src="figures/pen-spin.mp4?v=11" poster="figures/pen-spin.jpg" width="1088" height="612" autoplay muted loop playsinline controls aria-label="A robotic hand catches a falling pen and cycles through eight poses to keep it spinning. Red characters show which joint angles change for a 10% thicker pen."><a href="figures/pen-spin.mp4?v=11">A robotic hand catches a falling pen and cycles through eight poses to keep it spinning. Red characters show which joint angles change for a 10% thicker pen.</a></video>

### Are we approaching RSI the right way?

By [recursive self-improvement (RSI)](https://www.sciencedirect.com/science/article/pii/S0065245808604180), I mean AI finding better architectures and algorithms to improve itself. Suppose we’ve built the first generation of AGI and we ask it to do the research to build the second. Will the second generation still be a neural network?

My biggest problem with using neural nets for RSI is how long each iteration takes. You find a problem, collect data, run experiments, see if your idea works, then scale it up to a frontier model. There’s no way to do all that in a few seconds. Some ideas take a whole new pretraining run just to test.

With a Heuristic AGI, in principle I could look at the code that handles the problem, fix the part that’s wrong, and run a regression test. Sometimes that whole iteration might take a few seconds. It could also support continual learning without catastrophic forgetting. I’d change just the behavior I wanted to fix and use tests to check that everything else still worked as before.

If I could formalize how a Heuristic AGI behaves, I could explain why it did something and check whether it followed the rules I gave it, which should make it easier to align.

Of course, we might stick with neural nets all the way. Start with a simple [Transformer](https://arxiv.org/abs/1706.03762) and keep doing architecture search. The architecture gets more complex and more efficient at extracting rules from data. Maybe the architecture itself eventually encodes so many rules that the thing works at random initialization, with no training at all. Haven’t we just built one enormous Heuristic AGI by hand?

![A coding agent waters a tree that grows code. Can the code pick up a watering can and grow the next tree?](figures/code-grows-code.webp)

Earlier, when I was trying to work out whether Heuristic AGI was feasible, I imagined a parallel universe with an unlimited supply of human intelligence. But if we actually train a neural net to the point of AGI, the number of copies I can put to work on research at the same time will pretty much depend on how much compute I have. With enough compute, I’d have a pretty good approximation of that parallel universe.

So why not have the first neural AGI build us a Heuristic AGI from scratch? If that works, we can use code to improve code from then on.

Neural networks are the best way to build AGI today because we don’t have AGI yet.

## Disclaimer

These are my personal views. They do not represent my employer’s position. This article is unrelated to any specific company project, product plan, or internal work.

## Acknowledgments

Many of the ideas here grew out of everyday conversations with [Siping Wang](https://github.com/wangsiping97). Thank you, Siping.

Thanks to [Tairan He](https://tairanhe.com/), [Chenyang Zhao](https://zhaochenyang20.github.io/Chayenne/), [Zhezheng Luo](https://www.linkedin.com/in/zhezheng-luo-707394231), [Jiashuo Liu](https://ljsthu.github.io/), and [Cheng Lu](https://luchengthu.github.io/) for the feedback.

## Citation

To cite this post in LaTeX, you can use the following BibTeX entry.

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

## [Appendix: Reproducing the Experiments](REPRODUCE.md)

<nav class="adjacent" aria-label="Continue reading">
  <a rel="prev" href="https://trinkle23897.github.io/learning-beyond-gradients/#en"><small>← Previous post</small> Learning Beyond Gradients</a>
</nav>
