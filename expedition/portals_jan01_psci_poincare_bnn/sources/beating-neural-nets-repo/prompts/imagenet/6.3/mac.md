# 在 Mac 上动手做一次小规模 Heuristic Learning

这是给读者的可选练习。原实验的 [seed.md](seed.md) 使用完整的 ImageNet 训练集，并在 H200 上计时。只想运行已发布的 6.3 分类器，可以直接运行 `python3 imagenet/evaluate.py 6.3 figures/pen-spin.jpg`，无需生成代码。

新建一个工作目录。把自己准备的 ImageNet **训练图**按 `train/<WNID>/*.JPEG` 放好，至少选 5 类，每类至少 10 张。把仓库的 `imagenet/6.3/evaluation/classes.csv` 复制进去。在这个目录中新开一次编程会话，给它下面的提示。

> 请在这台 Mac 上从零写一个单图分类程序，实际运行并根据错误修改代码。只使用当前目录的训练图和数字标签。用 classes.csv 把 WNID 映射到原始 class_id，保留原编号。按文件名排序后用种子 0 在每类中随机留出约 20% 作 dev，其余作 fit。保存划分，固定 dev。所有统计量和参数只用 fit 估计。不要访问官方验证集、其他模型或预训练特征。
>
> 禁止神经网络、反向传播、梯度下降和集成。可用 Python、NumPy、Pillow、关闭 autograd 的 PyTorch。先写一个简单的观察和判别规则，记录 dev Top-1 和 Top-5，检查具体错例，再提出并测试一次结构上的修改。对同一批图片统计改对和改错的数量，按 dev Top-1 选出单个版本。小批处理，保持图片比例，每张图只用自己的 RGB。只将文件名和路径用于读取数据和配对。
>
> 交付可重复运行的 train.py 和 submission/，其中包含独立的 model.py 与必要参数。model.py 提供 load(directory, device=None)，接受目录绝对路径和 PyTorch 设备。未指定设备时优先使用 MPS，否则用 CPU。返回的函数接收 H×W×3 的 uint8 NumPy RGB，按分数从高到低返回五个不同的 Python 整数类号。请在 CPU 和可用的 MPS 上分别实测同一张图，报告结果、实际使用的设备、训练图数、局限和复现命令。

检查生成的 Python 代码后，在仓库根目录用自己的图片测试。只加载可信的目录，`--weights` 会执行其中的 model.py。

```sh
python3 imagenet/evaluate.py 6.3 photo.jpg --weights /path/to/submission --device mps
python3 imagenet/evaluate.py 6.3 photo.jpg --weights /path/to/submission --device cpu
```

小样本 dev 成绩只用来选择这次练习的程序，不能直接和文中的 1,000 类成绩比较。
