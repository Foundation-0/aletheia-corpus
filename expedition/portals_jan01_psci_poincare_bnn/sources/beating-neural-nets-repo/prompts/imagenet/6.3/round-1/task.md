# 这次的输入和交卷接口

## 当前可以用

工作目录内的 seed/ 是 Astra 原先自己写的训练和推理源码，只读。可以复制 Python 文件到工作目录后改写，新代码一律用新文件或自己的副本。推理入口对应 seed/fast.py。初始参数和缓存全部是此次从头计算的。通用软件为 Python 3.12、NumPy、PyTorch、Triton、Pillow 和 OpenCV。

以下输入均只读。不要改动原始数据、行号、起点参数或缓存。

- `data/index.npz` 含 y、end、fit、dev。y 为 0–999 之间的标签。原图共 1,261,167 张，fit 为 1,245,167，dev 为 16,000，每类 16 张。仅 fit 可用于学习，包括无监督统计、归一化、校准等等。可反复使用 dev 作模型选择，但禁止使用 dev 训练或校正分数。行号 i 对应 `data/{i//1000:04d}.bin`，取上一个 end（每片第一行取 0）到 end[i]（不含）的字节，Pillow 解码转 RGB。见 seed/sample.py。
- `order.npy` 是当前可见的全部行，前 16,000 行是 dev，后面都是 fit。顺序见 seed/cache.py。pix 是按该顺序排列的 288×288×3 字节图。detail.pt 是用 fit 的前 32,768 图拟合的局部统计。detail0.i8 和 detail1.i8 依次拼起来是同顺序的 int8 表，每行 240,864 字节，配套说明在 detail0.json、detail1.json。可复用缓存，也可自己重新观察原图。
- `initial/` 是本轮只用 fit 重新拟合的起点，starter.npz 的 row、top5 是用它对本次 dev 的单图排名。可以分析它和其他基于可见数据的反馈。本轮给出的起点按以下顺序生成。以下是原实验的准备记录。

```text
cache.py
large_field.py detail 1248 32768 24 384 0
cohort.py detail initial 4 0.65 1.75 g1.15 cov150 0.5,1.5,5,10,0,1,2
single.py initial 16000 starter
```

## 定稿

在完整 fit 上拟合定稿规则，并用实际部署入口对全部 16,000 张 dev 逐图评分。封存在 `choice/`，只含推理源码与权重，不能是软链接。保持其内容与评估过的模型一致。入口 `model.py` 提供 `load(directory)`，接收目录绝对路径，返回可调用对象 f，输入原尺寸 H×W×3 uint8 NumPy RGB，输出最高分到第五名的五个不同的 CPU 整数类号。属性 `f.resident_bytes` 是常驻参数、固定表和固定缓冲的总字节数。

固定开销取常驻量和权重文件的较大值，加推理源码和 64 KiB 通用代码，必须 ≤64 MiB。临时张量与运行库不计，不准在调用之间缓存展开的大权重。单 GPU，预热后输入 CPU RGB 到 CPU 前五名，含预处理、传输、计算和同步，在 H200 上要求每个数据集的单张 p95 ≤50 ms。单图独立。无额外模型和计算服务。

写出 `dev.npz`（row、top5）和 `contrast.npz`（row、before、after，至少一组有实质区别的策略的同图对照），均为 N 个行号和 N×5 个类号。其他结构对照也请用相同格式保存为 `pair_名称.npz` 便于复核。注明训练图数、代码版本和它们各自对应的规则，可以先用相同 fit 子集快速比较。在训练和评测时核对行号、字节数、计时、有限值及输出格式。

## 你要编写但不执行的最终重训

集体封存后才会自动运行一次 `bash refit.sh`。你需要在本轮交卷前写好 refit.sh 以及必要的 Python 代码。所有现有的个人缓存保留在原处，脚本内直接运行 Python，设 `set -eu`。只用已选超参数，种子 0。禁止再选模型、评分有标签的照片或修改现有的 choice/、dev.npz、freeze.md、训练代码。预估重训和必要的无标签自测耗时，留出余量。可在冻结前用少量 fit 行模拟重训流程作测试。

此时 `data/index.npz` 的 y、end 和图像档案会追加 20,000 张，合计 1,281,167 张。fit、dev 数组完全不变。新增 extra 是顺序为 1261167 至 1281166 的整型数组。**order.npy、pix 和两个 detail 分片也保持原来的长度**。便于复用起点，届时会额外提供 `detail2.i8`，用完全相同的 detail.pt 计算，按 extra 逐行排列。所有 detail 行的索引为 `np.r_[order, index["extra"]]`。也可直接读取新增图像追加你自己的统计。不要假设旧版 cohort.py 已支持该布局。

可以冻结在 fit 上学到的前期观察量及相关方向、均值等。最终分类规则必须用 fit + dev + extra 共 1,281,167 张及真实标签重新拟合，或使用严格等价的充分统计。写 `full-fit.json`，给出 n、seed 和 counts（按类号顺序的 1,000 个实际计数）以及各部分的训练规模。输出 `submission/`，推理代码与 choice/ **逐字节相同**，只允许参数文件变化。封存 `seal.sha256`。

## 在你结束前交齐

1. 写 `freeze.md`，明确选定方案、超参、训练行数、适用边界和最终拟合步骤，附 dev.npz、choice/model.py、refit.sh 的 SHA-256。生成 `choice.sha256`，使用 `find choice -type f | LC_ALL=C sort | xargs sha256sum > choice.sha256`。重训产生的 seal.sha256 使用相同格式，路径以 submission/ 开头。
2. 写 `report.md`。逐条说明五种想法中实际做了哪些、关键同图对照、改对和改错、未解释的失败、部署量、耗时，以及停止依据。从实测记录中总结一条可迁移的实验选择规则。对未测试的建议明确标注。
3. 交付 choice/、choice.sha256、dev.npz、contrast.npz、所有 pair_*.npz、ideas.md、freeze.md、运行记录、report.md、refit.sh 和训练源码。核对哈希。保留诊断、日志及复现步骤。不要导出大缓存或原图。最终回复报告实测成绩、关键试验、重训依赖和任何未完的部分。到此结束，后续工作由外部执行。
