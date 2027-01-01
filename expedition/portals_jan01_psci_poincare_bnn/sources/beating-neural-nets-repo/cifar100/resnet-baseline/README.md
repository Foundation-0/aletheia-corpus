# How much accuracy fits in 70 KB?

The [63,452-byte ResNet](weights/test/r24-w16-q3) gets **6,808 of 10,000** CIFAR-100 test images right. The [69,240-byte heuristic](../no-imports/) gets **5,696** right.

You can check the difference in the [per-image predictions](results/predictions.csv.gz). On 1,884 of them only the ResNet got the label right. On 772 only the heuristic did.

[![CIFAR-100 accuracy versus total file size. At each of four matched limits, a smaller ResNet scores higher on these test images.](results/test.png)](results/test.svg)

[See the validation plot](results/val.png) · [Validation SVG](results/val.svg) · [Explore the no-import classifiers](../no-imports/)

At the high end, **file size** is the clearest difference. ResNet-18 classified just 32 more test images correctly than the heuristic that keeps reference photos. Its files are about one ninth the size.

## Run the 63 KB classifier

From this directory on Linux with Intel AMX (e.g. Sapphire Rapids)

    wc -c run weights/test/r24-w16-q3
    ./run 3<weights/test/r24-w16-q3 <../no-imports/results/example.rgb | od -An -tu1

You should see **3,788 + 59,664 = 63,452 bytes** and the prediction **68** (road). The photo is a mountain (class 49), so this is a mistake. It needs just the two files you counted. The 3-bit weights, decompressor, image normalization, network layout and per-channel scales are all in there.

To check all 10,000 predictions, download and unpack the [official CIFAR-100 Python archive](https://www.cs.toronto.edu/~kriz/cifar.html), then run

    gitpath=$PWD
    cd "$(mktemp -d)"
    "$gitpath/../no-imports/run" data test /path/to/cifar-100-python
    "$gitpath/run" 3<"$gitpath/weights/test/r24-w16-q3" <query.x >pred
    "$gitpath/../no-imports/run" score pred

The expected count is **6,808**. Use `data val` in a fresh directory with the weights from `weights/val/` for validation. Each output byte is one fine-class ID, in input order.

### Replay without Intel AMX

The [reference checker](reference.c) reads the same packed weights on little-endian CPUs with a C compiler that supports `_Float16` (e.g. Apple Clang). Run from this directory, keeping the published `run` file in place.

    tmp=$(mktemp -d)
    cc -O3 reference.c -o "$tmp/reference"
    "$tmp/reference" weights/test/r24-w16-q3 <../no-imports/results/example.rgb | od -An -tu1

Expect **68** again. Replace the sample with `query.x` and redirect the output to `pred` to score a whole split as above. The checker shares the weight decoder, normalization and network layout with the AMX program. It accumulates even and odd products separately for each 32-channel tile to reproduce the rounding order. Avoid `-ffast-math`, which can reorder sums.

This is a slower way to verify the archived predictions. The reported sizes still count the original executable and weights.

## What counts as a byte?

Imagine copying a classifier onto an offline machine that has never seen CIFAR-100. Count the files you need to copy before you can classify the first photo.

That includes the entire prediction program, all learned data, and any training photos it reads. The byte count excludes the OS, any Python or Wasm runtime, and tools used only for training or building. It measures storage. In RAM, the decompressed models are much larger.

The original [760-byte kernel ridge regression script](../compact/75.py) uses a different measure, the length of the **training recipe**. It downloads the dataset and fits on each run, so that number is outside this comparison.

## Recount every result

| ResNet | Validation bytes | Validation | Test bytes | Test | PyTorch test |
| --- | ---: | ---: | ---: | ---: | ---: |
| [`r14-w9-q3`](weights/test/r14-w9-q3) | 14,126 | 46.62% | 14,145 | 47.93% | 47.90% |
| [`r8-w6`](weights/test/r8-w6) | 17,525 | 44.76% | 17,509 | 45.40% | 45.65% |
| [`r14-w11-q3`](weights/test/r14-w11-q3) | 18,518 | 53.40% | 18,510 | 53.38% | 53.38% |
| [`r8-w12`](weights/test/r8-w12) | 49,631 | 57.22% | 49,763 | 58.80% | 58.54% |
| [`r24-w16-q3`](weights/test/r24-w16-q3) | 63,455 | 68.40% | 63,452 | 68.08% | 68.09% |
| [`r20`](weights/test/r20) | 256,593 | 69.78% | 256,127 | 71.00% | 71.04% |
| [`r18-w24`](weights/test/r18-w24) | 1,371,975 | 74.52% | 1,372,147 | 75.90% | 76.01% |
| [`r22-w46-q3`](weights/test/r22-w46-q3) | 1,482,319 | 79.00% | 1,482,700 | 79.33% | 79.38% |
| [`r18`](weights/test/r18) | 9,121,196 | 79.44% | 9,073,636 | 79.98% | 80.12% |

All plotted scores come from the deployed classifiers. The last column is a cross-check using the training framework in float32 before export, with simulated quantization enabled for the 3-bit runs. Sizes can differ between splits because the weights compress differently.

To check both families against their recorded predictions on any machine with Python 3.12

    git lfs pull -I 'cifar100/resnet-baseline/weights/**'
    python3 compare.py

This prints one table with a validation and test byte count for every accuracy. It checks that both families scored the same images, in the same order, against the same labels. It also checks every released ResNet executable and weight file against the [size and SHA-256 ledger](results/payloads.tsv). Only weights above 1 MB use Git LFS.

On an AMX machine, add `--replay test /path/to/query.x` or `--replay val /path/to/query.x` to rerun every ResNet and check the predictions byte for byte. For the same check without AMX, add `--reference "$tmp/reference"` to either replay command. The [score ledger](results/scores.tsv) gives correct counts, totals and prediction hashes. To regenerate the SVG, run `python3 plot.py test >test.svg` or use `val`.

## What was held fixed?

Each model saw the same training and query images as the heuristic it is compared with. Validation fits on 45,000 images and scores the last 50 images per class in training-file order. Test refits on all 50,000 and scores the official 10,000. Fits read only CIFAR-100 fine labels and training pixels. Both splits use the same fixed RGB normalization constants (the usual CIFAR-100 training-set values). Each score uses one seed (2026), one final checkpoint and one forward pass per image.

Validation was reused for tuning. The official test set had already been scored in earlier experiments. We also rescored the low-bit models after fixing an export bug. The old exporter rounded weights again after folding in batch normalization, changing some learned integer codes. The [current exporter](pack.py) preserves the codes and folds batch normalization into their scales. The checkpoints stayed the same.

These are measured baselines. The plot shows the best of the implementations here within each size limit. It doesn't establish a bound on what either approach could achieve.

## Rebuild or train from scratch

After preparing `train.x` and `train.y` with the data command above, run from the fresh directory on a CUDA GPU

    python3 "$gitpath/train.py" r24-w16-q3 . trained.pt
    python3 "$gitpath/pack.py" trained.pt model
    sh "$gitpath/build.sh"

This creates `run` and `model`. Try `./run 3<model <query.x >pred`. To also export the PyTorch reference predictions, add `--fp32 query.x torch.pred` to the pack command. Training used a single H200 per run, a build of PyTorch 2.11 with CUDA 13.0, and NumPy 2.3.5. GPU retraining can vary. Both sets of deployed weights are included so you can reproduce the exact predictions without retraining.

- [Networks](model.py) use a 3×3 stride-1 stem, two-convolution residual blocks and projected shortcuts at stage transitions. `r18` has stages of width 64, 128, 256 and 512. A `w` suffix gives the starting width for narrower variants.
- [Training](train.py) uses Nesterov SGD, crops, flips, CutMix, label smoothing and averaged weights. It recomputes batch normalization statistics on clean training images. The five standard runs use 8-bit post-training quantization. The four `q3` runs target the smaller byte limits and simulate signed 3-bit weights during training.
- [Packing](pack.py) losslessly compresses the integer weights with rANS. Biases and scales are stored in float16. [CPU inference](infer.c) uses bfloat16 products with float32 accumulation and shares the Linux and matrix routines with the heuristics. We built with GCC 13.3 and GNU binutils 2.42. The static executable has no library dependencies.
