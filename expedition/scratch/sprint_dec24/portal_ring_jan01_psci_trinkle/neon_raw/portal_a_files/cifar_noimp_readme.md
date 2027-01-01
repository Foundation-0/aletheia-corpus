# CIFAR-100 without imports or kernel ridge regression

The **21,192-byte** classifier gets **5,009 out of 10,000** test images right. At **1,624,148 bytes**, it gets **7,207** right. Both sizes include every byte the program learned. Neither classifier needs the training pictures at inference.

[![The 1.62 MB rule classifier scores between ResNet-20 and ResNet-164 on the official CIFAR-100 test set.](results/published.png)](results/published.svg)

The five neural baselines are the same as in the [original comparison](../../figures/cifar100-vs-nn.svg). Each links to its paper in the SVG. Their sizes estimate FP32 weights alone. The heuristic byte counts include all files needed for prediction.

See also the [accuracy versus file size plot](results/accuracy.png).

## Try one image on a Mac or Linux

From this directory, using Python 3.11 or newer, with no packages installed

    tmp=$(mktemp -d)
    ./run export py42 "$tmp/classifier"
    wc -c "$tmp/classifier/"*
    ./run predict "$tmp/classifier" results/example.rgb | od -An -tu1

You should see **806 bytes of Python, 898 bytes of learned state**, and a prediction of **41**.

![First CIFAR-100 test photo, a mountain](results/example.png)

That's the [first official test photo](results/example.rgb), labeled *mountain*. Class 41 is *lawn mower*, so this is one of its mistakes. Try `py812` in a new export directory and it gets this one right. Try `wasm42` with Node.js and you'll get the same answer as `py42` from a [single 1,696-byte file](wasm/test.wasm).

## Run the full test set

Download and unpack the [official CIFAR-100 Python archive](https://www.cs.toronto.edu/~kriz/cifar.html). No other data is needed.

    run=$PWD/run
    cd "$(mktemp -d)"
    "$run" data test /path/to/cifar-100-python
    "$run" check py42

This should print **2,185 / 10,000 = 21.85%** and verify that the classifier and its predictions match the recorded files byte for byte.

Add `--fit` to learn from scratch, or change `py42` to any name below. For validation, use `data val` in a fresh directory. Validation always refits on its 45,000 training examples. The [included weights](weights/) were fit on all 50,000 training images. The three versions that use the training pictures always rebuild from the supplied data.

To inspect an export separately

    "$run" export py42 deployed --fit
    wc -c deployed/*
    "$run" predict deployed query.x >pred
    "$run" score pred

Only `score` extracts the answers to the test questions. Export needs no query images or query labels. Each input image is 3,072 bytes in the original planar RGB order. Output is one fine-class ID per byte.

## Results without reference photos

| Model | Runtime | Deployed bytes | Validation | Official test |
| --- | --- | ---: | ---: | ---: |
| [`py17`](python/triples.py) | Python | 758 | 12.30% | 11.90% |
| [`wasm42`](wasm/predict.c) | Wasm | 1,696 | 21.88% | 21.85% |
| [`py42`](python/patches.py) | Python | 1,704 | 21.88% | 21.85% |
| [`prefix1704`](native/prefix.s) | Native | 1,704 | 15.08% | 14.48% |
| [`py167`](python/patches.py) | Python | 4,079 | 31.36% | 31.99% |
| [`py812`](python/patches.py) | Python | 16,334 | 38.60% | 38.15% |
| [`cooccur`](python/cooccur.py) | Python | 16,380 | 42.24% | 43.47% |
| [`pairs256`](native/pairs.s) | Native | 21,192 | 48.12% | 50.09% |
| [`pairs1024`](native/pairs.s) | Native | 69,240 | 54.44% | 56.96% |
| [`rules`](native/rules.c) | Native | 1,624,148 | 72.02% | 72.07% |
| [`lens`](python/lens/) | Python | 1,839,273 | 66.14% | 66.52% |

## Results that require the training photos

These rows also pay for all 50,000 pictures and labels.

| Model | Runtime | Deployed bytes | Validation | Official test |
| --- | --- | ---: | ---: | ---: |
| [`photos`](native/photos.c) | Native | 79,925,292 | 79.32% | 79.66% |
| [`short753`](native/short753.c) | Native | 153,658,888 | 30.22% | 31.73% |
| [`short1530`](native/short1530.c) | Native | 153,667,152 | 42.18% | 43.73% |

[`short753.c`](native/short753.c) is the entire training and prediction algorithm in 753 B of C. There's also a [readable version](native/short753-readable.c). It rereads the raw training set every time. By comparison, `photos` packs the program and losslessly compressed training set into one executable. Run it with `unpack` to recover every training byte.

## What did the code learn?

* [The 1,704 B classifier](python/patches.py) compares short strokes and colors in different parts of a photo. Each of its 42 rules can add or subtract support for a group of classes.
* [The 1.62 MB classifier](native/rules.c) learns 1,849,600 five-bit choices of what to measure and how to vote. The trainer tests a group of changes by measuring how many bytes it would take to encode the training labels. The final model is 1,616,308 B. The executable is 7,840 B.
* [The 79.93 MB classifier](native/photos.c) lets each training image vote for its class. To weight a vote, it asks [how the other images would have fared without it](native/votes.c). This still takes large kernel similarity matrices. The training-image comparisons alone have 2.5 billion entries. The official test run used 41.2 GiB peak RSS.

All are supervised learners. None use a ridge solve, backpropagation, pretraining or an external feature extractor.

## One code change at the same size

The loop in [pairs.s](native/pairs.s) used to sample the same columns of a feature-pair table on every row. The `SPREAD` branch uses the same number of samples from different columns. You can build both versions.

| Deployed bytes | Original loop | New loop | Official test change |
| ---: | --- | --- | --- |
| 21,192 | `columns256` | `pairs256` | 44.49% → 50.09% |
| 69,240 | `columns1024` | `pairs1024` | 52.25% → 56.96% |

At 21,192 B the edit fixed 1,216 mistakes and introduced 656, for a net gain of 560 correct answers. Both runs are in the per-image CSV.

## What counts as a byte?

Count the files needed by a fresh process to classify new images. This includes filters, rules, weights, reference data and decoders. New input images, the OS and the language runtime are outside this count. MB means 1,000,000 bytes. The export directory contains exactly the files being counted.

Python training and inference use only built-ins. Wasm inference has an empty import list. Native training and inference use CPU instructions and Linux system calls. The [build](native/build.sh) concatenates local sources and uses `-nostdinc`. The resulting executables have no interpreter, dynamic linker or library dependencies. The shell runner, data preparation and external grader are supplied separately.

The [earlier GPU experiment](../) measured the size of Python source. Its 1,704 B script uses PyTorch and computes 5 million KRR coefficients in its final solve. The 1,704 B entry in the table here is a different classifier.

## Hardware

| To run | You need |
| --- | --- |
| Python models | Python 3.11+. For `lens`, `JOBS=8` parallelizes fit and prediction. A full serial refit can take hours. |
| `wasm42` | Node.js for the CLI, or any WebAssembly host. To rebuild with `--fit`, also use Python and a Clang with a wasm32 target. |
| `short753`, `short1530` | Linux x86-64 with AVX-512. They fit during prediction, so batch the images into a single file. |
| `prefix1704` | Linux x86-64 with POPCNT for prediction. An AVX-512 CPU is also required when refitting. |
| Other native models | Linux x86-64 with AVX-512 and AMX BF16 enabled. Allow 64 GB RAM for `photos`. |

Native export requires GCC, GNU binutils and Python. Recorded builds used GCC 13.3.0. Another toolchain can produce different sizes or hashes.

## Check the numbers without a GPU or the dataset

Run `./run check` with no arguments. It recomputes both sets of scores from the [per-image predictions](results/predictions.csv.gz), adds up the [per-file sizes](results/payloads.tsv), and checks every prediction column against the [original experiment manifest](results/cohort.sha256.gz).

[All 32 measured rows](results/scores.tsv) use top-1 accuracy on 100 fine classes. CSV row IDs are zero-based indices in the official source file. Validation holds out the last 50 training images of each class, in file order. It was used repeatedly during development. The official test set was also used in the earlier KRR work. This round's models and predictions were frozen together before scoring. The manifest records file identity and has no third-party timestamp.

The Wasm executable was built after scoring. It uses the identical learned state and matches every frozen Python prediction on both splits. All other deployed files in the tables have hashes in the original manifest.

To regenerate the [vector figure](results/accuracy.svg), run `node plot.cjs <scores.tsv >accuracy.svg` from [results](results/).
