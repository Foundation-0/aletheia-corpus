# CIFAR-100 under a byte limit

The 1,624,148-byte rule classifier gets **72.07%** on the official test set, between the published results for [ResNet-20 (69.06%)](https://arxiv.org/pdf/1910.10699#page=6) and [pre-activation ResNet-164 (75.67%)](https://arxiv.org/pdf/1603.05027#page=10). It runs without imports, kernel ridge regression or the training photos.

[![Official CIFAR-100 test accuracy, with the five published neural network baselines](https://raw.githubusercontent.com/Trinkle23897/beating-neural-nets/main/cifar100/no-imports/results/published.png)](https://github.com/Trinkle23897/beating-neural-nets/blob/main/cifar100/no-imports/results/published.svg)

[Run these classifiers and see their exact sizes](https://github.com/Trinkle23897/beating-neural-nets/tree/main/cifar100/no-imports)

## A 760-byte training recipe

Here the byte count measures the complete training script. It uses PyTorch and fits kernel ridge regression at runtime.

`python 75.py` prints `7554`, the number of images it gets right out of the 10,000 in the official test set. [The whole script](compact/75.py) downloads the images and fits a classifier using 4×4 patches from the training images.

Click a byte count to read or save the corresponding script. All scores are top-1 accuracy on the 100 fine labels.

| Python file | Validation | Official test | Peak VRAM¹ | Longer version |
|---:|---:|---:|---:|:---|
| [529 B](compact/tiny.py) | 65.18% | 66.75% | 134 GiB | [tiny.py](options/tiny.py) |
| [586 B](compact/single.py) | 70.14% | 69.99% | 46 GiB | [solve.py](solve.py) |
| [634 B](compact/70.py) | 70.04% | 70.64% | 135 GiB | [min70.py](min70.py) |
| [760 B](compact/75.py) | 75.08% | 75.54% | 55 GiB | [one.py](one.py) |
| [1,704 B](compact/81.py) | 81.16% | 81.15% | 77 GiB | [two.py](two.py) |

¹ During a full fit and test on one H200. For a smaller GPU, try [lowmem.py](options/lowmem.py), which scored 81.01% test at 7.05 GiB.

## Run one file

Install CUDA-enabled PyTorch and torchvision. The recorded runs used Python 3.12, a build of PyTorch 2.11 with CUDA 13.0, and torchvision 0.26. Last digits may vary with the GPU and library versions.

```sh
curl -fLO https://trinkle23897.github.io/beating-neural-nets/cifar100/compact/75.py
export CUBLAS_WORKSPACE_CONFIG=:4096:8
export PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2
wc -c 75.py
python 75.py
```

The `compact/` scripts use the current directory for data. The longer versions and the scripts in `options/` take a data directory argument, e.g. `python options/lowmem.py .`.

[70-fast.py](compact/70-fast.py) and [75-fast.py](compact/75-fast.py) reproduce their respective test predictions with fewer passes over the images. [Another version](options/fast.py) scored 80.51% test in 56 seconds after download.

## Check the numbers

Validation fits on 45,000 training images and scores the last 50 of each class in training-file order. This split was reused during the search. Test fits on all 50,000 training images and scores the official test set. The test predictions were fixed before scoring. Later code compression preserved all 100 class scores per image, bit for bit.

From this directory these two commands reproduce the 760 B row with query labels hidden from the script.

```sh
python evaluate.py val/75.py .
python evaluate.py compact/75.py . --test
```

The expected top-1 counts are 3,754/5,000 and 7,554/10,000. Use [val/75.py](val/75.py) for validation and [compact/75.py](compact/75.py) for the official test. For the other four rows, use the same file in `compact/` for both commands.

[Per-image predictions](predictions.csv.gz) include each image's zero-based row in the [official data](https://www.cs.toronto.edu/~kriz/cifar.html), its fine label and the five predictions. [File sizes and SHA-256 hashes](sources.csv) count each entire script, including imports and the final newline. The training data, runtime libraries and code used to search for these scripts are outside the byte count. Filters and kernel regression coefficients are computed at runtime.

To watch the rules being selected, run `python one.py .`. The 994 B program prints each expression it adds. [freeze.py](freeze.py) can export a run as a standalone script.
