# Minimal Fashion-MNIST baseline controls

A small ladder of non-neural controls for Fashion-MNIST, included as a sanity check on how far fixed features plus a linear readout can go before any representation learning is involved. Every rung uses the same closed-form ridge regression readout (one-hot targets, solved directly rather than by gradient descent); only the input features change.

## Setup

- Data: Fashion-MNIST, full split — all 60,000 training images and all 10,000 test images (60k/10k).
- Readout: ridge regression in closed form, `(X^T X + alpha I)^-1 X^T Y`, with an unregularized bias term.
- No data augmentation, no learned features, and no iterative training anywhere in the ladder.

## Results

| Rung | Features | Readout | Test accuracy (60k/10k) |
| --- | --- | --- | ---: |
| 1 | Raw pixels (28x28, scaled to [0, 1]) | Ridge regression | 81.24% |
| 2 | Hand-crafted features (downsampled image, row/column projections, quadrant means, and gradient statistics) | Ridge regression | 81.35% |
| 3 | HOG features (histogram of oriented gradients) | Ridge regression | 79.87% |
| 4 | Random features (fixed random projection with a ReLU nonlinearity) | Ridge regression | 87.32% |

## Reading the ladder

- Raw pixels set the baseline at 81.24%, so a linear model on the image itself is already a non-trivial floor.
- Hand-crafted features gain only 0.11 percentage points (81.35%): simple spatial summaries add almost nothing over raw pixels.
- HOG features drop 1.37 points below raw pixels (79.87%), so this hand-designed representation hurts rather than helps here.
- Fixed random features gain 6.08 points (87.32%) with no learning in the feature layer at all, which is the control any learned representation should be compared against before claiming the learning itself is doing the work.

## Running

```bash
python3 baselines.py
```

The script downloads Fashion-MNIST on first run (cached under `data/`), builds each feature set, fits the ridge readout in closed form, and prints the test accuracy for every rung. It depends only on NumPy. By default it uses the full 60,000 training and 10,000 test images.
