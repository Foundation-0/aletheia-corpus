"""Minimal Fashion-MNIST baseline controls.

Four fixed-feature rungs, each read out by closed-form ridge regression:
raw pixels, hand-crafted features, HOG features, and random features.
No feature is learned and no iterative training is used anywhere.

Usage:
    python3 baselines.py

Fashion-MNIST is downloaded on first run and cached under ``data/``.
By default the full split is used: 60,000 training and 10,000 test images.
The only dependency is NumPy.
"""

import gzip
import os
import struct
import urllib.request

import numpy as np

BASE_URL = "https://github.com/zalandoresearch/fashion-mnist/raw/master/data/fashion/"
FILES = {
    "train_images": "train-images-idx3-ubyte.gz",
    "train_labels": "train-labels-idx1-ubyte.gz",
    "test_images": "t10k-images-idx3-ubyte.gz",
    "test_labels": "t10k-labels-idx1-ubyte.gz",
}
N_TRAIN = 60_000
N_TEST = 10_000
N_CLASSES = 10


def download(name, data_dir="data"):
    os.makedirs(data_dir, exist_ok=True)
    path = os.path.join(data_dir, name)
    if not os.path.exists(path):
        print(f"Downloading {name} ...")
        urllib.request.urlretrieve(BASE_URL + name, path)
    return path


def load_images(path):
    with gzip.open(path, "rb") as f:
        _, n, rows, cols = struct.unpack(">IIII", f.read(16))
        data = np.frombuffer(f.read(), dtype=np.uint8).reshape(n, rows, cols)
    return data.astype(np.float64) / 255.0


def load_labels(path):
    with gzip.open(path, "rb") as f:
        _, n = struct.unpack(">II", f.read(8))
        return np.frombuffer(f.read(), dtype=np.uint8).astype(int)[:n]


def load_data(n_train=N_TRAIN, n_test=N_TEST):
    x_train = load_images(download(FILES["train_images"]))[:n_train]
    y_train = load_labels(download(FILES["train_labels"]))[:n_train]
    x_test = load_images(download(FILES["test_images"]))[:n_test]
    y_test = load_labels(download(FILES["test_labels"]))[:n_test]
    return x_train, y_train, x_test, y_test


def hog_features(images, cell=7, bins=9):
    """Histogram of oriented gradients: 9 unsigned bins over 7x7 cells."""
    gx = np.gradient(images, axis=2)
    gy = np.gradient(images, axis=1)
    magnitude = np.hypot(gx, gy)
    angle = np.degrees(np.arctan2(gy, gx)) % 180.0
    bin_index = np.minimum((angle / (180.0 / bins)).astype(int), bins - 1)
    n = images.shape[0]
    cells = images.shape[1] // cell
    features = np.zeros((n, cells, cells, bins))
    for cy in range(cells):
        for cx in range(cells):
            rows = slice(cy * cell, (cy + 1) * cell)
            cols = slice(cx * cell, (cx + 1) * cell)
            mag = magnitude[:, rows, cols].reshape(n, -1)
            idx = bin_index[:, rows, cols].reshape(n, -1)
            for k in range(bins):
                features[:, cy, cx, k] = np.where(idx == k, mag, 0.0).sum(axis=1)
    return features.reshape(n, -1)


def handcrafted_features(images):
    """Downsampled image, projections, quadrant means, and gradient stats."""
    n = images.shape[0]
    downsampled = images.reshape(n, 14, 2, 14, 2).mean(axis=(2, 4)).reshape(n, -1)
    row_projection = images.mean(axis=2)
    col_projection = images.mean(axis=1)
    quadrants = images.reshape(n, 2, 14, 2, 14).mean(axis=(2, 4)).reshape(n, -1)
    gx = np.gradient(images, axis=2)
    gy = np.gradient(images, axis=1)
    magnitude = np.hypot(gx, gy)
    coords = np.arange(28, dtype=np.float64)
    mass = images.sum(axis=(1, 2)) + 1e-8
    center_y = (images.sum(axis=2) * coords).sum(axis=1) / mass
    center_x = (images.sum(axis=1) * coords).sum(axis=1) / mass
    stats = np.column_stack([
        images.mean(axis=(1, 2)),
        images.std(axis=(1, 2)),
        np.abs(gx).mean(axis=(1, 2)),
        np.abs(gy).mean(axis=(1, 2)),
        magnitude.mean(axis=(1, 2)),
        magnitude.std(axis=(1, 2)),
        center_y / 27.0,
        center_x / 27.0,
    ])
    return np.hstack([
        downsampled,
        row_projection,
        col_projection,
        quadrants,
        stats,
    ])


def random_features(images, n_features=4000, seed=0):
    """Fixed random projection followed by a ReLU; nothing is learned."""
    rng = np.random.default_rng(seed)
    x = images.reshape(images.shape[0], -1)
    weights = rng.normal(0.0, 1.0 / np.sqrt(x.shape[1]),
                         size=(x.shape[1], n_features))
    bias = rng.normal(0.0, 0.1, size=n_features)
    return np.maximum(x @ weights + bias, 0.0)


def ridge_predict(x_train, y_train, x_test, alpha):
    """Closed-form ridge regression on one-hot targets.

    Features are standardized with training-set statistics and the bias
    term is left unregularized. Solves (X^T X + alpha I) W = X^T Y directly.
    """
    mean = x_train.mean(axis=0)
    std = x_train.std(axis=0)
    std[std == 0.0] = 1.0
    x_train = np.hstack([(x_train - mean) / std, np.ones((len(x_train), 1))])
    x_test = np.hstack([(x_test - mean) / std, np.ones((len(x_test), 1))])
    targets = np.eye(N_CLASSES)[y_train]
    system = x_train.T @ x_train
    system[np.diag_indices_from(system)] += alpha
    system[-1, -1] -= alpha  # do not regularize the bias term
    weights = np.linalg.solve(system, x_train.T @ targets)
    return np.argmax(x_test @ weights, axis=1)


def evaluate(name, train_features, y_train, test_features, y_test, alpha):
    predictions = ridge_predict(train_features, y_train, test_features, alpha)
    accuracy = (predictions == y_test).mean() * 100.0
    print(f"{name:<38} alpha={alpha:<7g} test accuracy: {accuracy:.2f}%")
    return accuracy


def main():
    x_train, y_train, x_test, y_test = load_data()
    print(f"Fashion-MNIST: {len(x_train)} train / {len(x_test)} test")
    evaluate(
        "Raw pixels + ridge",
        x_train.reshape(len(x_train), -1), y_train,
        x_test.reshape(len(x_test), -1), y_test,
        alpha=1000.0,
    )
    evaluate(
        "Hand-crafted features + ridge",
        handcrafted_features(x_train), y_train,
        handcrafted_features(x_test), y_test,
        alpha=100.0,
    )
    evaluate(
        "HOG features + ridge",
        hog_features(x_train), y_train,
        hog_features(x_test), y_test,
        alpha=100.0,
    )
    evaluate(
        "Random features + ridge",
        random_features(x_train), y_train,
        random_features(x_test), y_test,
        alpha=100.0,
    )


if __name__ == "__main__":
    main()
