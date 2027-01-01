"""Score an unchanged classifier with its query labels withheld."""
import argparse
import contextlib
import io
from pathlib import Path
import runpy
import sys
from types import SimpleNamespace
from unittest.mock import patch

import numpy as np
import torch
from torchvision.datasets import CIFAR100


class TrainingOnly(CIFAR100):
    """A local copy of train and meta suffices for development runs."""
    test_list = []


def examples(root, test):
    training = TrainingOnly(root, train=True, download=True)
    if test:
        return training, CIFAR100(root, train=False, download=True)

    labels = np.asarray(training.targets)
    classes = labels.argsort(kind="stable").reshape(100, 500)
    held = np.zeros(len(labels), dtype=bool)
    held[classes[:, -50:]] = True
    return tuple(
        SimpleNamespace(data=training.data[mask], targets=labels[mask].tolist())
        for mask in (~held, held)
    )


def predict(path, training, query_images):
    query = SimpleNamespace(data=query_images, targets=[-1] * len(query_images))

    def dataset(root, train, download=False):
        return training if train else query

    with (
        patch("torchvision.datasets.CIFAR100", dataset),
        patch.object(sys, "argv", [str(path), "."]),
        contextlib.redirect_stdout(io.StringIO()),
    ):
        scores = runpy.run_path(str(path))["s"]
    if scores.shape != (len(query_images), 100) or not scores.isfinite().all():
        raise ValueError("Expected 100 finite scores per image")
    return scores


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("data")
    parser.add_argument("--test", action="store_true", help="Use the official test set")
    args = parser.parse_args()
    training, query = examples(args.data, args.test)
    scores = predict(args.file, training, query.data)
    labels = torch.tensor(query.targets, device=scores.device)
    ranks = scores.argsort(dim=1, descending=True, stable=True)
    for k in (1, 5):
        correct = int((ranks[:, :k] == labels[:, None]).any(1).sum())
        print(f"Top-{k} {correct}/{len(labels)} ({correct / len(labels):.2%})")


if __name__ == "__main__":
    main()
