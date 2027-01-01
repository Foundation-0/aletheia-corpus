"""Run with python -m unittest imagenet.test_evaluate from the repository root."""

import csv
import io
import subprocess
import sys
import unittest
from argparse import Namespace
from contextlib import redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import torch
from PIL import ImageFile

from imagenet import evaluate


class Devices(unittest.TestCase):
    def setUp(self):
        self.cuda = self.enterContext(patch.object(torch.cuda, "is_available"))
        self.mps = self.enterContext(patch.object(torch.backends.mps, "is_available"))
        self.cuda.return_value = self.mps.return_value = False

    def select(self, requested="auto", model="6.3"):
        return evaluate.select_device(torch, model, requested).type

    def test_auto_prefers_cuda_then_mps_then_cpu(self):
        self.cuda.return_value = self.mps.return_value = True
        self.assertEqual(self.select(), "cuda")
        self.cuda.return_value = False
        self.assertEqual(self.select(), "mps")
        self.mps.return_value = False
        self.assertEqual(self.select(), "cpu")

    def test_explicit_device_overrides_auto(self):
        self.cuda.return_value = self.mps.return_value = True
        for name in ("cuda", "mps", "cpu"):
            with self.subTest(name=name):
                self.assertEqual(self.select(name), name)

    def test_unavailable_explicit_device_fails(self):
        for name in ("cuda", "mps"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, name):
                self.select(name)

    def test_other_models_still_require_cuda(self):
        self.mps.return_value = True
        for model in ("6.2", "alexnet", "resnet18"):
            with self.subTest(model=model):
                self.cuda.return_value = False
                with self.assertRaisesRegex(ValueError, "requires CUDA"):
                    self.select(model=model)
                self.cuda.return_value = True
                self.assertEqual(self.select(model=model), "cuda")
                for name in ("cpu", "mps"):
                    with self.assertRaisesRegex(ValueError, "requires CUDA"):
                        self.select(name, model)

    def test_timing_waits_for_the_selected_device(self):
        with patch.object(torch.cuda, "synchronize") as cuda, patch.object(
            torch.mps, "synchronize"
        ) as mps:
            evaluate.synchronize(torch, torch.device("cpu"))
            cuda.assert_not_called()
            mps.assert_not_called()
            evaluate.synchronize(torch, torch.device("mps"))
            mps.assert_called_once_with()
            cuda.assert_not_called()
            evaluate.synchronize(torch, torch.device("cuda"))
            cuda.assert_called_once_with()
            mps.assert_called_once_with()


class Inference(unittest.TestCase):
    def require_weights(self):
        with (evaluate.ROOT / "6.3/model/data.pt").open("rb") as f:
            if f.read(7) == b"version":
                self.skipTest("Run git lfs pull -I imagenet/6.3/model/data.pt")

    def test_legacy_cuda_submission(self):
        # A refit may import a sibling module and only accept load(directory).
        photo = evaluate.ROOT.parent / "figures/pen-spin.jpg"
        with TemporaryDirectory() as directory:
            folder = Path(directory)
            (folder / "model.py").write_text(
                "from sibling import predict\n"
                "def load(directory):\n"
                "    return predict\n"
            )
            (folder / "sibling.py").write_text("def predict(rgb): return [4, 3, 2, 1, 0]\n")
            for version in ("6.2", "6.3"):
                argv = ["evaluate.py", version, str(photo), "--weights", directory]
                with (
                    self.subTest(version=version),
                    patch.object(torch.cuda, "is_available", return_value=True),
                    patch.object(torch, "set_num_threads"),
                    patch.object(torch, "set_grad_enabled"),
                    patch.object(ImageFile, "LOAD_TRUNCATED_IMAGES", True),
                    patch.object(sys, "argv", argv),
                    patch.object(sys, "path", sys.path.copy()),
                    patch.dict(sys.modules),
                    redirect_stdout(io.StringIO()) as output,
                ):
                    sys.modules.pop("model", None)
                    evaluate.main()
                    ids = [int(row.split()[0]) for row in output.getvalue().splitlines()]
                    self.assertEqual(ids, [4, 3, 2, 1, 0])

    @unittest.skipUnless(torch.cuda.is_available(), "requires a CUDA GPU")
    def test_cuda_matches_frozen_classifier(self):
        self.require_weights()
        root = evaluate.ROOT
        release = root / "6.3"
        photo = root.parent / "figures/pen-spin.jpg"
        command = [sys.executable, root / "evaluate.py", "6.3", photo]
        # Use the original CUDA-only code with the same final weights.
        with TemporaryDirectory() as directory:
            folder = Path(directory)
            (folder / "model.py").symlink_to(release / "training/choice/model.py")
            (folder / "data.pt").symlink_to(release / "model/data.pt")
            expected = subprocess.check_output(command + ["--weights", directory])
            actual = subprocess.check_output(command + ["--device", "cuda"])
            self.assertEqual(len(expected.splitlines()), 5)
            self.assertEqual(actual, expected)

    def test_local_heuristic_uses_the_selected_device(self):
        with TemporaryDirectory() as directory:
            folder = Path(directory)
            (folder / "model.py").write_text(
                "def load(directory, device=None):\n"
                "    assert device.type == 'cpu'\n"
                "    return lambda rgb: [5, 4, 3, 2, 1]\n"
            )
            args = Namespace(model="6.3", weights=folder)
            predict = evaluate.load_portable(args, torch.device("cpu"))
            self.assertEqual(predict(None), [5, 4, 3, 2, 1])

    def test_cpu_photo(self):
        self.require_weights()
        root = evaluate.ROOT
        photo = root.parent / "cifar100/no-imports/results/example.png"
        output = subprocess.check_output(
            [sys.executable, root / "evaluate.py", "6.3", photo, "--device", "cpu"],
            text=True,
        )
        with (root / "6.3/evaluation/classes.csv").open() as f:
            labels = {r["class_id"]: r["wnid"] for r in csv.DictReader(f)}
        rows = output.splitlines()
        self.assertEqual(len(rows), 5)
        self.assertEqual(len(set(rows)), 5)
        for row in rows:
            index, wnid = row.split()
            self.assertEqual(labels[index], wnid)


if __name__ == "__main__":
    unittest.main()
