"""Offline regression tests for the MuJoCo checkpoint loader."""

import csv
import hashlib
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import Mock, patch

from env import mujoco_eval


class CheckpointTest(unittest.TestCase):
    def setUp(self):
        with (mujoco_eval.ROOT / "results/mujoco11.csv").open() as f:
            self.rows = {row["task"]: row for row in csv.DictReader(f)}
        cache = TemporaryDirectory()
        self.addCleanup(cache.cleanup)
        self.archive = Path(cache.name) / "model.zip"
        self.archive.write_bytes(b"test checkpoint")
        self.hub = Mock()
        self.hub.hf_hub_download.return_value = str(self.archive)
        self.files = self.hub.HfApi.return_value.list_repo_files
        self.sb3 = Mock()
        modules = patch.dict(
            sys.modules,
            huggingface_hub=self.hub,
            stable_baselines3=self.sb3,
            sb3_contrib=Mock(),
            torch=Mock(),
        )
        modules.start()
        self.addCleanup(modules.stop)

    def test_pinned_archives(self):
        digest = hashlib.sha256(self.archive.read_bytes()).hexdigest()
        self.assertEqual(len(mujoco_eval.SB3_PINS), 5)
        for task in ("Ant", "Hopper", "Pusher", "Reacher", "Walker2d"):
            with self.subTest(task=task):
                row = self.rows[task + "-v5"]
                url = row["checkpoint_url"].removeprefix("https://huggingface.co/")
                repo, rev = url.split("/tree/")
                level = "medium" if task == "Ant" else "expert"
                name = f"{task.lower()}-v5-SAC-{level}.zip"
                other = name.lower()
                self.assertEqual(mujoco_eval.SB3_PINS[rev][0], name)
                # Use the fixture's digest in place of the real checkpoint's.
                with patch.dict(mujoco_eval.SB3_PINS, {rev: (name, digest)}):
                    for files in ([other, name], [name, other]):
                        self.files.return_value = files
                        download = self.hub.hf_hub_download
                        download.reset_mock()
                        mujoco_eval.comparison(row)
                        download.assert_called_once_with(repo, name, revision=rev)
                self.files.return_value = [other]
                with self.assertRaisesRegex(ValueError, "Expected one SB3 archive"):
                    mujoco_eval.comparison(row)

    def test_wrong_contents_rejected_before_loading(self):
        self.files.return_value = ["ant-v5-SAC-medium.zip", "ant-v5-sac-medium.zip"]
        with self.assertRaisesRegex(ValueError, "Unexpected SB3 archive contents"):
            mujoco_eval.comparison(self.rows["Ant-v5"])
        self.sb3.SAC.load.assert_not_called()

    def test_unpinned_revision_requires_one_archive(self):
        row = self.rows["Swimmer-v5"]
        self.files.return_value = ["README.md", "swimmer-v5-sac-expert.zip"]
        mujoco_eval.comparison(row)
        self.sb3.SAC.load.assert_called_once_with(str(self.archive), device="cpu")
        for files in ([], ["one.zip", "two.zip"]):
            self.files.return_value = files
            with self.assertRaisesRegex(ValueError, "Expected one SB3 archive"):
                mujoco_eval.comparison(row)
