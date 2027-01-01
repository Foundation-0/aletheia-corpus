"""Prepare a fresh workspace containing only the task and its simulator."""

import argparse
from pathlib import Path
from shutil import copyfile
from zipfile import is_zipfile

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new directory outside this repo")
    dest = parser.parse_args().directory.resolve()
    if dest.is_relative_to(ROOT) or dest.exists():
        parser.error("Choose a new directory outside this repo")
    scene = ROOT / "unitree" / "scene.npz"
    if not is_zipfile(scene):
        parser.error("Run git lfs pull -I unitree/scene.npz from the repository root")

    plant = dest / "plant"
    plant.mkdir(parents=True)
    with np.load(scene) as data:
        (plant / "scene.mjb").write_bytes(data["mjb"].tobytes())
        np.savez_compressed(
            plant / "friction.npz",
            static=data["static"],
            kinetic=data["dynamic"],
            speed=data["speed"],
        )
    for name in ("TASK.md", "arena.py", "requirements.txt"):
        copyfile(HERE / name, dest / name)
    (dest / "licenses").mkdir()
    for name in ("pen-spin.txt", "robot.txt"):
        copyfile(ROOT / "unitree" / "licenses" / name, dest / "licenses" / name)


if __name__ == "__main__":
    main()
