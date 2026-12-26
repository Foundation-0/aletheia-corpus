"""Hugging Face Space: ``demo.py``'s three modes: caption a photo, caption a video, or describe a photo and find it.

The Space holds this file, ``requirements.txt``, ``README.md``, ``demo.py`` and ``prh/``; the weights live in a model
repo named by the variable ``PRH_WEIGHTS`` (or a folder, e.g. a mounted volume): ``captioner.pt``, ``gallery.pt`` and
``examples/`` (photos ``*.jpg`` and videos ``*.mp4``). If that repo is private, give the Space an ``HF_TOKEN`` secret that can read it.
"""

import os
from pathlib import Path

import torch
from huggingface_hub import snapshot_download

from demo import Captioner, Gallery, app

source = os.environ["PRH_WEIGHTS"]
weights = Path(source) if Path(source).is_dir() else Path(snapshot_download(source))
captioner = Captioner.load(weights / "captioner.pt")
if not torch.cuda.is_available():  # CPU hardware: beam search, ~3 s a photo, instead of the consensus of 33 drafts (~12 s)
    captioner.beam, captioner.samples = 3, 0
examples = weights / "examples"
app(captioner, sorted(examples.glob("*.jpg")), Gallery.load(weights / "gallery.pt"), videos=sorted(examples.glob("*.mp4")))
