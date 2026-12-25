"""Caption any image or video, or find images from a description, with encoders that never saw an image-caption pair.

Frozen self-supervised image embedding -> one rotation (fitted by ``caption.py``) -> a decoder trained on text only;
a video is captioned from the mean of its frames' rotated embeddings, scene by scene and as a whole; and backwards:
the text JEPA's embedding of a description -> the photos whose rotated embeddings are closest.

    python demo.py --decoder <decode run> --rotation <caption.py --out>/rotation.pt --image-model dinov2-g+avg,dinov3-l+avg \
        --beam 1 --samples 32 --save captioner.pt
    python demo.py --captioner captioner.pt photo1.jpg photo2.jpg clip.mp4
    python demo.py --captioner captioner.pt --index-photos data/imagenet:train --shard 0/16 --save-gallery part0.pt   # GPU
    python demo.py --gallery part*.pt --save-gallery gallery.pt                                                       # merge
    python demo.py --captioner captioner.pt --gallery gallery.pt --app --examples <folder of photos>   # pip install -e ".[app]"

A ``captioner.pt`` bundle holds everything inference needs (image encoder names, rotation, text JEPA, decoder weights
in bfloat16) and loads without the training runs; a gallery file holds photos' rotated embeddings and thumbnails.
"""

import argparse
import base64
import collections
import functools
import hashlib
import html
import io
import tempfile
import threading
import time
from pathlib import Path

import torch
import torch.nn.functional as F
from PIL import Image, ImageOps

from prh.captioner import IMAGE_NAMES, SEE, Captioner, photo
from prh.features import embed_images, encode_images
from prh.views import image_eval_view

torch.backends.cuda.enable_cudnn_sdp(False)  # cuDNN attention fails on some GPUs in bfloat16 ("No valid execution plans")
#: one pass of the captioner on the GPU at a time: bounded memory on a 16 GB GPU, and reproducible sampling
GPU = threading.Lock()
#: most photos captioned in one pass (the app gathers visitors' photos that wait in its queue); fewer on a 16 GB GPU
BATCH = 16 if not torch.cuda.is_available() or torch.cuda.get_device_properties(0).total_memory > 20 * 2**30 else 8
PAPER, CODE = "https://arxiv.org/abs/2610.39302", "https://github.com/galilai-group/prh-proof"
ASK_PHOTO = "<p class='meta'>Upload a photo, paste one, or pick an example below.</p>"
QUERIES = [
    "a dog catching a frisbee on the beach",
    "a child playing the violin",
    "a hot air balloon over the desert",
    "a horse-drawn carriage in the snow",
    "a firefighter spraying water on a burning house",
    "fresh bread in a bakery window",
    "a cat sleeping on a laptop keyboard",
    "a lighthouse at sunset",
]

#: the webcam source asks for the camera facing away from the user (phones), at up to 1920x1440
REAR_CAMERA = {"facingMode": "environment", "width": {"ideal": 1920}, "height": {"ideal": 1440}}


VIDEOS = {".mp4", ".mov", ".webm", ".mkv", ".avi", ".m4v"}
#: the small image encoder that watches a video's frames for changes of content (:func:`video_captions`)
WATCHER = "dinov2-s"


def frames(video, n: int = 8, seconds: float = 120.0, fps: float = 0.0) -> tuple[list[Image.Image], list[float], float]:
    """Evenly spaced frames of a video's first ``seconds``, their times, and the length of that window in seconds.

    Frames are upright RGB, as a player shows them.

    ``n`` frames, or with ``fps``, that many frames a second (at least ``n``, at most 64).
    """
    import cv2

    cap = cv2.VideoCapture(str(video))
    rate, window = fps, None
    fps = cap.get(cv2.CAP_PROP_FPS) or 25.0
    count = int(cap.get(cv2.CAP_PROP_FRAME_COUNT))
    if count <= 0:  # no frame count in the header (some WebM): count by reading through, then read again
        window = int(seconds * fps)
        count = next((i for i in range(window) if not cap.grab()), window)
        cap.release()
        cap = cv2.VideoCapture(str(video))
    last = min(count, int(seconds * fps))
    if rate:
        n = int(min(64, max(n, last / fps * rate)))
    pick = torch.linspace(0, last - 1, n + 2)[1:-1].round().long().unique().tolist()
    out, times = [], []
    for k, i in enumerate(pick):  # skip the very first and last frames, often black or a fade
        if window is None:
            cap.set(cv2.CAP_PROP_POS_FRAMES, i)
        else:  # sequential: these containers cannot seek reliably
            for _ in range(i - (pick[k - 1] if k else -1) - 1):
                cap.grab()
        ok, f = cap.read()
        if ok:
            out.append(Image.fromarray(cv2.cvtColor(f, cv2.COLOR_BGR2RGB)))
            times.append(i / fps)
    cap.release()
    return out, times, last / fps


def chunks(e: torch.Tensor, cut: float = 0.45, least: int = 2, longest: int = 5, most: int = 12) -> list[list[int]]:
    """Consecutive frames of like content, from unit embeddings ``e`` ``[N, d]`` of frames in time order.

    A chunk ends where a frame's cosine with the chunk's mean embedding falls below ``cut`` (the scene or the activity
    changed) once it holds ``least`` frames, or when it holds ``longest`` frames; ``longest`` grows if needed so that there
    are at most ``most`` chunks. At a frame a second: a new caption every 2 to 5 seconds, sooner when the content changes.
    """
    longest = max(longest, -(-len(e) // most))
    least, out = min(least, longest), [[0]]
    for i in range(1, len(e)):
        n = len(out[-1])
        if n >= longest or (n >= least and float(F.normalize(e[out[-1]].mean(0), dim=0) @ e[i]) < cut):
            out.append([])
        out[-1].append(i)
    return out


def captioned_copy(video, cues: list[tuple[float, float, str]], length: float, out, width: int = 1280) -> Path:
    """An MP4 of a video's first ``length`` seconds with its captions drawn on, at most ``width`` wide, with its sound.

    Args:
        video: the video file.
        cues: ``(start, end, caption)`` in seconds, as :func:`spans` gives them.
        length: seconds to render (the window that was captioned).
        out: where to write the MP4 (H.264 by the ffmpeg of ``imageio-ffmpeg``).
        width: largest output width in pixels.
    """
    import subprocess
    import textwrap

    import cv2
    import imageio_ffmpeg
    from PIL import ImageDraw, ImageFont

    cap = cv2.VideoCapture(str(video))
    fps = cap.get(cv2.CAP_PROP_FPS) or 25.0
    ok, frame = cap.read()  # the first frame, upright: its size is the output's (phones store portrait videos rotated)
    if not ok:
        raise ValueError(f"cannot read {video}")
    h, w = frame.shape[:2]
    scale = min(1.0, width / w)
    size = (int(w * scale) // 2 * 2, int(h * scale) // 2 * 2)
    font = ImageFont.load_default(size=max(14, size[1] // 20))
    ffmpeg = [imageio_ffmpeg.get_ffmpeg_exe(), "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "rgb24"]
    ffmpeg += ["-s", f"{size[0]}x{size[1]}", "-r", f"{fps}", "-i", "-", "-i", str(video), "-map", "0:v", "-map", "1:a?"]
    ffmpeg += ["-c:v", "libx264", "-preset", "veryfast", "-crf", "22", "-pix_fmt", "yuv420p", "-c:a", "aac", "-shortest"]
    ffmpeg += ["-movflags", "+faststart", str(out)]
    proc = subprocess.Popen(ffmpeg, stdin=subprocess.PIPE)
    wrap = max(20, int(size[0] / (0.55 * font.size)))  # characters a line, for about 90% of the width
    for i in range(int(length * fps)):
        if i:
            ok, frame = cap.read()
            if not ok:
                break
        image = Image.fromarray(cv2.cvtColor(frame, cv2.COLOR_BGR2RGB)).resize(size)
        text = next((c for a, b, c in cues if a <= i / fps < b), None)
        if text:
            draw, lines = ImageDraw.Draw(image, "RGBA"), "\n".join(textwrap.wrap(text, wrap))
            x0, y0, x1, y1 = draw.multiline_textbbox((0, 0), lines, font=font, align="center", spacing=4)
            x, y = (size[0] - (x1 - x0)) / 2, size[1] - (y1 - y0) - size[1] / 14
            pad = font.size / 3
            draw.rectangle((x - pad, y - pad, x + x1 - x0 + pad, y + y1 - y0 + pad), fill=(0, 0, 0, 180))
            draw.multiline_text((x - x0, y - y0), lines, font=font, fill="white", align="center", spacing=4)
        proc.stdin.write(image.tobytes())
    cap.release()
    proc.stdin.close()
    if proc.wait():
        raise RuntimeError("ffmpeg failed to write the captioned video")
    return Path(out)


def spans(groups: list[list[int]], times: list[float], length: float) -> list[tuple[float, float]]:
    """Contiguous ``(start, end)`` seconds of consecutive groups of frames.

    Each boundary lies halfway between the last frame of one group and the first frame of the next.
    """
    cuts = [(times[a[-1]] + times[b[0]]) / 2 for a, b in zip(groups, groups[1:])]
    return list(zip([0.0] + cuts, cuts + [length]))


def video_captions(captioner: "Captioner", path, per_chunk: int = 2, same: float = 0.97):
    """Caption a video chunk by chunk, as selective decoding does: decode only when the content changes.

    A small encoder (:data:`WATCHER`) embeds about a frame a second; :func:`chunks` splits them where the
    content changes or every few seconds; the ``per_chunk`` frames most typical of each chunk go through the captioner,
    which captions their mean embedding, unless the chunk's mean embedding stays within cosine ``same`` of the last
    decoded chunk's: then nothing changed and its caption is reused. The chunks to decode and the whole video (the mean
    over the chunks, weighted by their length) go through the decoder in one pass. Yields, in order: ``("frames",
    images, times, length)``, then ``("chunk", indices, key frame, caption)`` for each chunk in time order, then
    ``("video", caption)``.
    """
    images, times, length = frames(path, fps=1.0)
    yield "frames", images, times, length
    if not images:
        return
    with GPU:
        e = F.normalize(embed_images(WATCHER, images), dim=1)
        parts = chunks(e)
        means = [F.normalize(e[g].mean(0), dim=0) for g in parts]
        typical = [(e[g] @ m).argsort(descending=True)[:per_chunk].tolist() for g, m in zip(parts, means)]
        source = [0]  # the chunk whose caption each chunk shows: itself if its content changed, else the last decoded
        for i in range(1, len(parts)):
            source.append(i if float(means[i] @ means[source[-1]]) < same else source[-1])
        new = sorted(set(source))
        z = captioner.rotate([images[parts[i][j]] for i in new for j in typical[i]])
        z = torch.stack([x.mean(0) for x in z.split([len(typical[i]) for i in new])])
        weight = torch.tensor([sum(len(g) for g, s in zip(parts, source) if s == i) for i in new], dtype=z.dtype)
        whole = weight @ z / len(images)
        texts = captioner.caption(torch.cat([z, whole[None]]) if len(new) > 1 else z, together=True)
    said = dict(zip(new, texts))
    for g, s, t in zip(parts, source, typical):
        yield "chunk", g, g[t[0]], said[s]
    yield "video", texts[-1]


class Gallery:
    """Photos to find by description: their directions in the text JEPA's space, class labels and thumbnails.

    Args:
        z: ``[N, d]`` :meth:`Captioner.direction` of each photo's rotated embedding.
        labels: ``[N]`` class of each photo, an index into ``names`` (-1: none).
        names: class names.
        thumbs: the thumbnails' JPEG files, concatenated (uint8); photo ``i``'s is ``thumbs[offsets[i]:offsets[i + 1]]``.
        offsets: ``[N + 1]``.
        source: where the photos come from (shown in the app).
    """

    def __init__(self, z, labels, names, thumbs, offsets, source=""):
        self.z, self.labels, self.names, self.thumbs, self.offsets, self.source = (
            z.float(),
            labels,
            names,
            thumbs,
            offsets,
            source,
        )

    def __len__(self) -> int:
        return len(self.z)

    @classmethod
    def index(cls, captioner: Captioner, dataset: str, shard=(0, 1), size=160, batch_size=256, workers=16) -> "Gallery":
        """Shard ``i`` of ``n`` of a HuggingFace image dataset, through the captioner's image encoders and rotation.

        ``dataset``: ``path:split`` of a dataset saved on disk, with an ``image`` column and optionally a class ``label``.
        """
        from datasets import load_from_disk

        path, split = dataset.rsplit(":", 1)
        ds = load_from_disk(path)[split]
        names = getattr(ds.features.get("label"), "names", [])
        ds, view = ds.shard(shard[1], shard[0], contiguous=True), image_eval_view()

        def load(rows):  # in the workers: decode, the encoders' input and a square JPEG thumbnail
            ims, jpegs = [photo(r["image"]) for r in rows], []
            for im in ims:
                buf = io.BytesIO()
                ImageOps.fit(im, (size, size)).save(buf, "JPEG", quality=85)
                jpegs.append(buf.getvalue())
            return torch.stack([view({"image": im})["image"] for im in ims]), jpegs, [r.get("label", -1) for r in rows]

        z, labels, jpegs = [], [], []
        for x, j, y in torch.utils.data.DataLoader(ds, batch_size, num_workers=workers, collate_fn=load):
            z.append(captioner.direction(captioner.rot(encode_images(captioner.image_model, x, SEE).double())))
            labels, jpegs = labels + y, jpegs + j
        offsets = torch.tensor([0] + [len(b) for b in jpegs]).cumsum(0)
        thumbs = torch.frombuffer(bytearray(b"".join(jpegs)), dtype=torch.uint8)
        return cls(torch.cat(z), torch.tensor(labels), names, thumbs, offsets, f"{Path(path).name} {split}")

    def save(self, path: str | Path) -> None:
        torch.save({**vars(self), "z": self.z.half()}, path)

    @classmethod
    def load(cls, *paths) -> "Gallery":
        """A gallery file (thumbnails stay on disk until shown), or several shards of one, concatenated."""
        parts = [torch.load(p, map_location="cpu", weights_only=True, mmap=True) for p in paths]
        if len(parts) == 1:
            return cls(**parts[0])
        start = torch.tensor([0] + [len(p["thumbs"]) for p in parts]).cumsum(0)
        offsets = torch.cat([parts[0]["offsets"][:1]] + [p["offsets"][1:] + s for p, s in zip(parts, start)])
        cat = {k: torch.cat([p[k] for p in parts]) for k in ("z", "labels", "thumbs")}
        return cls(**cat, names=parts[0]["names"], offsets=offsets, source=parts[0]["source"])

    def search(self, q: torch.Tensor, k: int = 10, folder=None) -> list[tuple[Image.Image | str, str]]:
        """The ``k`` photos whose directions are closest to ``q`` ``[d]`` (:meth:`Captioner.read`), with class names.

        Photos are images, or with a ``folder``, the paths of their JPEG files there, each written once (an app can then
        serve the same photo to many visitors at once, while gradio rewrites the file of an image each time it is shown).
        """
        out = []
        for i in (self.z @ q.float()).topk(k).indices.tolist():
            jpeg = self.thumbs[self.offsets[i] : self.offsets[i + 1]].numpy().tobytes()
            label = self.names[self.labels[i]].split(",")[0] if self.names and self.labels[i] >= 0 else ""
            if folder is None:
                out.append((Image.open(io.BytesIO(jpeg)), label))
                continue
            path = Path(folder) / f"{i}.jpg"
            if not path.exists():  # whole or not at all: write elsewhere, then rename
                part = path.with_suffix(f".{threading.get_ident()}.part")
                part.write_bytes(jpeg)
                part.replace(path)
            out.append((str(path), label))
        return out


CSS = """
.gradio-container {max-width: 1080px !important; margin: auto;}
#title h1 {font-size: 2.1rem; margin-bottom: 0.2rem;}
#title p {font-size: 1.05rem; color: var(--body-text-color-subdued);}
#caption, #video_caption {min-height: 9rem; padding: 1.4rem 1.6rem; border-radius: 14px; background: var(--block-background-fill);
          border: 1px solid var(--border-color-primary);}
#caption p, #video_caption p {font-size: 1.55rem; line-height: 1.35; font-family: Georgia, 'Times New Roman', serif; margin: 0;}
.meta, #caption p.meta, #video_caption p.meta {font-size: 0.85rem; color: var(--body-text-color-subdued); font-family: var(--font); margin-top: 0.9rem;}
#query textarea {font-size: 1.2rem;}
#found .grid-wrap {height: auto !important; max-height: none !important;}
@media (max-width: 640px) {#found .grid-container {--grid-cols: 3 !important;}}
#scenes .scene {display: flex; gap: 0.9rem; align-items: center; padding: 0.55rem 0; border-top: 1px solid var(--border-color-primary);}
#scenes .scene img {width: 9.5rem; border-radius: 8px; flex: none;}
#scenes .when {font-size: 0.8rem; color: var(--body-text-color-subdued); font-variant-numeric: tabular-nums;}
#scenes .strip {display: grid; grid-template-columns: repeat(4, 1fr); gap: 0.35rem;}
#scenes .strip img {width: 100%; border-radius: 6px;}
#scenes p {font-size: 1.1rem; line-height: 1.3; font-family: Georgia, 'Times New Roman', serif; margin: 0.1rem 0 0;}
#video video::cue {background: rgba(0, 0, 0, 0.72); color: #fff; font-family: Georgia, 'Times New Roman', serif; font-size: 1.15rem;
                   line-height: 1.35;}
#parts .track {position: relative; height: 1.6rem; border-radius: 7px; overflow: hidden; background: var(--neutral-200);}
#parts .part {position: absolute; top: 0; bottom: 0; display: flex; align-items: center; justify-content: center; cursor: pointer;
              font-size: 0.75rem; color: var(--body-text-color-subdued); background: var(--color-accent-soft);
              border-left: 2px solid var(--background-fill-primary); transition: background 0.2s;}
#parts .part:first-child {border-left: 0;}
#parts .part.now {background: var(--color-accent); color: #fff;}
#parts .head {position: absolute; top: 0; bottom: 0; width: 2px; left: 0; background: var(--body-text-color); pointer-events: none;}
#parts .legend {font-size: 0.8rem; color: var(--body-text-color-subdued); margin-top: 0.35rem;}
footer {display: none !important;}
"""


def _clock(t: float) -> str:
    return f"{int(t // 60)}:{int(t % 60):02d}"


def _jpeg(image: Image.Image, size: tuple[int, int]) -> str:
    """A thumbnail as a data URI, to show inline in HTML."""
    buf = io.BytesIO()
    ImageOps.fit(image, size).save(buf, "JPEG", quality=85)
    return "data:image/jpeg;base64," + base64.b64encode(buf.getvalue()).decode()


#: the part bar under the video: a playhead follows the player, the playing part lights up, a click jumps to a part
PARTS_JS = """
const tick = () => {
  const v = document.querySelector('#video video'), bar = element.querySelector('.track');
  if (!v || !bar) return;
  const t = v.currentTime, length = parseFloat(bar.dataset.length) || v.duration || 1;
  bar.querySelector('.head').style.left = Math.min(100, (100 * t) / length) + '%';
  bar.querySelectorAll('.part').forEach((p) => p.classList.toggle('now', t >= +p.dataset.start && t < +p.dataset.end));
};
element.addEventListener('click', (e) => {
  const p = e.target.closest('.part'), v = document.querySelector('#video video');
  if (p && v) { v.currentTime = +p.dataset.start + 0.05; v.play(); }
});
setInterval(tick, 200);
"""


def _bar(cues: list[tuple[float, float, str]], length: float) -> str:
    """The parts of a video as a bar: one segment per part, numbered, titled by its caption."""
    segs = "".join(
        f"<div class='part' data-start='{a:.2f}' data-end='{b:.2f}' "
        f"style='left:{100 * a / length:.3f}%;width:{100 * (b - a) / length:.3f}%' title='{html.escape(text)}'>{k + 1}</div>"
        for k, (a, b, text) in enumerate(cues)
    )
    legend = "Each boundary is a change of scene or activity, and a new caption on the video; click a part to jump to it."
    return f"<div class='track' data-length='{length:.2f}'>{segs}<div class='head'></div></div><p class='legend'>{legend}</p>"


def _row(image: Image.Image, first: float, last: float, text: str) -> str:
    """One part of a video: its key frame, its time span and its caption."""
    when = _clock(first) + (f"–{_clock(last)}" if _clock(last) != _clock(first) else "")
    return (
        f"<div class='scene'><img src='{_jpeg(image, (288, 216))}' alt=''><div><span class='when'>{when}</span>"
        f"<p>{html.escape(text)}</p></div></div>"
    )


def app(
    captioner: Captioner, examples=(), gallery: Gallery | None = None, share: bool = False, port: int = 7860, videos=()
) -> None:
    """A browser page: caption a photo or a video; with a ``gallery``, also describe a photo and find it."""
    import gradio as gr

    # what was captioned or found already, so that examples and repeats cost nothing: photo (size, hash of its pixels)
    # -> (caption, seconds); video file's hash -> what the page shows of it
    seen, clips = {}, {}
    used = None  # visitors' requests since the Space started: counted once the warm-up below is done

    def usage(kind, n=1):
        """A line in the Space's logs per request, with the totals since it started; never what was sent."""
        if used is None:
            return
        used[kind] += n
        print(f"usage {kind} +{n} totals", " ".join(f"{k}={v}" for k, v in sorted(used.items())), flush=True)

    def caption(images):
        """Captions of photos as HTML, the new ones in one pass: a gradio batch function (a list in, a list per output)."""
        if n := sum(im is not None for im in images):
            usage("photo", n)
        keys = [None if im is None else (im.size, hashlib.sha1(im.tobytes()).digest()) for im in images]
        new = {k: im for k, im in zip(keys, images) if k is not None and k not in seen}
        if new:
            with GPU:
                start = time.perf_counter()
                texts = captioner.caption(captioner.rotate(list(new.values())), together=True)
                took = time.perf_counter() - start
            if len(seen) > 100_000:  # a few MB: start over rather than grow without bound
                seen.clear()
            seen.update({k: (text, took) for k, text in zip(new, texts)})
        out = [ASK_PHOTO] * len(keys)
        for i, k in enumerate(keys):
            if k is not None:
                text, took = seen[k]
                out[i] = f"<p>{html.escape(text)}</p><p class='meta'>{captioner.describe()} · {took:.1f} s</p>"
        return [out]

    def watch(path):
        """A video's captions as the page shows them, computed once per file. Yields ``("frames", (status, strip))``
        once its frames are read, then ``("done", (caption, part bar, part list, cues, length))``, or ``("failed", None)``.
        """
        key = hashlib.sha1(Path(path).read_bytes()).digest()
        if key not in clips:
            start, groups, texts, keys = time.perf_counter(), [], [], []
            for event in video_captions(captioner, path):
                if event[0] == "frames":
                    images, times, length = event[1:]
                    if not images:
                        yield "failed", None
                        return
                    shown = [images[i] for i in torch.linspace(0, len(images) - 1, min(8, len(images))).round().long()]
                    strip = "".join(f"<img src='{_jpeg(im, (160, 120))}' alt=''>" for im in shown)
                    status = f"<p class='meta'>Watching {len(images)} frames for changes…</p>"
                    yield "frames", (status, f"<div class='strip'>{strip}</div>")
                elif event[0] == "chunk" and texts and event[3] == texts[-1]:  # same caption as the part before: one part
                    groups[-1] = groups[-1] + event[1]
                elif event[0] == "chunk":
                    groups, texts, keys = groups + [event[1]], texts + [event[3]], keys + [event[2]]
                else:
                    whole = event[1]
            cues = [(a, b, t) for (a, b), t in zip(spans(groups, times, length), texts)]
            took, n = time.perf_counter() - start, len(groups)
            meta = f"The whole video · {n} part{'s' * (n > 1)}, captioned on the video each time the content changes · "
            meta += f"{len(images)} frames watched · {captioner.describe()} · {took:.1f} s"
            rows = "".join(_row(images[k], a, b, t) for k, (a, b, t) in zip(keys, cues))
            if len(clips) > 500:  # each a few hundred kB
                clips.clear()
            clips[key] = f"<p>{html.escape(whole)}</p><p class='meta'>{meta}</p>", _bar(cues, length), rows, cues, length
        yield "done", clips[key]

    def caption_video(path):
        """Streams (player, whole-video caption, part bar, part list, what a captioned copy needs, its two buttons).

        First the frames, then the parts' and the whole video's captions, with the parts' captions as closed captions
        on the player.
        """
        busy = (gr.skip(), gr.Button(visible=False), gr.DownloadButton(visible=False))
        if path is None:
            yield gr.skip(), "<p class='meta'>Upload a video or record one, or pick an example below.</p>", "", "", *busy
            return
        usage("video")
        for kind, out in watch(path):
            if kind == "failed":
                yield gr.skip(), "<p class='meta'>Could not read frames from this video; try an MP4.</p>", "", "", *busy
            elif kind == "frames":
                yield gr.skip(), out[0], "", out[1], *busy
            else:
                head, bar, rows, cues, length = out
                yield (
                    gr.Video(value=path, subtitles=[{"text": t, "timestamp": [a, b]} for a, b, t in cues]),
                    head,
                    bar,
                    rows,
                    {"path": path, "cues": cues, "length": length},
                    gr.Button(visible=True),
                    gr.DownloadButton(visible=False),
                )

    def make_copy(done):
        """The captioned video as an MP4 to download (the player's own download gives the file as uploaded)."""
        if not done:
            return gr.skip(), gr.skip()
        out = Path(tempfile.mkdtemp()) / f"{Path(done['path']).stem}_captioned.mp4"
        captioned_copy(done["path"], done["cues"], done["length"], out)
        return gr.Button(visible=False), gr.DownloadButton(value=str(out), visible=True)

    thumbs = tempfile.mkdtemp(prefix="prh-thumbs-")  # the photos found so far, one JPEG file each

    @functools.lru_cache(maxsize=4096)
    def search(text):
        start = time.perf_counter()
        found = gallery.search(captioner.read([text])[0], folder=thumbs)
        return found, time.perf_counter() - start

    def find(text):
        if not text or not text.strip():
            return [], "<p class='meta'>Describe a photo, or pick an example below.</p>"
        usage("find")
        found, took = search(text.strip())
        return found, f"<p class='meta'>The closest of {len(gallery):,} photos ({html.escape(gallery.source)}) · {took:.2f} s</p>"

    # load every network, then caption the examples one at a time (as reproducible as before) before the first visitor
    caption([Image.new("RGB", (224, 224), (128, 128, 128))])
    for e in examples:
        caption([photo(e)])
    for v in videos:
        for _ in watch(str(v)):
            pass
    embed_images(WATCHER, [Image.new("RGB", (224, 224), (128, 128, 128))])
    for q in QUERIES if gallery is not None else []:
        find(q)
    used = collections.Counter()

    pairs = f"{captioner.pairs:,} image–text pairs" if captioner.pairs else "a few image–text pairs"
    names = " and ".join(IMAGE_NAMES.get(m, m) for m in captioner.image_model.split(","))
    vote = ", and keeps the caption its candidates agree on most" if captioner.samples else ""
    how = f"""1. **See.** Frozen self-supervised vision models ({names}), trained on images alone, embed the photo.
2. **Rotate.** One linear map with orthonormal rows, fitted on {pairs}, moves that embedding into the space of a
   text JEPA trained on text alone.
3. **Say.** A language model, fine-tuned on text alone to write back the caption of a text-JEPA embedding, decodes
   it{vote}.

No network here was ever trained on an image paired with its caption. A single rotation is enough because two
JEPAs whose positive pairs describe the same world states learn the same representation up to a rotation: the
*Platonic Representation Hypothesis*, proved for JEPAs."""
    how_find = f"""1. **Read.** The text JEPA, trained on text alone, embeds your description.
2. **Rotate.** Ahead of time, the vision models embedded every photo and the same rotation as for captions moved
   it into the text JEPA's space.
3. **Match.** The photos whose rotated embeddings point closest to your description come first.

No network here was ever trained on an image paired with its caption; the {pairs} only fitted the rotation."""
    how_video = f"""1. **Watch.** A small frozen vision model (DINOv2 ViT-S) embeds about a frame a second of the first two minutes.
2. **Cut.** A new part starts every 2 to 5 seconds, sooner when a frame's embedding drifts away from the current
   part's: the scene or the activity changed.
3. **Say.** Only when a part looks different from the last captioned one, its most typical frames go through the
   captioner's vision models and rotation and the decoder captions their mean embedding; otherwise the caption
   carries on. The mean over all parts gives the whole video's caption, and the parts' captions play as closed
   captions on the video.

Neither the vision models nor the decoder ever saw a video, or an image paired with its caption; the {pairs} only
fitted the rotation, on photos."""
    with gr.Blocks(title="Captions without pairs") as page:
        gr.Markdown(
            "# Captions without pairs\nAn image model and a text model, trained separately and never on image–caption "
            "pairs, joined by a single rotation: caption a photo or a video"
            + (", or describe a photo and find it." if gallery else ".")
            + f"\n\n[Paper]({PAPER}) · [Code]({CODE})",
            elem_id="title",
        )
        with gr.Tabs():
            with gr.Tab("Photo"):  # short labels: the three tabs fit a phone's width
                with gr.Row(equal_height=False):
                    with gr.Column(scale=5):
                        image = gr.Image(
                            type="pil",
                            label="Your photo",
                            sources=["upload", "webcam", "clipboard"],  # on a phone, upload also offers the camera
                            webcam_options=gr.WebcamOptions(mirror=False, constraints={"video": REAR_CAMERA}),
                            height=400,
                        )
                        button = gr.Button("Caption it", variant="primary", size="lg")
                    with gr.Column(scale=4):
                        out = gr.HTML(ASK_PHOTO, elem_id="caption")
                        with gr.Accordion("How it works", open=True):
                            gr.Markdown(how)
                if examples:
                    gr.Examples([[str(e)] for e in examples], inputs=image, label="Examples", examples_per_page=12)
            with gr.Tab("Video"):
                with gr.Row(equal_height=False):
                    with gr.Column(scale=5):
                        video = gr.Video(
                            label="Your video",
                            sources=["upload", "webcam"],
                            webcam_options=gr.WebcamOptions(mirror=False, constraints={"video": REAR_CAMERA}),
                            include_audio=True,  # keep the file as uploaded: dropping the audio would need ffmpeg
                            height=360,
                            elem_id="video",
                        )
                        parts = gr.HTML("", elem_id="parts", js_on_load=PARTS_JS)
                        video_button = gr.Button("Caption it", variant="primary", size="lg")
                        with gr.Row():
                            copy_button = gr.Button("Make a copy with the captions drawn on", visible=False)
                            download = gr.DownloadButton("Download the captioned video (MP4)", visible=False, variant="primary")
                        done = gr.State(None)
                    with gr.Column(scale=4):
                        video_out = gr.HTML(next(caption_video(None))[1], elem_id="video_caption")
                        timeline = gr.HTML("", elem_id="scenes")
                        with gr.Accordion("How it works", open=False):
                            gr.Markdown(how_video)
                outs = [video, video_out, parts, timeline, done, copy_button, download]
                if videos:  # an example runs at once; giving the player its captions must not start a new run
                    # watch() caches examples; gradio's cache gives the player its subtitles back as a file, which it rejects
                    gr.Examples(
                        [[str(v)] for v in videos], video, outs, caption_video, run_on_click=True, cache_examples=False,
                        label="Examples",
                    )
            if gallery is not None:
                with gr.Tab("Find photos"):
                    with gr.Row(equal_height=True):
                        query = gr.Textbox(
                            placeholder=QUERIES[0], show_label=False, container=False, scale=5, elem_id="query", max_length=200
                        )
                        go = gr.Button("Find it", variant="primary", size="lg", scale=1)
                    status = gr.HTML(find("")[1])
                    found = gr.Gallery(show_label=False, columns=5, object_fit="cover", preview=False, elem_id="found")
                    gr.Examples([[q] for q in QUERIES], inputs=query, label="Examples")
                    with gr.Accordion("How it works", open=False):
                        gr.Markdown(how_find)
                gr.on([query.submit, go.click], find, query, [found, status], api_name="find", concurrency_limit=4)
        # one listener per mode: the photos waiting in the queue go through the GPU together (and the GPU lock keeps the
        # modes from running on it at once); on a phone the caption sits below the photo: scroll to it once it arrives
        photo_in = [image.change, button.click]
        gr.on(photo_in, caption, image, out, api_name="caption", scroll_to_output=True, batch=True, max_batch_size=BATCH,
              concurrency_limit=1)
        video_in = [video.upload, video.stop_recording, video_button.click]
        gr.on(video_in, caption_video, video, outs, api_name="caption_video", concurrency_limit=2)
        video.clear(lambda: next(caption_video(None)), None, outs, api_name=False)
        copy_button.click(make_copy, done, [copy_button, download], api_name="captioned_copy")
        page.load(lambda: usage("visit"), None, None, api_name=False, queue=False)
    page.queue(default_concurrency_limit=2, max_size=512).launch(
        server_name="0.0.0.0",
        server_port=port,
        share=share,
        theme=gr.themes.Soft(primary_hue="blue"),
        css=CSS,
        max_file_size="100mb",  # phone videos
    )


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--captioner", type=Path, help="a bundle written with --save")
    p.add_argument("--decoder", type=Path, help="decode run (train.py --objective decode) or its checkpoint")
    p.add_argument("--rotation", type=Path, help="rotation.pt written by caption.py")
    p.add_argument("--image-model", default="dinov2", help="the image encoder the rotation was fitted on")
    p.add_argument("--pairs", type=int, default=0, help="number of pairs that fitted the rotation (shown in the app)")
    p.add_argument("--beam", type=int, default=3)
    p.add_argument("--samples", type=int, default=0, help="LLM decoders: samples added to the beams, keep their consensus")
    p.add_argument("--save", type=Path, help="write a captioner bundle and exit")
    p.add_argument("--index-photos", metavar="PATH:SPLIT", help="a HuggingFace image dataset on disk: write its gallery")
    p.add_argument("--shard", default="0/1", help="--index-photos: shard I/N of the dataset")
    p.add_argument("--gallery", type=Path, nargs="+", help="app: gallery file(s) to search; with --save-gallery, merge them")
    p.add_argument("--save-gallery", type=Path, help="where --index-photos, or the merged --gallery files, go")
    p.add_argument("--app", action="store_true", help="serve a browser page instead of captioning files")
    p.add_argument("--examples", type=Path, help="app: a folder of example photos and videos")
    p.add_argument("--share", action="store_true", help="app: also serve through a public gradio.live link")
    p.add_argument("--port", type=int, default=7860)
    p.add_argument("images", type=Path, nargs="*", help="photos or videos to caption")
    args = p.parse_args(argv)
    if args.gallery and args.save_gallery:  # merge shards: no network needed
        return Gallery.load(*args.gallery).save(args.save_gallery)
    if args.captioner:
        captioner = Captioner.load(args.captioner)
    elif args.decoder and args.rotation:
        captioner = Captioner.from_runs(
            args.decoder, args.rotation, args.image_model, beam=args.beam, pairs=args.pairs, samples=args.samples
        )
    else:
        p.error("give --captioner, or --decoder and --rotation")
    if args.save:
        return captioner.save(args.save)
    if args.index_photos:
        i, n = map(int, args.shard.split("/"))
        return Gallery.index(captioner, args.index_photos, (i, n)).save(args.save_gallery)
    if args.app:
        found = sorted(args.examples.iterdir()) if args.examples else []
        examples = [f for f in found if f.suffix.lower() in {".jpg", ".jpeg", ".png", ".webp"}]
        videos = [f for f in found if f.suffix.lower() in VIDEOS]
        gallery = Gallery.load(*args.gallery) if args.gallery else None
        return app(captioner, examples, gallery, args.share, args.port, videos)
    for f in args.images:
        if f.suffix.lower() in VIDEOS:  # each part, then the whole video
            for event in video_captions(captioner, f):
                if event[0] == "frames":
                    times = event[2]
                elif event[0] == "chunk":
                    print(f"{f.name} {_clock(times[event[1][0]])}-{_clock(times[event[1][-1]])}: {event[3]}")
                else:
                    print(f"{f.name}: {event[1]}")
        else:
            print(f"{f.name}: {captioner([f])[0]}")


if __name__ == "__main__":
    main()
