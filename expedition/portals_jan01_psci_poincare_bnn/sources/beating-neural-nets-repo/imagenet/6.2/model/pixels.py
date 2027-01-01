"""Shape buckets retain aspect ratio while allowing fixed-size batches."""
import math

import numpy as np
from PIL import Image

SHAPES = ((384, 192), (320, 224), (272, 272), (224, 320), (192, 384))
_BOUNDARIES = np.sqrt(np.array([w / h for h, w in SHAPES[:-1]]) *
                      np.array([w / h for h, w in SHAPES[1:]]))


def resize(rgb):
    h, w = rgb.shape[:2]
    bucket = int(np.searchsorted(_BOUNDARIES, w / h))
    nh, nw = SHAPES[bucket]
    im = Image.fromarray(rgb)
    if (nw, nh) != im.size:
        im = im.resize((nw, nh), Image.Resampling.BILINEAR, reducing_gap=2)
    return bucket, np.asarray(im)
