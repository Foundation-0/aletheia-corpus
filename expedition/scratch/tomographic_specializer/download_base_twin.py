import glob
import hashlib
import os
import struct
from huggingface_hub import snapshot_download

base_dir = snapshot_download(
    "thinkingmachines/Inkling-2-Mini-Base",
    allow_patterns=[
        "model-00001-of-00001.safetensors",
        "config.json",
        "tokenizer.json",
        "tokenizer_config.json",
        "special_tokens_map.json",
    ],
)
base_st = os.path.join(base_dir, "model-00001-of-00001.safetensors")
post_candidates = sorted(
    glob.glob(
        os.path.expanduser(
            "~/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini/snapshots/*/model-00001-of-00001.safetensors"
        )
    )
)
if not post_candidates:
    raise FileNotFoundError("Cached post-trained Inkling-2-Mini model.safetensors not found")
post_st = post_candidates[-1]


def header_info(path: str):
    size = os.path.getsize(path)
    with open(path, "rb") as f:
        hlen = struct.unpack("<Q", f.read(8))[0]
        hdr = f.read(hlen)
    return size, hlen, hashlib.sha256(hdr).hexdigest()


b_sz, b_hl, b_sha = header_info(base_st)
p_sz, p_hl, p_sha = header_info(post_st)
if (b_sz, b_hl, b_sha) != (p_sz, p_hl, p_sha):
    raise ValueError(f"Header mismatch: base={(b_sz, b_hl, b_sha)} vs post={(p_sz, p_hl, p_sha)}")

tok = os.path.join(base_dir, "tokenizer.json")
receipt = os.path.expanduser(
    "~/Projects/expedition/scratch/tomographic_specializer/SETUP_RECEIPT.md"
)
with open(receipt, "w", encoding="utf-8") as out:
    out.write("# SETUP_RECEIPT — Inkling-2-Mini Byte-Aligned Twin\n")
    out.write(f"- Base safetensors: `{base_st}` ({b_sz} bytes)\n")
    out.write(f"- Post safetensors: `{post_st}` ({p_sz} bytes)\n")
    out.write(f"- Tokenizer: `{tok}` (exists={os.path.exists(tok)})\n")
    out.write(f"- Header len: {b_hl} bytes | Header SHA-256: `{b_sha}` (EXACT MATCH)\n")
print("OK", base_st, post_st, b_sha)
