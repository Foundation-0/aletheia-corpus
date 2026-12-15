"""Fold the successful build captures into the weight-free publication evidence."""
import argparse
import hashlib
import json
from pathlib import Path


W = Path(__file__).resolve().parent


def extract(sanitizer_exit):
    if sanitizer_exit or (W/"sanitized.log").stat().st_size or (W/"native.log").read_text().splitlines() != [
            "e8p selftests passed"]*3:
        raise ValueError("inspect build diagnostics")
    output = dict(sanitizer_exit=sanitizer_exit, sanitizer_diagnostics=0,
                  sanitizer_scope="packed kernels and upstream ternary C; process leak detection off for Python",
                  compiler="GCC 16.2.1", numpy="2.3.5", native_dot="vpdpbusd", avx2_dot="vpmaddubsw",
                  fields=["all_four_fixture_logits_sha256", "all_128_heldout_logits_sha256"])
    captures = {}
    for label, path in (("native", "native_full"), ("avx2", "avx2_full_capture"),
                        ("sanitized", "sanitized_capture")):
        raw = (W/(path+".json")).read_bytes()
        capture = json.loads(raw)
        captures[label] = hashlib.sha256(raw).hexdigest()
        output[label] = {arm: [row["prefix_all_logits_sha256"], row["heldout"]["logits_sha256"]]
                         for arm, row in capture.items()}
    output["full_capture_sha256"] = captures
    return output


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--sanitizer-exit", required=True, type=int)
    print(json.dumps(extract(p.parse_args().sanitizer_exit), indent=2))
