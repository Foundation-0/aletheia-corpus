"""Regenerates every certificate deterministically. Usage: generate_certs.py [outdir]"""
import hashlib
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from hydro_cert_q.certs import BUILDERS, dumps  # noqa: E402


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "certs")
    for name, build in BUILDERS.items():
        data = dumps(build()).encode("ascii")
        with open(os.path.join(out, name), "wb") as fh:
            fh.write(data)
        print(hashlib.sha256(data).hexdigest(), len(data), name, flush=True)


if __name__ == "__main__":
    main()
