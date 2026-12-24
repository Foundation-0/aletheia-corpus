"""Exercise the field protocol with the first prime and damaged certificates."""
import json
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    driver = runpy.run_path(str(HERE / "verify.py"))
    manifest = driver["field_manifest"]
    rows = manifest(json.loads((HERE / "primes.json").read_text()))
    for bad in ([], rows[1:], [rows[1], *rows[1:]], [[229, 1], *rows[1:]],
                [[223, 0], *rows[1:]], [[223, True], *rows[1:]]):
        try:
            manifest(bad)
        except ValueError:
            continue
        raise ValueError("accepted a damaged prime manifest")

    p, count = rows[0]
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        enum, check, data = tmp / "list", tmp / "check", tmp / "covers"
        for exe, src in ((enum, HERE.parent / "tight-six-speeds" / "modular.cpp"),
                         (check, HERE / "check-fields.cpp")):
            subprocess.run(["c++", "-std=c++20", "-O2", str(src), "-o", str(exe)], check=True)
        four = json.loads((HERE / "covers.json").read_text())["four"]
        covers = [driver["triangle_cover"]()[2], *four]
        data.write_text(driver["serial"]([[len(s), *driver["flatten"](s)] for s in covers]))
        raw = subprocess.check_output([enum, "--list-sixths"], input=str(p), text=True)
        command = [check, str(p), data, str(count)]
        if subprocess.check_output(command, input=raw, text=True) != "1 0 0 0\n":
            raise ValueError("unexpected flags at the first prime")

        first, second, rest = raw.split("\n", 2)
        tests = ["", " \n", raw[:-10], first + "\n" + rest, raw + first + "\n",
                 raw + "garbage", first + "\n" + first + "\n" + rest,
                 second + "\n" + first + "\n" + rest]
        for replacement in ("1 2 3\n4 5 6", "1+2 3 4 5 6", "0 2 3 4 5 6",
                            "1 2 3 4 5 112", "1 2 3 4 5 6 7", "1 2 3 4 5 5"):
            tests.append(replacement + "\n" + second + "\n" + rest)
        for damaged in tests:
            result = subprocess.run(command, input=damaged, text=True, capture_output=True)
            if result.returncode != 2 or result.stdout:
                raise ValueError("damaged stream did not fail cleanly")
    print(f"Validated {count} rows at {p}. Rejected 6 damaged manifests and {len(tests)} streams.")


if __name__ == "__main__":
    main()
