# microwsp

A tiny binary format (`.wsp`), runtime, and linker for small neural networks.

Instead of training a huge model on GPUs, you write a small network by hand in Python. You pack its weights into one `.wsp` file (usually 1 to 20 KB). Then you run that exact same file in Python or JavaScript on any CPU, completely offline.

Why pack rules into a `.wsp` file instead of plain Python or JS? You ship one tiny data-only file with zero executable code inside. It gives the exact same scores in Python, Node.js, and browsers in under a millisecond, and you can merge separate models into a single pass.

Python only needs `numpy`. JavaScript (`microwsp/engine.mjs`) needs zero packages and runs in both Node.js (`18.17+`) and modern browsers.

## Try it in 30 seconds

```bash
git clone https://github.com/brianbell-x/microwsp.git
cd microwsp
pip install numpy
python examples/hello_link.py
python -m unittest discover -s tests -v
```

`examples/hello_link.py` builds two tiny models in a temp folder, links them into one `.wsp` file, and runs them in both Python and Node.js:

```text
1. Built and linked .wsp files:
   alert_scan.wsp    2236 bytes (2.18 KiB)
   repeat_watch.wsp  2158 bytes (2.11 KiB)
   combined.wsp      2608 bytes (2.55 KiB)

2. Per-line scores from combined.wsp:
   L1  alert=0.047  repeat=0.002  | db_west: started health check
   L2  alert=0.047  repeat=0.002  | # error: this comment line should be ignored
   L3  alert=0.047  repeat=0.119  | db_west: retrying connection
   L4  alert=0.953  repeat=0.002  | worker_1: out of memory on shard 4
   L5  alert=0.047  repeat=0.881  | db_west: connection timed out again
   L6  alert=1.000  repeat=0.002  | cache_2: fatal disk full on /var/data
   L7  alert=0.047  repeat=0.119  | worker_1: healthy

3. Standalone vs linked max diff (Python): 0.000000
4. Python vs Node.js max diff (combined):  5.96e-08
```

Here's what just happened:

- **Model 1 (`alerts`)** flagged `L4` ("out of memory") and `L6` ("fatal" + "disk full"). It ignored `L2` because everything after `#` got masked out.
- **Model 2 (`repeats`)** counted the first word on each line. It flagged `L5` because `db_west` showed up a third time.
- **The linker** merged both into `combined.wsp` (2.55 KiB). Both ran in one pass with `0.000000` difference from running alone, and Python matched Node.js to `5.96e-08`.

## How it works (0 to 100)

A `.wsp` file only holds packed weights and a short JSON block list. There's no regex engine, no AST parser, and no executable code hidden inside a model.

### 1. Text becomes a flat grid of bytes

Every line turns into a row of UTF-8 byte numbers (0 to 255). Tabs expand to spaces, short lines pad with `0`, and long lines get cut off at `grid_cols` (default `128`). That 2D grid is the only input the model ever sees.

### 2. Weights pack 5 into a single byte

Most weights only use three values: `-1`, `0`, or `+1`. One three-way value is called a **trit** (like a bit, except 3 choices instead of 2).

Five trits only have `3^5 = 243` combinations, so 5 fit inside one normal byte. Each output column can also have a float multiplier so weights aren't stuck at `-1`, `0`, and `1`. Then the whole file gets zipped. That's why a model often fits in a few kilobytes.

### 3. Every line gets scratch columns

When a model runs on `L` lines, it creates a zero-filled float32 table of shape `(L, num_regs)`. Think of `num_regs` as **working columns** (or **registers**) attached to every line. Each block reads some columns, does fixed math, and writes to other columns.

### 4. The 4 building blocks

Every `.wsp` model is a short list of these 4 blocks (full math lives in [SPEC.md](SPEC.md)):

1. **`byte_conv_prefix` (read along each line):** Scans raw characters left to right. It spots short byte patterns (like `+=` or `//`) and tracks simple line state (like "inside quotes" or "after `#`"). It can pass a per-character mask to later blocks and boil each line down to numbers.
2. **`sparse_assoc` (fast lookup memory):** Hashes words or byte chunks into 32-bit numbers and checks a small sorted lookup table. It can also hash a word into a numeric bucket ID so later blocks track names without strings. It also supports compact similarity fingerprints and small gated layers on working columns.
3. **`looped_state` (walk lines and remember things):** Steps down (or up) through the lines while keeping running memory. It can also hold numbered memory buckets called **slots**. That's how `repeat_watch.wsp` counts how many times each word has shown up so far.
4. **`banded_attn_readout` (compare nearby lines and score):** Lets each line look at a small window of lines above and below it. Cost stays linear in file length. Then it turns working columns into per-line probabilities (`line_probs`) and whole-file scores (`scores`).

### 5. The linker merges separate models into one file

Built two models separately? Combine them with one command:

```bash
python -m microwsp link demo_models/alert_scan.wsp demo_models/repeat_watch.wsp -o demo_models/combined.wsp
```

The linker gives each model its own slice of working columns. It prefixes all internal names so nothing collides, even when linking already-linked bundles. Both models share the byte grid, run in one pass, and never change each other's outputs (`0.000000` difference).

## CLI commands

First save the starter `.wsp` files to `demo_models/` (`*.wsp` is already in `.gitignore`, so your repo stays clean):

```bash
python examples/hello_link.py --out demo_models
```

Now run any command with `python -m microwsp` (or install the shorter `microwsp` command via `pip install -e .`):

```bash
# See what's inside a .wsp file without running it
python -m microwsp inspect demo_models/combined.wsp

# Run on inline text, a file, or stdin
python -m microwsp run demo_models/combined.wsp --text "worker: out of memory" --json

# Link 2 or more .wsp files into one flat file
python -m microwsp link demo_models/alert_scan.wsp demo_models/repeat_watch.wsp -o demo_models/relinked.wsp

# Check that Python and Node.js match on the same .wsp file
python -m microwsp parity demo_models/combined.wsp
```

Run the JavaScript runtime directly in Node.js (`18.17+`):

```bash
node microwsp/engine.mjs demo_models/combined.wsp --inspect
node microwsp/engine.mjs demo_models/combined.wsp --bench 50 README.md
```

## Quick API snippets

### Build a tiny `.wsp` model in Python

```python
import numpy as np
import microwsp as mw

lut = mw.make_lut("abcdefghijklmnopqrstuvwxyz", case_fold=True)
table = mw.build_sparse_table(
    {mw.hash_token("todo", lut): {0: 10}, mw.hash_token("fixme", lut): {0: 10}},
    out_dim=1,
    scale=0.1,
)
manifest = {
    "module_name": "notes",
    "num_regs": 1,
    "blocks": [
        {"id": "tok", "type": "sparse_assoc", "mode": "token_hash", "lut": "lut", "table": "tbl", "reduce": "clamp01", "out_offset": 0, "out_dim": 1},
        {"id": "ro", "type": "banded_attn_readout", "in_offset": 0, "in_dim": 1, "line_w": "w", "line_b": "b", "head_names": ["todo"]},
    ],
}
tensors = {
    "trits": {"w": (np.array([[1]], dtype=np.int8), np.array([6.0], dtype=np.float32))},
    "vecs": {"b": np.array([-3.0], dtype=np.float32)},
    "luts": {"lut": lut},
    "sparse_tables": {"tbl": table},
}
mw.save(manifest, tensors, "demo_models/todo.wsp")
print(mw.run(mw.load("demo_models/todo.wsp"), "clean line\nTODO: fix timeout\n")["line_probs"]["todo"])
```

### Run an existing `.wsp` file in Python

```python
import microwsp as mw

mod = mw.load("demo_models/combined.wsp")
res = mw.run(mod, "worker_1: out of memory on shard 4\n")
print(res["scores"])
print(res["line_probs"]["alerts.alert"])
```

### Run in Node.js or a browser (zero npm install, zero bundler)

```js
import { loadWsp, run } from "./microwsp/engine.mjs";

// Pass a file path in Node.js, or a URL in a browser.
const mod = await loadWsp("./demo_models/combined.wsp");
const res = run(mod, "worker_1: out of memory on shard 4\n");
console.log(res.scores);
console.log(res.line_probs["alerts.alert"]);
```

Already have raw bytes (`ArrayBuffer` or `Uint8Array`)? Call `const mod = await unpackWsp(bytes)`.

## What it doesn't do

- **Not an LLM.** Hand-compiled weights don't understand open-world meaning, intent, or novel phrasing. If a task needs general language understanding, use an LLM.
- **Lookup tables only know what you put in them.** `sparse_assoc` matches exact hashes of normalized tokens or byte chunks. Typos and unlisted synonyms won't fire unless you add them.
- **Fixed line width.** Bytes past `grid_cols` (default `128`) get dropped on each line. That works great for logs, code, and structured text, not giant single-line minified blobs (unless you raise `grid_cols`).
- **Linked models don't talk to each other.** `microwsp link` keeps models isolated on purpose so they can't break each other. If Model B needs Model A's features, wire their working columns explicitly in one model.
- **No training loop included.** `microwsp` is the file format, runtime, and linker. You compile weights in Python (or export ternary weights from your own script).

## Repo layout

```text
microwsp/
  __init__.py      Public Python API (load, save, run, link, inspect, hash/table helpers)
  runtime.py       Byte-grid encoder, 5-trit pack/unpack, and the 4 building blocks
  linker.py        Neural linker (separate working columns + prefixed names)
  cli.py           CLI commands (inspect, run, link, parity)
  __main__.py      `python -m microwsp` entrypoint
  engine.mjs       Zero-dependency JS runtime for Node.js (18.17+) and browsers
examples/
  hello_link.py    Starter script: build 2 tiny models, link them, run in Python + Node
tests/
  test_microwsp.py Fast stdlib unittest suite (packing, no-regex/AST checks, parity, linker, CLI)
SPEC.md            Exact binary format and math specification (for porting to Rust/Go/C)
CONTRIBUTING.md    How to fork, run tests, and build your first .wsp model
```

## Further reading

- [SPEC.md](SPEC.md): exact binary layout, hash constants, and block math (everything needed to build a matching runtime in Rust, Go, C, or Zig).
- [CONTRIBUTING.md](CONTRIBUTING.md): local setup, test commands, and rules for changes.

## License

MIT. See [LICENSE](LICENSE).
