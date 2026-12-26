# litorch-ide

Qt 6 OOP GUI toolkit, Matplotlib-style 2D/3D plotting, self-hosted LiTorch IDE, and remote GPU session monitor packages for LiTorch.

Part of the [LiTorch](https://github.com/ylecun/litorch) package ecosystem.

## Install via `lipip`

```bash
# Install the entire litorch-ide bundle (with Qt 6 system dependencies):
./lipip install gh:ylecun/litorch-ide --sys-deps

# Or install any single package:
./lipip install gui --sys-deps
./lipip install plot --sys-deps
./lipip install ide --sys-deps
./lipip install remote_session
```

## Included Packages (4)

| Package | Description | Install |
| :--- | :--- | :--- |
| [`gui`](packages/gui/README.md) | Qt 6 OOP GUI toolkit (`Window`, `Canvas`, `PlotCanvas`, `Timer`, widgets & layouts) with non-blocking Live REPL event multiplexing | `./lipip install gui --sys-deps` |
| [`plot`](packages/plot/README.md) | Matplotlib-style 2D/3D plotting (`Figure`/`Axes`, line, scatter, bar, hist, imshow, contour, quiver, 3D surface) with interactive Qt 6, PNG/JPG & pure vector SVG backends | `./lipip install plot --sys-deps` |
| [`ide`](packages/ide/README.md) | Self-hosted LiTorch Qt 6 IDE with Emacs/Standard/Vim editing modes, live REPL, Preferences, multi-language Translator & Inspector | `./lipip install ide --sys-deps` |
| [`remote_session`](packages/remote_session/README.md) | Launch and control remote LiTorch GPU/SSH/Slurm training & simulation sessions from a local REPL with live Qt 6 metric curves, streamed frames & parameter controls | `./lipip install remote_session` |

## Running Tests

After installing into LiTorch (`./lipip install gh:ylecun/litorch-ide --sys-deps`), run any test script with:

```bash
QT_QPA_PLATFORM=offscreen ./litorch tests/test_<pkg>.scm
```

## License

Apache License 2.0 — see [LICENSE](LICENSE).
