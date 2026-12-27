# dense-birds

A starling murmuration over a dusk lagoon, drawn in the style of a natural-history engraving. Watch the flock from shore, take a peregrine through it, or ask the birds to trace a rotating tesseract.

![A peregrine in front of a murmuration of 500,000 starlings during the reveal tour](docs/screenshots/murmuration.png)

**v0.1.3** ships the full C11 game, its SDL3/OpenGL renderer, and the compiled **libdense v0.4.8-rc** SDK. One simulation drives the desktop game, the WebGL 2 build, and a headless replay tool.

## Build and fly

```sh
sudo apt install build-essential pkg-config libsdl3-dev libfreetype-dev libjpeg-dev
./build.sh
./build/dense_birds --start flock --birds 100000
```

Run `./build/dense_birds` to open the title screen. The bundled SDKs cover Windows x64 (UCRT), Linux x86-64 and ARM64, and wasm32. On Windows, extract the player ZIP and double-click `dense_birds.exe`. The Windows CI workflow builds and tests that portable package. Dependencies, alternative SDL installs, and browser builds are covered in the [build guide](docs/build.md).

| In flight | Default control |
| --- | --- |
| Orbit and zoom | Drag with the right mouse button and turn the wheel |
| Fly a peregrine | Press `4`, aim with the mouse, hold Space to stoop |
| Follow a falcon or take a camera tour | Press `G` to follow, or `1`, `2`, `3` for Skim, Dive, Reveal |
| Direct the flock | From orbit, press Enter, type `sponge+hypercube` or `clash 3`, then press Enter again |
| Release the formation | Backspace |
| Inspect the simulation | `F3` for tick cost and query counters, `F4` for the observer rings |

See the [controls and commands](docs/controls.md) for the free camera, gamepad bindings, recording, and settings.

| A Menger sponge inside a rotating tesseract | Flying behind a peregrine |
| --- | --- |
| ![125,000 starlings flying a nested formation](docs/screenshots/nested-formation.png) | ![Chase camera behind a peregrine approaching the flock](docs/screenshots/peregrine.png) |

## How the flock runs

The simulation advances at 20 Hz. Nearby birds steer from individual neighbours. Distant birds sample a shared field of density and velocity and renew their flight plans less often. A plan stores position, velocity, acceleration, and duration. Between updates the renderer evaluates that plan at display time. Press F3 to see the population of each ring, how many birds were re-planned, and how many plan records reached the renderer.

| Open a flock | Inspect a tick |
| --- | --- |
| ![Title screen with a peregrine field plate](docs/screenshots/title.png) | ![Live metrics over a flock of one million starlings](docs/screenshots/metrics.png) |

The metrics screenshot uses Mesa software rendering. The FPS counter measures displayed frames, and F3 measures the simulation tick.

## Density controls

```sh
./build/dense_birds --start flock --birds 1000000 --no-collisions --metrics
```

| Setting | Default | Effect |
| --- | --- | --- |
| KDS tick interval | 1,000 ms | Each bird's spatial index and observer membership refresh every 20 flight steps. A million-bird flock refreshes three or four of 61 groups each step. Set the interval in New Flock or pass `--kds-tick-ms 1000`. |
| KDS certificate threshold | 24 m | Renews a bird's spatial certificate when its predicted horizontal deviation exceeds this distance. Pass `--kds-threshold 24` or adjust it in Settings > Simulation. |
| Collisions | On | Switch off in Settings > Simulation or pass `--no-collisions` to let charging squadrons pass through each other and falcons fly through birds. Flocking and formation steering stay active. |
| Neighbour and collision queries | Auto | `--queries cpu` uses exact CPU queries. `--queries gpu` requests OpenGL compute. `--queries grid` uses bounded near-neighbour searches. F3 shows the active backend. |

The same switches work with `dense_birds_bench`. Existing saved settings keep their selected threshold. `--defaults` opens the player with the release defaults for one session.

## Build another game from this template

```sh
make example
make test
make fixtures
```

The [smallest host](examples/step_flock.c) advances 4,000 birds and consumes their update packets in about fifty lines. It needs SDL3 and the bundled SDK and runs without a window. The same packet interface feeds the full renderer.

| Task | Start here |
| --- | --- |
| Understand a tick, worker ownership, and GPU data flow | [Implementation guide](docs/implementation.md) |
| Replace flocking, add a command, or change the render record | [Template guide](AGENTS.md) |
| Reproduce a swarm, formation, collision, or screenshot | [Fixtures](fixtures/README.md) |
| Inspect SDK origins, versions, architectures, and hashes | [Bundled SDK](third_party/libdense/README.md) |
| Find component licenses and credits | [Notices](NOTICE.md) |
