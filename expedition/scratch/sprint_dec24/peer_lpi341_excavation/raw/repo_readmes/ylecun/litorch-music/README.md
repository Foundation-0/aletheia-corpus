# litorch-music

Real-time audio/MIDI streaming, MIDI tracker sequencing, polyphonic Minimoog/VCS3 analog synthesis, differentiable Eurorack modular synthesis & Qt 6 Studio, causal neural audio synthesis, and Transformer-based bebop/hardbop jazz modeling packages for LiTorch.

Part of the [LiTorch](https://github.com/ylecun/litorch) package ecosystem.

## Install via `lipip`

```bash
# Install the entire litorch-music bundle (with native ALSA/Qt system dependencies):
./lipip install gh:ylecun/litorch-music --sys-deps

# Or install any single package:
./lipip install music --sys-deps
./lipip install modular --sys-deps
./lipip install midi_tracker
```

## Included Packages (8)

| Package | Description | Install |
| :--- | :--- | :--- |
| [`music`](packages/music/README.md) | Real-time PipeWire/ALSA (Linux) & CoreAudio/CoreMIDI (macOS) audio streaming, virtual MIDI ports, music theory utilities, and `PolySynth` | `./lipip install music --sys-deps` |
| [`midi_tracker`](packages/midi_tracker/README.md) | Full-featured MIDI Tracker library: pattern editing, classic tracker effects, sub-tick sequencer, Standard MIDI File (`.mid`) I/O, and multi-timbral `TrackerSynth` | `./lipip install midi_tracker` |
| [`analog_synth`](packages/analog_synth/README.md) | Polyphonic Minimoog Model D / EMS VCS3 analog synthesizer with C++17 PolyBLEP oscillators, 4-pole ladder filter, 5×5 pin matrix, spring reverb & live MIDI | `./lipip install analog_synth --sys-deps` |
| [`modular`](packages/modular/README.md) | Differentiable Eurorack modular synthesizer (24+ audio/CV modules with custom C++17 reverse-mode BPTT kernels for gradient sound matching) | `./lipip install modular --sys-deps` |
| [`eurorack_gui`](packages/eurorack_gui/README.md) | Interactive Qt 6 Eurorack Studio GUI with live module skiff, custom faceplates, VCS3/MatrixBrute pin matrix, CRT scope & gradient sound matching | `./lipip install eurorack_gui --sys-deps` |
| [`neural_synth`](packages/neural_synth/README.md) | Differentiable causal à trous ConvNet neural audio synthesizer conditioned on pitch/phase harmonics, timbre vectors, breath & onset encodings | `./lipip install neural_synth --sys-deps` |
| [`jazz_composer`](packages/jazz_composer/README.md) | Bebop & hardbop 3-track piano-roll Transformer jazz composer with 8 built-in standards, Demucs/MIDI dataset tools & `NeuralSynth` rendering | `./lipip install jazz_composer --sys-deps` |
| [`jazz_chords`](packages/jazz_chords/README.md) | Jazz Chord Progressions Corpus (2,614 standards) dataset loader & Causal Transformer chord predictor bridging into `jazz_composer` | `./lipip install jazz_chords --sys-deps` |

## Running Tests

After installing into LiTorch (`./lipip install gh:ylecun/litorch-music --sys-deps`), run any test script with:

```bash
./litorch tests/test_<pkg>.scm
```

## License

Apache License 2.0 — see [LICENSE](LICENSE).
