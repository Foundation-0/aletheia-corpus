# Limitations, Threats to Validity, and Real-vs-Metaphor Boundary

## 1. Real-vs-Metaphor Boundary

`dimension-omega-singularity` uses neuroscience, artificial-life, consciousness-theory, and quantum-mechanics terminology (`creature`, `consciousness`, `super-intelligence`, `quantum neural manifold`, `connectome`, `ATP`, `MPS`, `RV32I`) strictly as labels for classical JavaScript/WebGL2 mathematical operators and interactive visual controls.

- **No Consciousness, Sentience, or Biological Life:** Nothing in this repository is sentient, conscious, alive, or an artificial general intelligence. References to Butlin et al. (2023) indicators or theories of consciousness (`RPT`, `GWT`, `HOT`, `AST`, `IIT`, `PP`) are purely illustrative computational proxies inside a browser toy/research visualization.
- **No Physical Quantum Hardware or Speedup:** All tensor/MPS/QRNG routines execute classically in JavaScript `Float64Array`/`Float32Array` arithmetic on the user's CPU/GPU.
- **Not Peer-Reviewed:** The three `*_REPORT.md` catalog documents are unreviewed AI-assisted technical design catalogs, not peer-reviewed scientific publications.

## 2. Verification & Runtime Limitations

- **Headless CI Scope:** Automated CI (`scripts/verify.mjs`) validates inline JavaScript syntax (`vm.Script`), HTML structural tags, mirror parity, version synchronization, and absence of local path leaks. It does **not** execute WebGL2 shaders, WebAudio output, or measure real browser FPS.
- **External CDN Dependency:** `index.html` and `quantum_neural_manifold_3d.html` load Tailwind CSS from `https://www.gstatic.com/antigravity/web/dev/tailwindcss.min.js`, and `studio.html` loads `https://cdn.tailwindcss.com`. Offline browsers without CDN access will lose utility-class styling (though WebGL2 canvas code remains local).
- **No Formal License Committed Yet:** No `LICENSE` file currently exists in the repository; licensing remains an explicit owner decision (`repo.yaml` item `A06`).
- **Floating-Point Browser Portability:** WebGL2 shader precision (`highp`/`mediump`) and frame pacing depend on host browser, GPU driver, and display refresh rate.
