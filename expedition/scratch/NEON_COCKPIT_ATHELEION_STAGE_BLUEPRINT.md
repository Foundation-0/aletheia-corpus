# Neon Cockpit × Aletheion Bare-Metal Native Visual Stage Blueprint

- **Author Role:** `neon-cockpit-arch` (Dual-Screen Touch Cockpit + Bare-Metal Live Visual Stage + Voice + Aletheion Weaver)
- **Native Prototype Location:** `$HOME/Projects/expedition/cockpit-native/` (single compiled ELF binary `build/cockpit-stage`, `436 KB`, zero Chromium, zero HTTP/WebSocket/SSE)
- **Target Host (Live-Verified):** ASUS ZenBook Pro Duo UX582HS — Intel Core i9-11900H (16 threads), `31 GiB` RAM, discrete NVIDIA RTX 3080 Laptop GPU (`8192 MiB`, Ring-0 isolated at `2 MiB` desktop VRAM), Omarchy `4.5.0-3`, Hyprland `0.56.2`
- **Verification Status:** `qmake6` + `make` PASS (`0` compiler warnings), Qt Test offscreen suite **9/9 PASS** (`0` QML warnings enforced via `QTest::failOnWarning`), live POSIX `mmap` + `AF_UNIX` doorbell benchmark **`p50 = 5.63 µs` / `p99 = 14.73 µs`** (1,000 iterations of exact $V_{120}$ raw `float32` + 256-bit ARX sponge digest), `3x -I` Python zero-HTTP client PASS, **0 raw home-path leaks**, **0 edits to `~/.config/hypr/*`**.

---

## 1. First-Principles Architectural Verdict: Why Bare-Metal Native Wayland Crushes Browser/HTTP

Running an interactive 3D/touch scientific cockpit inside Chromium + HTTP + WebSocket/SSE on a dual-4K laptop already running Lean 4 builds, multi-CLI swarms, and thermal guarding (`CPU 93°C`, `20/31 GiB` RAM active) imposes a severe, unnecessary tax (`450–900 MiB` RSS across renderer/GPU/browser processes, multi-millisecond JSON/HTTP serialization overhead, WebGL driver indirection, and aggressive laptop fan noise).

Following Omarchy's native app architecture (`C++17` + `Qt Quick 6` + `qmake6` + `OpenGL 4.6 Core` on Intel Iris Xe Mesa) and Spliceware's zero-copy cellular arena philosophy yields a single native Wayland binary with two live-scriptable GPU/UI channels driven entirely through POSIX `mmap` shared memory and an `AF_UNIX` `SOCK_DGRAM` doorbell:

| Metric | Browser / HTTP / SSE Stack (Aborted) | Native Bare-Metal `cockpit-stage` (Built & Measured) |
|---|---|---|
| **Binary / Runtime Footprint** | Chromium + Python HTTP server (`~450–900 MiB` RSS) | Single `436 KB` ELF binary (`25.3–32.0 MiB` headless CLI RSS; shared `libQt6*.so` pages with `aletheia-deck` & `quickshell` on Wayland GUI) |
| **IPC Transport** | TCP loopback HTTP + JSON + SSE (`~1–10 ms`) | Zero-copy POSIX `mmap` (`1.66 MiB` arena) + 16-byte `AF_UNIX` `SOCK_DGRAM` doorbell (**`5.63 µs` p50 / `14.73 µs` p99** measured live!) |
| **GPU Execution** | Browser compositor → ANGLE/WebGL → Mesa | Native `QQuickFramebufferObject` → Intel Iris Xe Mesa OpenGL 4.6 Core (`VSync = 1`, **RTX 3080 stays at `2 MiB / 8192 MiB`**!) |
| **Touch & Stylus Input** | DOM pointer events over Chromium IPC | Native Wayland `libinput` `DragHandler`/`PinchHandler` directly bound to ELAN I2C touch & stylus controllers |
| **Hyprland Mode Flip** | Subprocess shell forks (`hyprctl`) | Direct POSIX `AF_UNIX` `.socket.sock` client (`<100 µs`, zero forks, zero edits to `~/.config/hypr/*`) |

> **Honest RSS Scope Note & Future Tier-0 Micro-Stage Path:** The compiled `cockpit-stage` binary measures `25.3 MiB` RSS in `benchmark-ipc` and `32.0 MiB` RSS in `status` (including the `1.66 MiB` mmap arena, direct Hyprland socket, Superwhisper check, and full Wave-33 disk receipt scan). Loading the full `Qt Quick 6` + `Material` QML runtime plus live offscreen software backing store in `cockpit-stage_tests` peaks at `126.5 MiB` total virtual-mapped RSS (mostly read-only shared `libQt6*.so` + `libmesa` pages shared across Omarchy's `quickshell` and `aletheia-deck`). If an ultra-lean `<15 MiB` pure-canvas viewer without QML widgets is ever needed on battery, the exact same `CockpitArena` `mmap` ABI (`src/shm_arena.h`) can be attached directly by a ~300-line raw `libwayland-client + EGL + OpenGL 4.6` consumer with zero producer changes.

---

## 2. Live-Verified Dual-Screen Hardware & Input Topology

Inspected live via `hyprctl monitors all -j`, `hyprctl devices -j`, `/sys/class/drm`, `aletheion-display status`, `wpctl status`, and `nvidia-smi`:

| Subsystem | Live Detected Identifier | Geometry / Specs | Current Live State |
|---|---|---|---|
| **Upper Primary Display** | **`eDP-1`** (`Samsung Display Corp. 0x415F`) | `3840x2160@60Hz` OLED, `340×190 mm`, `scale=2` → **`1920×1080` logical @ `0x0`** | `active` (`disabled=false`, EDID single-mode — **never disable or down-res**) |
| **Lower ScreenPad Plus** | **`DP-3`** (`BOE 0x085F`) | `3840x1100@60.02Hz` matte IPS (also `1920x550@60Hz` half-res), `340×100 mm`, `scale=2` → **`1920×550` logical @ `0x1080`** | `disabled=true` (`manual_override="pin-off"` via `aletheion-therm-display-guard.service`) |
| **Upper Touch & Stylus** | `elan9008:00-04f3:2c56`, `elan9008:00-04f3:2c56-stylus` | Bound to `eDP-1` in `~/.config/hypr/monitors.lua` | Active native `libinput` |
| **Lower Touch & Stylus** | `elan9009:00-04f3:2c23`, `elan9009:00-04f3:2c23-stylus` | Bound to `DP-3` in `~/.config/hypr/monitors.lua` | Active native `libinput` |
| **Backlights** | `intel_backlight` (`0..528`, writable), `asus_screenpad` (`0..255`, writable) | Managed via `brightnessctl` + `aletheion-display` (`20%` primary safety floor) | `eDP-1: 5%`, `DP-3: 0%` |
| **GPUs & Ring-0 Isolation** | Intel iGPU (`card2`, drives `eDP-1` + `DP-3`) + **NVIDIA RTX 3080 Laptop (`8192 MiB`)** | RTX 3080 reserved exclusively for CUDA / `mlos gpu-lease` | RTX 3080 **`2 MiB / 8192 MiB`**, `59°C`, `13.36 W`; CPU pkg `93°C` |
| **Compositor & Theme** | **Omarchy `4.5.0-3`**, **Hyprland `0.56.2`** | Active theme: *Warp Speed* (`accent=#69d2ff`, `background=#081527`); UNIX sockets at `$XDG_RUNTIME_DIR/hypr/$HYPRLAND_INSTANCE_SIGNATURE/.socket{,2}.sock` | Running live |

---

## 3. "Atheleion" Audit Findings & Unified Four-Plane Weave Architecture

### 3.1 Exact Search Report Across `$HOME/Projects`, `$HOME/.config`, `$HOME/.local`, and GitHub Orgs

- **Literal string `"atheleion"` (`th` before `l`):** **`0` matches** across `$HOME/Projects`, `$HOME/.config`, `$HOME/.local`, and global GitHub repository search (`gh search repos "atheleion"`).
- **Resolved Canonical Project — `aletheion` (`Foundation-0/aletheion`):** Public GitHub repository *"Aletheia Research Exoskeleton: Omarchy + ml-os Zenbook Pro Duo (RTX 3080 / 32 GiB) bootstrap, zero-loss SQLite/swarm migration, and continual-toroid ScreenPad HUD"*.
- **Already Live & Deployed Locally on This Machine:**
  1. **Source & Publish Trees:**
     - `$HOME/Projects/expedition/publish/aletheia-shell-s52-display-guard/` (complete UX582HS display/thermal guard, `apps/aletheia-deck/` C++/Qt6 touchscreen swarm deck, `omarchy-plugins/aletheia.screen-sleep/`, `antigravity-plugins/aletheia-deck-bridge/` hooks)
     - `$HOME/Projects/expedition/publish/aletheion-hyperspheric-exoskeleton/` & `publish/aletheion-issue16-path-guards/`
     - `$HOME/Projects/expedition/track-s52-aletheion-silicon-kernel-foundry/`, `track-s58-aletheion-live-llm-engine/`, `track-s148-aletheion-hyperspheric-exoskeleton/`
  2. **Live Installed Binaries, Services & Hyprland Hooks:**
     - `$HOME/.local/bin/aletheion-display` (UX582HS Mode/Backlight/Sleep controller, bound to `XF86Launch6/7/1`, `XF86DisplayToggle`, `Super+Alt+P`, `Super+Alt+Shift+P`, `Super+Alt+O` in `~/.config/hypr/bindings.lua`)
     - `$HOME/.local/bin/aletheion-therm-display-guard` (active systemd user service `aletheion-therm-display-guard.service`, hysteretic thermal-display governor, state handshake at `$XDG_STATE_HOME/aletheion/display_guard.json`)
     - `$HOME/.local/bin/aletheia-deck` (compiled C++/Qt6 3-pane swarm deck pinned to `DP-3` workspace `19` via `~/.config/hypr/hyprland.lua`)
     - `$HOME/.local/state/aletheia-deck/swarm_feed.json` (live feed maintained by `aletheia-deck-bridge` `PostToolUse`/`PreInvocation` hooks)
     - `$HOME/.config/omarchy/plugins/aletheia.screen-sleep/` (Omarchy Quickshell bar widget)
  3. **Related Organization Voice/Hub Repos Located via `gh repo list`:**
     - `Moissanite-Labs/synbios` & `Moissanite-Labs/spliceware` (fluid CAS/cellular collaboration substrate; local MVP running at `$HOME/Projects/expedition/synbios-hub/`)
     - `[REDACTED_SECRET:private_org_ref]/protean-voice-studio` (local TTS sidecar client for `VoiceStudio` on `127.0.0.1:3900`)

### 3.2 Four-Plane Native Weave Diagram

```mermaid
flowchart LR
    subgraph P1["Plane 1: Aletheion Hardware & Thermal Guard"]
        AD["aletheion-display & therm-display-guard.service"]
        DG["$XDG_STATE_HOME/aletheion/display_guard.json"]
        HYPR["Hyprland AF_UNIX .socket.sock (eDP-1 + DP-3)"]
        AD <--> DG
        AD --> HYPR
    end

    subgraph P2["Plane 2: Bare-Metal cockpit-stage (436 KB ELF)"]
        MMAP["POSIX mmap Arena (1.66 MiB, Double-Buffered float32 + GLSL + QML)"]
        DB["AF_UNIX SOCK_DGRAM Doorbell (<15 us)"]
        GL["Channel A: OpenGL 4.6 QQuickFramebufferObject (Intel Iris Xe)"]
        QML["Channel B: Declarative QML Hot-Swap + Wave-33 Hub"]
        RING["Lock-Free SPSC Touch Telemetry Ring (256 x 128 B)"]
        MMAP --> GL
        MMAP --> QML
        DB --> GL
        DB --> QML
        GL --> RING
        QML --> RING
    end

    subgraph P3["Plane 3: Aletheia Deck & Synbios / Spliceware"]
        DECK["aletheia-deck (C++/Qt6, DP-3 ws 19)"]
        FEED["$XDG_STATE_HOME/aletheia-deck/swarm_feed.json"]
        REC["Wave-33 Disk Receipts (track-s243..s250 + AUDIT-S24*)"]
        SYN["Synbios Telemetry Log ($XDG_STATE_HOME/aletheion-cockpit/synbios_telemetry.ndjson)"]
        RING --> SYN
        FEED --> QML
        REC --> QML
    end

    subgraph P4["Plane 4: Superwhisper + Local Audio/TTS Loop"]
        SW["superwhisper.service (Ctrl+Alt+Space, READY)"]
        AUDIO["Local TTS (espeak-ng / piper / VoiceStudio :3900) + PipeWire"]
        SW --> QML
        QML --> AUDIO
    end

    HYPR <--> P2
    P2 --> DG
```

---

## 4. Zero-Copy POSIX `mmap` Arena & `AF_UNIX` Doorbell Binary ABI

Defined canonically in `$HOME/Projects/expedition/cockpit-native/src/shm_arena.h`:

- **Arena Path:** `$XDG_RUNTIME_DIR/aletheion-cockpit/stage_arena.shm` (`tmpfs`, `0600` perms, `O_NOFOLLOW`, `sizeof(CockpitArena) = 1,740,800` bytes = `1.66 MiB`).
- **Doorbell Path:** `$XDG_RUNTIME_DIR/aletheion-cockpit/doorbell.sock` (`AF_UNIX`, `SOCK_DGRAM`, `SOCK_NONBLOCK`, `0600` perms), integrated directly into Qt's `epoll` loop via `QSocketNotifier`.
- **Binary Layout (Spliceware-aligned fixed-stride, zero parsing):**
  1. **Header (`4096 B` aligned):** `magic = 0x414C5448434B5054` (`"ALTHCKPT"`), `version = 1`, `active_geom_slot` (`0` or `1`), atomic `seqlock` (even = stable, odd = writer active), monotonic `generation`, `shader_gen`, `qml_gen`, `updated_ns`, `scene_id`, `layout_mode`, `steklov_n`, `polytope_index`, 4D/3D camera uniforms (`rot_xw`, `rot_yw`, `rot_zw`, `yaw`, `pitch`, `zoom`, `kahler_gamma`, `auto_orbit`), **Spliceware 256-bit ARX sponge `content_hash[32]`**, and fixed title/subtitle/callout/narration strings.
  2. **Hot-Reload GLSL Slot:** `vert_shader[32768]` + `frag_shader[32768]`.
  3. **Hot-Swap QML Fragment Slot:** `qml_source[65536]`.
  4. **SPSC Lock-Free Touch Telemetry Ring:** `256 × 128 B` `TelemetryEvent` structs (`timestamp_ns`, `kind`, `seq`, `f0..f3`, `label[32]`, `detail[64]`), drained atomically to `$XDG_STATE_HOME/aletheion-cockpit/synbios_telemetry.ndjson`.
  5. **Double-Buffered Raw GPU Geometry (`geom[2]`):** Each slot stores up to `16,384 × Vertex4D` (`32 B` tightly packed: `x, y, z, w, r, g, b, size`) + `65,536 × uint32_t` edge indices. Writers populate the inactive back slot `1 - active_geom_slot`, compute the 256-bit ARX digest, flip `active_geom_slot` under `seqlock`, and tap the 16-byte `DoorbellPacket { magic=0x4442454C, flags, generation }`.
- **Live Measured IPC Benchmark (`./build/cockpit-stage benchmark-ipc --iters 1000`):**
  - Payload: full $V_{120}$ raw `float32` (`121` vertices, `724` edges = `1448` `uint32` indices) + 256-bit ARX hash + seqlock swap + 16-byte `AF_UNIX` doorbell round-trip + reader verification:
  - **`min = 5.27 µs` | `p50 = 5.63 µs` | `p99 = 14.73 µs` | `RSS = 25.3 MiB`** (`100%` sub-100 µs!).

---

## 5. Dual Live-Scriptable GPU Channels

### 5.1 Channel A — Bare-Metal OpenGL 4.6 Core (`StageGlItem` / `QQuickFramebufferObject`)
- Runs on Intel Iris Xe Mesa OpenGL 4.6 Core (`QSurfaceFormat::CoreProfile`, `4x MSAA`, `swapInterval = 1` native Wayland VSync), keeping discrete RTX 3080 VRAM untouched (`2 MiB / 8192 MiB`).
- **GPU-Side 4D$\to$3D Pipeline:** Vertex shader performs live `XW`, `YW`, and `ZW` Hopf/Clifford 4D plane rotations on $S^3$ followed by stereographic projection into $\mathbb{R}^3$, depth-attenuated circular point sprites, and glowing line pass driven directly by raw `float32` VBO + `uint32` EBO uploaded from `mmap`.
- **Fail-Closed Hot GLSL Reload:** Any agent pushes new vertex/fragment GLSL via `cockpit-stage push --frag my_shader.glsl` (or direct `mmap` write + `DB_SHADER` doorbell). The render thread recompiles on the next VSync; if compilation fails, the previous valid shader stays active and the compiler log is surfaced in the HUD.
- **Preloaded Live Mathematical GPU Scenes (`src/math_engine.cpp`):**
  1. **Scene 0 — 4D$\to$3D $V_{120} / V_{720}$ + ADE Class-I $\{A_2, A_3, D_4, A_7, D_8, E_8\}$ $\pi$-Defect Explorer (`STRIKE-1` + `PORTAL-PI`):**
     - Exact 120 vertices & 720 nearest-neighbor edges ($\langle u,v\rangle=\phi/2$, degree 12, $\alpha_{\mathrm{nn}}=\pi/5$, $\theta_{\mathrm{pack}}=\pi/10$) of $V_{120}$ + Voronoi tetrahedral covering circumcenter ($\theta_{\mathrm{cov}} \approx 22.2388^\circ$, $4y^2+2y-11=0$).
     - Exact 600 dual 120-cell vertices $V_{600}$ (computed directly as centroids of all 600 4-cliques of $V_{120}$) forming $V_{720} = V_{120} \cup V_{600}$ + exact $W_1 = Q_{01}$ global covering witness ($13.89227844^\circ$, quartic $151t^4+582t^3+89t^2-1822t-1759=0$, $\psi_{151}$ norm-151 prime obstruction).
     - Interactive atlas covering all **6 Class-I ADE shells** (`A2`, `A3` Cuboctahedron, `D4` 24-cell, `A7`, `D8`, `E8` with toggleable $D_8$ deep-hole $\pi/4$ vs $A_8$ shallow-hole $t=3/2$ split) plus Class-II contrasts (`E6`, `E7`, and `Leech Lambda_24(4)` degree-9 decoupling trap $1 < t_{\mathrm{cov}}^2 \le 3/2 < 2$).
  2. **Scene 1 — Interactive $N$-Slider Steklov–Schur Galois-Descent Morph (`STRIKE-0`, $N \in \{2,4,6,8,10,12,\dots,64\} \to 2/(\pi^2 d^2)$):**
     - Backed by exact 64-bit integer `RatQ` (`0` float drift in exact-$\mathbb{Q}$ fields): verifies $s_0^{(M)} = \frac{2M^2+6M+1}{3(M+1)}$, pure-$\mathbb{Q}$ $A_N$ at $\{2,4,6\}$, strict nontrivial Galois descent at $N=8$ ($\mathbb{Q}(\sqrt{2})\downarrow\mathbb{Q}$) and unique max $N=12$ ($\mathbb{Q}(\sqrt{3})\downarrow\mathbb{Q}$, $S_{12}=[109/21,-8/7,-8/21,-2/7,-8/21,-8/7]$), explicit $N=10$ $\mathbb{Q}(\sqrt{5})$ obstruction ($150 s_1 = -100 - 20\sqrt{5}$), and exact Archimedes Riesz envelope $\frac{49}{242} \le \frac{2}{\pi^2} \le \frac{10082}{49729}$.
     - Renders the bipartite even/odd $N$-cycle, Schur-folded sublattice chords, and elevated normalized Steklov ribbon $g_d(N)$ converging visually onto $2/(\pi^2 d^2)$.
  3. **Scene 2 — Kähler–Schur PT-Krein & Curved $F_4$ Bregman Surface (`STRIKE-2` + `STRIKE-3`):**
     - Tactile $\gamma$-slider morphing the real-spectrum PT-symmetric Kähler dome vs the Krein-collision exceptional boundary ring ($r = 1/\gamma$) and exterior broken-PT flip.

### 5.2 Channel B — Declarative QML Hot-Swap Slot + Live Wave-33 Crystal Lattice Hub
- **Hot-Swapped Declarative QML (`Loader` / `Qt.createQmlObject`):** Agents push custom declarative controls (sliders, inspection cards, slice launchers) into `mmap` + `DB_QML` doorbell (`cockpit-stage push --qml fragment.qml`). Every incoming fragment passes `CockpitBackend::validateQmlFragment()` fail-closed:
  - **Allowed imports ONLY:** `QtQuick`, `QtQuick.Controls`, `QtQuick.Controls.Material`, `QtQuick.Layouts`, `QtQuick.Shapes`.
  - **Blocked:** arbitrary plugins (`Qt.labs.platform`, process modules) and dynamic JS escapes (`eval`, `Function`, `XMLHttpRequest`, `openUrlExternally`, `createQmlObject`, `WorkerScript`).
- **Live Wave-33 Crystal Lattice 4-Lane Epistemic Hub:** Reads live disk receipts across `track-s243..s250` (`1,006` pure-Init Lean 4.36.0 theorems currently detected live), parses blinded peer audit reports (`verification/reports/AUDIT-S24*-R*-PEER-*.md`) honestly (zero inflated Proven count), ingests `$XDG_STATE_HOME/aletheia-deck/swarm_feed.json`, and exposes fail-closed **Multi-Agent Slice Assignment** (`GROK_DISABLED`, `HARD_NO_CLAUDE_ON_ML_OR_INFERENCE`) logging directly into the SPSC touch telemetry ring → Synbios NDJSON.

---

## 6. Direct Hyprland `AF_UNIX` Dual-Screen Mode A / Mode B Flip (Zero `~/.config/hypr` Edits)

`src/hypr_ipc.cpp` communicates directly with `$XDG_RUNTIME_DIR/hypr/$HYPRLAND_INSTANCE_SIGNATURE/.socket.sock` over POSIX `AF_UNIX` `SOCK_STREAM` (zero `hyprctl` subprocess forks, **zero mutations to `~/.config/hypr/*`**):

- **Mode A ("Stage-Top / Command-Pad"):**
  - `eDP-1` (ws `1`, `1920×1080` logical): Native `cockpit-stage` full panoramic 4D/3D GPU stage + inspector.
  - `DP-3` (ws `19`, `1920×550` logical): Native `aletheia-deck` (swarm board + queue + coordinator inbox).
- **Mode B ("Work-Top / Stage-Pad"):**
  - `eDP-1` (ws `1`, `1920×1080` logical): Unobstructed Terminal / Antigravity CLI / Lean 4 IDE.
  - `DP-3` (ws `19`, `1920×550` logical): Native `cockpit-stage` auto-adapting to ultra-wide `compactPad` layout (`height <= 600`), putting touch 4D orbit, sliders, and voice triggers directly under the user's fingers.
- **Single OLED Mode (`mode single`):** Power-gates `DP-3` off (`keyword monitor DP-3,disable`) and writes `manual_override: "pin-off"` into `$XDG_STATE_HOME/aletheion/display_guard.json` so `aletheion-therm-display-guard.service` stays cleanly synchronized. Primary `eDP-1` is **never** disabled.

> **Optional Opt-In Hyprland Lua Rule (NOT Applied Automatically — Requires Explicit PI Approval):**
> To add a persistent Omarchy hotkey in `~/.config/hypr/bindings.lua` later (after backing up and validating with `hyprctl reload && hyprctl configerrors`):
> ```lua
> -- Optional opt-in binding (do NOT apply without explicit approval):
> o.bind("SUPER + ALT + S", "Toggle Cockpit Stage Mode A/B", "$HOME/Projects/expedition/cockpit-native/build/cockpit-stage mode B --apply")
> ```

---

## 7. Superwhisper + Bidirectional Voice & Local TTS Loop

### 7.1 Live Audit of Dictation & Audio Stack
- **Superwhisper (`superwhisper.service`):** **Active & READY** (`v1`, `phase: idle`), currently configured in `cloud` mode (`sv-1` ASR + `sl-1` cleanup, `free-tier`), language `en`, tone `semi-formal`, `autoPasteEnabled: true`, toggle shortcut **`Ctrl+Alt+Space`**, cancel **`Escape`**.
  - Host is **`offlineCapable: true`** (`31 GiB` RAM + GPU). Offline models are not downloaded yet (`download.state: missing`) and can be fetched via CLI (`superwhisper models download transcription` for `822 MB` Offline Lite Parakeet v3, or `cohere-transcription` + `cleanup` + `vocabulary` + `voice-detection` for `2.26 GB` full Offline — always confirm download size first).
  - Mic: `alsa_input.pci-0000_00_1f.3-platform-skl_hda_dsp_generic.HiFi__Mic1__source` (`keepMicrophoneReady: false`, Omarchy default; enable via `superwhisper audio set keepMicrophoneReady true` if first-word clipping is noticed).
  - Recommended domain vocabulary (via CLI only, never editing JSON files): `superwhisper vocab add "Aletheion"`, `superwhisper vocab add "Steklov"`, `superwhisper vocab add "Schur"`, `superwhisper vocab add "Galois"`, `superwhisper vocab add "Synbios"`, `superwhisper vocab add "Spliceware"`.
- **Audio & Local TTS Audit:**
  - **PipeWire `1.6.9`** active with `pw-play`, `paplay`, `aplay`, `mpv`, `ffplay` installed; speaker sink active (`vol: 0.20`).
  - **Local CLI TTS Status (Honest):** **Zero** local CLI TTS binaries (`piper`, `piper-tts`, `espeak-ng`, `kokoro`, `spd-say`) are currently installed on this host.
  - **Drop-In Local Offline TTS Upgrade Paths:**
    1. Instant ultra-lightweight local TTS: `omarchy pkg add espeak-ng` (automatically detected by `CockpitBackend::playTactileFeedback()`).
    2. High-quality neural local TTS: `omarchy pkg aur add piper-tts-bin` or run local `VoiceStudio` (`127.0.0.1:3900`, matching `[REDACTED_SECRET:private_org_ref]/protean-voice-studio`).

### 7.2 Closed Voice-to-GPU Loop
1. Press `Ctrl+Alt+Space` (or tap **Dictate (`V`)** in `cockpit-stage` → `superwhisper record`).
2. Dictate directly into the focused voice field (auto-pasted by Superwhisper) OR tap **Pull Voice** (`superwhisper read` → `CockpitBackend::runVoiceCommand()`).
3. Deterministic intent router updates the POSIX `mmap` arena + GPU buffers immediately (e.g., `"N equals 10 obstruction"` → Scene 1 $N=10$; `"show V720"` → Scene 0 $V_{720}$; `"show E8"` → Scene 0 $E_8$ deep/shallow split; `"Kahler"` → Scene 2; `"Wave 33"` → Scene 3; `"Mode B"` → ScreenPad layout), logs the event to the SPSC telemetry ring, and plays local TTS confirmation when available.

---

## 8. One-Command Build, Verification & Launch Runbook

```bash
# 1. Build single native Wayland/OpenGL 4.6 binary (0 warnings) & run full offscreen Qt Test suite (9/9 PASS)
cd "$HOME/Projects/expedition/cockpit-native" && ./bin/build && ./bin/test

# 2. One-command launch of the bare-metal native Wayland stage
"$HOME/Projects/expedition/cockpit-native/build/cockpit-stage"

# 3. Preview (safe dry-run) or live-flip dual screens over direct Hyprland AF_UNIX socket (0 ~/.config/hypr edits)
"$HOME/Projects/expedition/cockpit-native/build/cockpit-stage" mode B          # dry-run preview
"$HOME/Projects/expedition/cockpit-native/build/cockpit-stage" mode B --apply  # live flip to ScreenPad Plus DP-3
"$HOME/Projects/expedition/cockpit-native/build/cockpit-stage" mode A --apply  # live flip to Upper OLED eDP-1

# 4. Agent sub-100us zero-HTTP push into running stage (raw float32 geometry, GLSL shader, or hot QML fragment!)
"$HOME/Projects/expedition/cockpit-native/build/cockpit-stage" push --scene 0 --polytope 1 --callout "V720 W_1 = 13.8923 deg"
python3 -I -B "$HOME/Projects/expedition/cockpit-native/tools/cockpit_push.py" inspect

# 5. Reproduce live sub-100us POSIX mmap + AF_UNIX doorbell benchmark & live status
"$HOME/Projects/expedition/cockpit-native/build/cockpit-stage" benchmark-ipc --iters 1000
"$HOME/Projects/expedition/cockpit-native/build/cockpit-stage" status
```

---

## 9. Artifact SHA-256 Integrity Manifest

| Artifact (`$HOME/Projects/expedition/cockpit-native/...`) | SHA-256 |
|---|---|
| `cockpit-stage.pro` | `32cdbafe126715b6c0b5aadd655a7e1794695a5d15f0fc7f54eb8e90097655fc` |
| `src/main.cpp` | `0f02cb05324a0d00f6a8f1c204b507797b7e908f66ad4cfec7516b193fecea15` |
| `src/shm_arena.h` | `09255ae4400f92f11f0b0e774fbf8c74b566788e2e9d709154568f654f5c37da` |
| `src/shm_arena.cpp` | `b256f45f489c94b766fbf840c6c3cb7f31b93198bf82c9af732a66264782eaa4` |
| `src/math_engine.h` | `ea008287c09b05af5eec1a775a4936ae1bdf239aeb8377f289646c8619cf0b66` |
| `src/math_engine.cpp` | `388d11c0b4c9d35e382bb41969acf61c987a73220a2657d2e3507e8f98bd029a` |
| `src/hypr_ipc.h` | `c6e8af770e809b3342ae0ec55a030a1a837e03d2ca7a6a5bc8be4630d14eb71e` |
| `src/hypr_ipc.cpp` | `95f62442383130ba69009055dc6d21212d4efd8a50f46f9f79dd5efcf33a89cc` |
| `src/stage_gl_item.h` | `62039c774b7e97e4b1eca49dbd3f5d2d71b7aa105b348c5f235c8e19739731c4` |
| `src/stage_gl_item.cpp` | `6faabc1042481cd74ddec35f5804072066305ee1ab991fe2bf41a9456ae00787` |
| `src/backend.h` | `ffec2b52ed1c4aa85a18a1b411de6704391c7bb8185e7cc16d9f629cc07bbab5` |
| `src/backend.cpp` | `f178ccace316c1bc8819ab1642900dd99d1f64f0412d0c9fed056686e1657c18` |
| `src/Main.qml` | `8db54d59b87d81f534d6707e38854e6048f848ef7388e5b4f2cde2eb2d818e89` |
| `tools/cockpit_push.py` | `ea456284e335943cffd45297f89cb9349ed160869eaec50c22f9813c763c95f8` |
| `tests/cockpit-stage_tests.cpp` | `73cd3c7fa1f9c2e4861fdfbc6ff04a0f2ef2d45d16b4b61f892e9aae013d905f` |
| `build/cockpit-stage` (`436 KB` ELF) | `f17c437dee561e02c62ec00ef2a309487017a095d7457faf1427c25fbe196ef0` |
