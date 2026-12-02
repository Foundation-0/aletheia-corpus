Build **`aletheion-console`** (`$HOME/Projects/expedition/cockpit-console/`): a bare-metal, full-stack native Wayland **C++20 + Qt Quick 6 + `libvterm` + `forkpty` GPU-Accelerated Terminal & Dual-Screen Touch Deck** designed from first principles specifically for the ASUS ZenBook Pro Duo UX582HS bottom touch ScreenPad Plus (`DP-3`, `3840x1100@60`, `scale=2` -> `1920x550` logical) paired with **`cockpit-stage`** on the top 4K OLED (`eDP-1`, `3840x2160@60`, `scale=2` -> `1920x1080` logical). Pure native C++/Qt6/Wayland UI — zero Electron, zero browser, zero WebSocket, zero ML/RL/inference!

AVAILABLE SYSTEM LIBRARIES (verified installed):
- Qt 6 (`Qt6Core`, `Qt6Gui`, `Qt6Quick`, `Qt6Qml`, `Qt6OpenGL`, `Qt6WaylandClient`, `Qt6Test`), `qmake6`, `g++`
- **`libvterm`** (`/usr/include/vterm.h`, `/usr/lib/libvterm.so`) — C99 VT100/xterm-256color/truecolor/UTF-8 terminal emulator engine!
- Shared zero-copy IPC header from `$HOME/Projects/expedition/cockpit-native/src/shm_arena.h` (`POSIX shm_open("/aletheion_cockpit_v1")` + `AF_UNIX` doorbell at `$XDG_RUNTIME_DIR/aletheion-cockpit/doorbell.sock`).
- `brightnessctl -d asus_screenpad` & `brightnessctl -d intel_backlight`, `aletheion-display`, `superwhisper`, and Hyprland 2.0 Lua (`hyprctl eval "hl.dispatch(hl.dsp.focus(...))"` + `hl.dispatch(hl.dsp.window.move({ workspace = ..., follow = false }))`).

ARCHITECTURE & CRAFT (use your highest C++ systems engineering, UI/UX, graphic design, & animation craft!):
1. **True Bare-Metal `libvterm` + `forkpty` Terminal Engine (`src/pty_terminal.h`, `src/pty_terminal.cpp`, `src/terminal_item.h`, `src/terminal_item.cpp`):**
   - Spawns a real interactive PTY (`forkpty` + non-blocking `O_NONBLOCK` master fd + `QSocketNotifier` on Read — zero polling threads, <1ms key-to-photon latency!), `TERM=xterm-256color`, `COLORTERM=truecolor`, proper `TIOCSWINSZ` resize sync whenever the item resizes or font size changes!
   - Feeds PTY output straight into `libvterm` (`vterm_new`, `vterm_set_utf8(vt, 1)`, `vterm_screen_enable_altscreen(screen, 1)`, `vterm_screen_set_callbacks` with scrollback ring buffer of 5,000+ lines!).
   - Renders cleanly via a crisp custom `QQuickPaintedItem` or `QSGNode` (`QPainter` with HiDPI `devicePixelRatio` & crisp subpixel-aligned monospace font rendering in `JetBrainsMono Nerd Font`, default **`11.5pt`** with live **`A-` / `A+` (`Ctrl+-` / `Ctrl+=`)** zoom and live Omarchy theme sync from `~/.local/state/omarchy/current/theme/foot.ini` / `colors.toml` — high-contrast matte obsidian `alpha=0.98` so text is RAZOR-SHARP on `DP-3`!).
   - Full keyboard support: UTF-8 typing, Ctrl+A..Z, Arrows/Home/End/PgUp/PgDn, Tab, Backspace, **CSI-u `Shift+Return` (`\x1b[13;2u`)** so `agy` & TUIs distinguish Shift+Enter from Enter, `Ctrl+Shift+C` / `Ctrl+Shift+V` Wayland clipboard copy/paste, mouse wheel + **native single-finger touch scrollback drag** directly on the terminal surface, AND clean click-to-focus + blinking/solid cursor + mouse text selection!
   - Optional startup command flag (`aletheion-console [--cmd "bash"] [--font-size 11.5]`) defaulting to user's `$SHELL` (`-l`) in `$HOME`.
2. **Ergonomic Ultrawide `DP-3` Layout (`1896x500` panoramic) — Designed for Human Eyes & Thumbs (`src/Main.qml`):**
   - **Left ~68% (`~1280x500`):** The crisp, razor-sharp **Native GPU Terminal** (ideal ~105–125 char reading column — zero awkward 240-char eye strain!), with a sleek ultra-thin 26px top strip showing: `ALETHEION CONSOLE`, live font-size `A-` / `11.5pt` / `A+`, scrollback indicator, and `Paste` / `Clear` / `Shift+Enter` touch assist pills!
   - **Right ~32% (`~600x500`) — Tactile Touch Command Deck (collapsible to 0px via a 1-tap `Deck` toggle if the user ever wants 100% full-width terminal!):**
     * **Dual Hardware Brightness Control (THE EXACT PAIN POINT SOLVED!):**
       - Smooth touch slider + `15% / 35% / 60% / 90%` quick taps for **Bottom Screen (`DP-3` `asus_screenpad`)** (`brightnessctl -d asus_screenpad set <N>%`, debounced smoothly!).
       - Smooth touch slider for **Top OLED (`eDP-1` `intel_backlight`)** + `Pin On` / `Sleep Pad` (`aletheion-display`) quick button!
     * **Direct 5 µs Visual Stage Remote (`cockpit-stage` on `eDP-1` via `cockpit-stage push` / direct POSIX `mmap` + `AF_UNIX` doorbell!):**
       - Instant touch scene pills: `1: V120/V720`, `2: ADE CI`, `3: Steklov`, `4: Kahler`, `5: Wave-33`, plus `Mode A / Mode B / Flip` using exact Hyprland 2.0 Lua `hl.dsp.window.move`!
     * **Voice & Swarm Quick-Actions:**
       - Large tactile **`Superwhisper Dictate`** button (`superwhisper` trigger + `Inject Voice -> Terminal` button that writes transcribed text straight to the PTY!).
       - Live compact **Swarm & Ground0 Status Strip** (reads live theorem count & active external CLI tasks cleanly without polling spam, every 5s when visible).
3. **Build & Comprehensive Tests:**
   - Follow `omarchy-app` style (`qmake6` + `make -j`, `bin/build`, `bin/test`).
   - Write Qt Test suite (`tests/`) verifying: `forkpty` + `libvterm` round-trip (`echo HELLO_ALETHEION` appears in `libvterm` cells!), `Shift+Return` CSI-u byte encoding, scrollback ring buffer, font zoom & resize `TIOCSWINSZ`, brightness command argument validation (safe integer clamping `1..100`, zero shell injection!), and zero QML warnings/TypeErrors!
   - Run `bin/build` (0 warnings!) and `bin/test` (100% PASS!).
   - Write a <=12-line receipt to `$HOME/Projects/expedition/scratch/EXT_CONSOLE_OPUS_RECEIPT.md` (zero raw home paths).
