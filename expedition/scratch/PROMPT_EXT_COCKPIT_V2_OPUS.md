Perform a high-craft **Stage v2.0 UI/UX, Graphic Design, Procedural Animation & Hyprland 2.0 Integration** upgrade on `$HOME/Projects/expedition/cockpit-native/` (pure native Wayland C++ / Qt Quick 6 / OpenGL 4.6 app — zero ML/RL/inference).

CONTEXT & GOALS:
The user is running Mode A on an ASUS ZenBook Pro Duo UX582HS:
- Main display (`eDP-1`, `3840x2160@60`, scale 2 -> `1920x1080` logical): FULL-SCREEN **`Aletheion Stage`**!
- Bottom touch ScreenPad Plus (`DP-3`, `3840x1100@60`, scale 2 -> `1920x550` logical): CLI conversation (`foot`), focused.

UPGRADE GOALS (apply your highest UI/UX, graphic design, GLSL shader, and procedural animation craft!):
1. **Stunning OpenGL 4.6 Luminous Visuals & Procedural Animations (`src/stage_gl_item.cpp`, `src/math_engine.cpp`):**
   - Upgrade from thin faint wireframes to **rich, museum-grade scientific visualization**:
     * Multi-layered glowing edges (additive inner core + subtle depth-attenuated luminous cyan/gold/emerald/coral lines, depth fog so front faces pop sharply over back faces in 4D stereographic projection!).
     * Crisp radial-glow vertex orbs (smooth circular falloff with hot core + soft halo, sized smoothly by 4D depth `w` and vertex class/orbit!).
     * **Smooth procedural spring-damped transitions**: when switching polytopes (`V120 -> V720 -> E8 -> Leech-24`) or scenes (`V120/ADE -> Steklov -> Kahler -> Wave-33`), smoothly interpolate/animate camera orbit, gentle breathing pulse on witness radii/orbits, smooth animated harmonic phase wave on the Steklov $N$-polygon boundary, glowing flowing bridge pulses along the Wave-33 theorem constellation arcs, and subtle rotating meridian/horizon grid with polar ticks!
     * **Scene 0 (`V120 / V720 & ADE Class-I Atlas`):** Distinct, visually gorgeous geometry for every polytope; when `Covering Witness` is ON, draw a bold glowing crimson/amber deep-hole witness point + geodesic rays to its nearest vertices + circumsphere wireframe halo so you immediately SEE the covering radius vs packing radius! When `E8 Deep/Shallow Split` is ON, visually contrast the $\pi/4$ `D8`-deep hole (emerald) vs `A8`-shallow hole (amber)!
     * **Scene 1 (`Steklov-Schur Galois Descent`):** Vivid animated 3D/2D discrete $N$-gon boundary with glowing Steklov eigenmode wave oscillations (`sin(k*theta)`), golden glow for the 5 rational Galois rings ($N \in \{2,4,6,8,12\}$), coral alert glow for $N=10$, plus an animated 3D spectral staircase converging visibly to the glowing golden asymptote plane $2/(\pi^2 d^2)$!
     * **Scene 2 (`Kahler-Schur & F4 Bregman Cone`):** Translucent glowing wireframe $F_4$ Dikin/Bregman barrier cone with smooth animated contour rings, glowing Plücker quadric saddle, and rotating $\mathcal{PT}$-Krein stability ring!
     * **Scene 3 (`Wave-33 Live Swarm Math Graph`):** Visually striking 3D orbital constellation of all 8 live pure-Init Lean tracks (`S243..S250`, read dynamically from disk & `AUDIT_LOG.md`/`verification/reports/`), with node halos scaled by live theorem count, emerald glow for unanimous PASS/PUBLIC_RELEASE_READY tracks (`S243`, `S245`, `S247`, `S248` = 1,000+ theorems!), cyan pulse for active R2 tracks, and animated golden energy arcs connecting shared exact operators (`ContinuumTower`, `Portal x/pi` prime `151`, Steklov $2/(\pi^2 d^2)$)!
2. **Bespoke Graphic Design & Responsive Layout (`src/Main.qml`):**
   - Polish typography, spacing, glass/card borders, subtle gradient accents, and live Omarchy theme integration.
   - Fix the minor right-edge overflow observed on `Hot QML #2` (`A2..V720` pills row) using `Flow` or clean responsive spacing.
   - Add a sleek **Scene Presentation / Auto-Tour** toggle button and a compact **Live Swarm Activity Pulse** chip in the header (showing live theorem total + certified tracks count).
   - Ensure touch-drag rotation + pinch/scroll zoom works effortlessly on the 3D viewport!
3. **Native Hyprland 2.0 Lua Window Piloting (`src/hypr_ipc.cpp`):**
   - THIS MACHINE RUNS **HYPRLAND 2.0 WITH LUA DISPATCHERS**! Old `dispatch movetoworkspace ...` fails!
   - The VERIFIED live Hyprland 2.0 commands are:
     * `hyprctl eval "hl.dispatch(hl.dsp.focus({ window = 'address:<ADDR>' }))"`
     * `hyprctl eval "hl.dispatch(hl.dsp.window.move({ workspace = '<WS>', follow = false }))"`
   - Update `src/hypr_ipc.cpp` so clicking **`Mode A`** (Visual Stage -> `ws=1` on `eDP-1`, `foot` -> `ws=11` on `DP-3`, focus `foot`), **`Mode B`** (`foot` -> `ws=1` on `eDP-1`, Visual Stage -> `ws=11` on `DP-3`, focus `foot`), **`Side-by-Side`** (both on `ws=1` on `eDP-1`), or **`Live Flip`** executes cleanly via Hyprland 2.0 Lua API (with graceful fallback to legacy IPC if needed, and ZERO edits to `~/.config/hypr/`!).
4. **Build & Verify:**
   - Run `$HOME/Projects/expedition/cockpit-native/bin/build` (0 warnings!) and `$HOME/Projects/expedition/cockpit-native/bin/test` (ALL Qt Tests PASS, 0 QML warnings/TypeErrors!).
   - Write a concise <=12-line receipt to `$HOME/Projects/expedition/scratch/EXT_COCKPIT_V2_OPUS_RECEIPT.md` (zero raw home paths).
