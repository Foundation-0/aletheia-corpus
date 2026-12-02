# EXT cockpit-native GL/QML fix receipt (2026-12-01)
- Root cause of blank canvas: `StageGlItem { backend: backend }` bound the item's own null property to itself; now `backend: win.cockpitBackend`. Also added the missing core-profile VAO (`QOpenGLVertexArrayObject`).
- Six scene setters are now `Q_INVOKABLE`. A test calls each one from the QML context and checks for zero TypeErrors (failOnWarning on `TypeError|ReferenceError|Binding loop|qrc:/Main.qml`).
- GL: context is 4.6 Core (Mesa Intel, confirmed live). Clear colour is obsidian-navy, with horizon/axis rings, depth+blend, `PROGRAM_POINT_SIZE`, radial-glow points, 2px edges where the driver supports them, and stereographic `x/(2.6-w)` projection.
- Scenes: S1 gold rational rings with N=10 in coral, plus a g_1(N) staircase converging to 2/pi^2. S2 Bregman/Dikin cone and Plucker saddle. S3 live Wave-33 constellation (node size = theorem count, colour = verdict) with gold bridge arcs.
- Live data: theorem declarations counted from track-s243..s250 Lean sources = 1,890. Latest-round verdicts are read from verification/reports. Only S247/S248 R2 are unanimous PASS; S245 R3 is PASS/CONDITIONAL_PASS.
- Layout: Flow/GridLayout, wrap and elide, and narrow-width short labels in the right panel and bars. A live 941px-wide window showed no clipping. The 1920x1080 and 1920x550 sizes have not been checked by eye.
- Build: `bin/build` and the test build both report 0 warnings. `bin/test` 10/10 PASS. The new test asserts StageGlItem vertexCount>0 and edgeCount>0 at startup and after every setter. A live run showed 121V/724E.
- Note: the running pre-fix instance needs a restart, because test launches unlinked the shared doorbell.sock. A hot-pushed GLSL in the arena overrides the default shaders until it is cleared.
