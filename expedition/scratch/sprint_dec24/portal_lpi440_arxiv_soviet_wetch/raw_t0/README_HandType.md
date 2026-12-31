# ✋ HandType

**Sculpt letterforms with your hands.** HandType is a gesture-controlled typography workstation that lets you manipulate font parameters in real-time using hand tracking.

Point your webcam at your hand, rotate to adjust parameters, and watch letterforms transform live on a procedural canvas.

## Features

- **Gesture control** — open palm rotation adjusts the active parameter; peace sign scrubs through the alphabet
- **5 modifiers** — Weight, Slant, Width, Pixel, and Corner Radius
- **Custom fonts** — upload any `.ttf`, `.otf`, or `.woff` file
- **Procedural rendering** — all glyphs are decomposed into editable bezier paths via opentype.js
- **No server required** — everything runs client-side in the browser

## Getting Started

```bash
git clone https://github.com/justinwetch/HandType.git
cd HandType
npm install
npm run dev
```

Open `http://localhost:5173` and allow camera access when prompted.

## Controls

| Input | Action |
|---|---|
| ✋ Open palm + rotate | Adjust active modifier |
| ✌️ Peace sign + swipe | Cycle through letters |
| Click tool panel | Select modifier |
| Click letter bar | Jump to letter |
| Arrow keys | Next / previous letter |

## Tech Stack

- **[opentype.js](https://opentype.js.org/)** — font parsing and glyph path extraction
- **[MediaPipe Hands](https://google.github.io/mediapipe/solutions/hands)** — browser-based hand tracking
- **Canvas 2D** — custom rendering engine
- **[Vite](https://vitejs.dev/)** — dev server and build tool

## Project Structure

```
src/
├── main.js           # App state, gesture processing, render loop
├── renderer.js       # Canvas drawing (grid, glyph, HUD, branding)
├── font-engine.js    # Font loading, glyph path extraction
├── modifiers.js      # Procedural path transforms (slant, width, pixel, corner)
├── hand-tracking.js  # MediaPipe integration, gesture detection
├── disc-overlay.js   # Palm-mounted control disc widget
└── ui/
    ├── tool-selector.js    # Modifier panel
    ├── letter-selector.js  # Alphabet bar
    └── font-selector.js    # Font type toggle + custom upload
```

## License

MIT
