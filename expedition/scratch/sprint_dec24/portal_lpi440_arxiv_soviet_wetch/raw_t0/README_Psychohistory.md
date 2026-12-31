# Psychohistory Simulator

A branching-futures engine inspired by Asimov's Foundation series. It reads live geopolitical data, generates a baseline analysis of the present moment, and branches into possible futures you navigate with your hands via webcam.

![Main scene with branching timelines](blog-material/screenshot_branches_visible.png)

## How it works

The simulator has two modes. You can let it **observe the present**, grounding itself in current events and proposing directions based on what's actually happening. Or you can type a **scenario seed** ("United States invades Iran", "EU dissolves", anything) and the engine grounds that premise in reality and branches from there.

Each future forks again. You navigate this branching space with hand gestures via webcam, using an open palm to seek, pinch-and-hold to commit to a timeline, and a closed fist to collapse branches you want to discard. When you commit, the camera swoops along the causal spline into your chosen future while unchosen branches fade and prune away behind you.

A **divergence dial** tunes the entropy. Low keeps things close to the probable. High goes lateral and surprising. Default sits at 0.5.

![Hover state with card detail](blog-material/screenshot_hover_cards.png)

## Gestures

| Gesture | Action |
|---------|--------|
| ✋ Open palm | Seek / hover over branches |
| 🤏 Pinch & hold | Commit to a timeline |
| ✊ Closed fist | Collapse a branch |
| ✌️ Peace sign | Adjust divergence dial |
| 🤙 Thumb-to-pinky | Rewind through committed history |

You can also click nodes directly and use Backspace/Escape to go back.

## Getting started

### Prerequisites

- [Node.js](https://nodejs.org/) (v18+)
- A [Gemini API key](https://aistudio.google.com/apikey)

### Install and run

```bash
git clone https://github.com/justinwetch/psychohistory.git
cd psychohistory
npm install
```

Add your API key. Either create a `.env` file:

```
VITE_GEMINI_API_KEY=your_key_here
```

Or paste it into the modal when the app starts.

Then:

```bash
npm run dev
```

Open `http://localhost:5173` in a browser with webcam access.

### Permissions

The app will request webcam access for hand tracking. Gesture control is optional. Mouse and keyboard work as fallback inputs.

## Stack

| Layer | Technology |
|-------|-----------|
| Rendering | [Three.js](https://threejs.org/) |
| Animation | [GSAP](https://gsap.com/) |
| Hand tracking | [MediaPipe](https://ai.google.dev/edge/mediapipe/solutions/vision/hand_landmarker) |
| AI | [Gemini API](https://ai.google.dev/) (REST, no SDK) |
| Build | [Vite](https://vite.dev/) |

No framework. Vanilla JS.

## Architecture

The 3D scene is managed by a single `PsychohistoryScene` class in `main.js`. Key patterns:

- **Shell node pattern**: 3D geometry spawns instantly during camera animations. Content fills in asynchronously from the API so there's never a loading screen.
- **Realpolitik prompts**: The generation in `prompts.js` is grounded in actor-incentive analysis. States acting in rational self-interest, domestic politics constraining foreign policy, least-costly moves. Without this structural grounding, outputs spiral into either apocalypse or utopia within two turns.
- **Lightcone projection**: Futures project into the Z-axis as a lightcone into 3D space, not a flat tree. Further branches scale down and desaturate for natural depth-of-field fade.
- **Causal minimap**: An SVG minimap renders the full branching topology from above.

## Project structure

```
psychohistory/
  index.html      # UI layer: modal, dashboard, gesture legend, minimap
  main.js         # 3D scene, camera, gestures, node/branch logic
  api.js          # Gemini REST wrapper, caching, baseline/branch generation
  prompts.js      # Prompt templates for realpolitik scenario modeling
  index.css       # Gold-on-obsidian aesthetic, spatial card styles
  package.json
```

## License

MIT
