# Interp-Suite v2 guide

Start the live server when it is available and open `http://127.0.0.1:8766`. To preview without it: `python3 -m http.server 8767 --bind 127.0.0.1 --directory app`, then open `http://127.0.0.1:8767`. That preview logs one or two harmless 404s while it looks for the server.

**SIM / OFFLINE means nothing on screen comes from a real model.** A small toy network supplies the text, probabilities and KL. **LIVE GPU** means the server is answering. Tap the pill to look for the server again (this reloads the page).

## Interp-Interface
| Action | How |
|---|---|
| Orbit, zoom, pan | One finger, pinch, two-finger drag. Mouse: drag, wheel, right-drag |
| Lasso | Lasso mode, or draw with the stylus in any mode |
| Brush, tap | Choose the mode; Brush shows a size slider |
| Combine selections | Replace, + Add, − Sub |
| Narrow the cloud | Layer range and the Heads / MLP / Scratchpad buttons |
| Speed | 0.2 to 10 tokens/s or MAX, plus up to 250 ms per layer; works mid-run |

**Edits** act on the selection. Poke holds or adds an activation, Gain multiplies it, Knockout sets it to zero, and Solo mutes everything else in the same layers. To cross-patch, run prompt A, take a snapshot, run prompt B, then inject. Tap an edit to switch it off, or × to delete it. After an edit, the bars and ripple update at once; press Run to regenerate the text.

## Interp-Insight
The original panel runs unchanged. **Experiment source** switches to a saved experiment; **Reload Hooks** sends its edits back. Offline saves last until the page closes.

## Later training use
Edits are stored as `hook_program_v1` with a `phase` field, now always `inference`. No training control exists yet.
