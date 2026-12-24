# Interp-Suite v2 guide

## Start
Run `./launch_suite.sh`, then open `http://127.0.0.1:8766`. The script starts the server and does not open a browser. Pick a model and tap **Load**, or load one at launch:

```
./launch_suite.sh --preload smollm2-360m --device auto --port 8766
```

`--device` takes `auto`, `cuda` or `cpu`. Press Ctrl+C to stop the server.

To preview without a model: `python3 -m http.server 8767 --bind 127.0.0.1 --directory app`, then open `http://127.0.0.1:8767`. That preview logs one or two harmless 404s while it looks for the server.

**SIM / OFFLINE means your runs do not come from a real model.** A small toy network supplies the text, probabilities and KL. **LIVE GPU** or **LIVE CPU** means the server is answering. Tap the SIM / OFFLINE pill to look for the server again (this reloads the page).

## Interp-Interface
| Action | How |
|---|---|
| Orbit, zoom, pan | One finger, pinch, two-finger drag. Mouse: drag, wheel, right-drag |
| Lasso | Lasso mode, or draw with the stylus in any mode |
| Brush, tap | Choose the mode; Brush shows a size slider |
| Combine selections | Replace, + Add, − Sub |
| Narrow the cloud | Layer range and the Heads / MLP / Scratchpad buttons |
| Speed | 0.2 to 10 tokens/s or MAX, plus up to 250 ms per layer; works mid-run |

**Edits** act on the selection:

| Edit | What it does |
|---|---|
| Poke, Hold at | Sets each selected activation to the value |
| Poke, Add | Heads and neurons: one push of that size along their combined write direction, per layer and kind. Scratchpad: adds the value to each channel |
| Gain | Multiplies the selected activations |
| Knockout | Sets them to zero |
| Solo | Mutes the unselected weights of the same kind in the same layers. Other kinds and other layers keep running |
| Snapshot (A), Inject (→ B) | Run prompt A, take a snapshot, run prompt B, then inject |

Solo needs something to mute: if you select every head in a layer, soloing them changes nothing. On a real model, Solo on MLP or Scratchpad also mutes the neurons or channels that are not drawn in the cloud.

Tap an edit to switch it off, or × to delete it. After an edit, the bars and ripple update at once for the next token; press Run to regenerate the text.

## Saved weight groups
Save a selection to test the same weights again later.

1. Select weights and tap **Save Group**.
2. Enter a name, pick a color, add a description if you want one, and tap **Save**.

The group appears under **Saved Weight Groups** with its weight count, layers, and the first 8 characters of its fingerprint. The fingerprint is a SHA-256 hash of the model name and the sorted weight list. Two groups with the same fingerprint hold exactly the same weights; renaming a group does not change it.

- **Re-select:** tap the group's name. You get exactly the saved weights. If the layer or kind filters would hide some, they widen to show them all.
- **Combine:** with + Add or − Sub on, tapping a group adds it to the selection or takes it away.
- **Mark in 3D:** the eye button shows or hides colored rings and a name label on the group's weights. New groups start marked, and the marks stay when nothing is selected.

With the live server, each group is a file in `groups/` and survives a restart. Offline, groups are kept in this browser only.

## Lab notebook
Tap the notes button on a group to open its notebook. You can rename the group, edit its description, list every weight, and copy the full fingerprint there.

To compare two edits on the same weights:

1. Re-select the group, set Gain to 2.5×, tap Apply, then Run.
2. To link a full record, tap **Save & Open in Interp-Insight**, then return to Interp-Interface.
3. Open the notebook, write what you saw, choose tags, and tap **Save Note**.
4. Tap Knockout, then Run, and save a second note.

**Attach current live run** is on by default. It records the edit and its value, all other edits that are on, the prompt, baseline and steered text, mean KL, the layer with the largest ripple, tokens per second, and the saved record if there is one. The preview shows the main results before you save. Text and KL are attached only if they were measured with the edits now on. If you have not pressed Run since the last edit, the note is marked "next token only". Offline results are marked "simulated".

Under **Trials**, newest first:

- Tap a tag to show only the notes that carry it.
- **Edit** changes the text and tags. The attached measurements stay as recorded.
- **Delete** needs a second tap. Deleting a group also deletes its notes.
- **Re-apply Op** selects the group and applies that note's edit and value. It switches off other kinds of edit on the same group, leaves edits on other weights alone, and does not change the prompt. A patch can be re-applied only while its snapshot is still loaded.
- **Open Capture** opens the linked record.

**Export Atlas .md** gives a readable report and **Export .json** gives the full data. Both cover every saved group for that model, with all notes.

## Interp-Insight
The original panel runs unchanged. **Experiment source** switches to a saved experiment; **Reload Hooks** sends its edits back. Offline saves last until the page closes.

**Weight Groups & Lab Notes** lists every saved group with its trials in one table, oldest first. Filter by model or tag, open a linked capture, or tap **Revisit in Interp-Interface** to select those weights again. The export buttons here follow the model filter but ignore the tag filter.

## Later training use
Edits are stored as `hook_program_v1` with a `phase` field, now always `inference`. No training control exists yet.
