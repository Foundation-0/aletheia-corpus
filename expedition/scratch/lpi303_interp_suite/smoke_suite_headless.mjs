// Headless browser test of the suite. Prints one JSON line; exits 1 if anything failed.
//   node smoke_suite_headless.mjs                      serves app/ itself on a free port, tests offline mode
//   node smoke_suite_headless.mjs --url <url>          tests a server that is already running (starts none)
//   node smoke_suite_headless.mjs --live-url <url>     same, and fails unless that server is the live one
//   add --shots <dir> for screenshots. PLAYWRIGHT_ROOT and CHROMIUM override the installed copies.
import { createRequire } from 'node:module';
import { createHash } from 'node:crypto';
import { createServer } from 'node:http';
import { readFile } from 'node:fs/promises';
import { accessSync } from 'node:fs';
import { homedir } from 'node:os';
import { extname, join, normalize } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
const { values: arg } = parseArgs({ options: { url: { type: 'string' }, 'live-url': { type: 'string' }, shots: { type: 'string' } } }), shots = arg.shots;
const { chromium } = createRequire(import.meta.url)(process.env.PLAYWRIGHT_ROOT ?? join(homedir(), '.local/share/mise/installs/playwright/latest/node_modules/playwright'));
const exe = process.env.CHROMIUM ?? process.env.PATH.split(':').map((d) => join(d, 'chromium')).find((f) => { try { accessSync(f); return true; } catch { return false; } });
let server = null, url = arg['live-url'] ?? arg.url;
if (!url) {
  const app = fileURLToPath(new URL('app', import.meta.url)), types = { '.html': 'text/html', '.css': 'text/css', '.js': 'text/javascript' };
  server = createServer(async (q, r) => {
    const path = normalize(decodeURIComponent(new URL(q.url, 'http://x').pathname)), file = join(app, path.endsWith('/') ? `${path}index.html` : path);
    try { const body = await readFile(file); r.writeHead(200, { 'Content-Type': types[extname(file)] ?? 'application/json' }); r.end(body); } catch { r.writeHead(404); r.end(); }
  });
  await new Promise((done) => server.listen(0, '127.0.0.1', done)); url = `http://127.0.0.1:${server.address().port}`;
}
url = new URL('/', url).href;
const errors = [], failed = [], outside = [], checks = {}, open = new Set(), ok = (n, v) => { checks[n] = !!v; };
let b, p, live = false; const GROUP = `Test L16 Cluster${arg['live-url'] || arg.url ? ` ${process.pid}` : ''}`; // unique on a shared server, so cleanup can only remove this run's group
try {
  b = await chromium.launch({ headless: true, executablePath: exe, args: ['--enable-unsafe-swiftshader', '--use-angle=swiftshader'] });
  p = await b.newPage({ viewport: { width: 1920, height: 1080 } }); p.setDefaultTimeout(10000);
  p.on('console', (m) => m.type() === 'error' && errors.push(m.text())); p.on('pageerror', (e) => errors.push(String(e.stack)));
  p.on('response', (r) => r.status() >= 400 && failed.push(`${r.url()} ${r.status()}`)); p.on('requestfailed', (r) => r.url().endsWith('/api/events') || failed.push(`${r.url()} ${r.failure()?.errorText}`)); /* the event stream always ends when the page reloads */ p.on('request', (r) => !r.url().startsWith(url) && !/^(data|blob):/.test(r.url()) && outside.push(r.url()));
  p.on('request', (r) => r.url().endsWith('/api/events') || open.add(r)); for (const e of ['requestfinished', 'requestfailed']) p.on(e, (r) => open.delete(r));
  await p.goto(url); await p.waitForSelector('html[data-ready=true]');
  const ev = (f, a) => p.evaluate(f, a), wait = (f, a) => p.waitForFunction(f, a), click = (s) => p.click(s), set = (s, v) => p.locator(s).fill(String(v)), count = () => ev(() => suite.view.selected.size);
  live = await ev(() => suite.api.live); if (arg['live-url'] && !live) throw new Error('This server is not the live one.');
  if (live) { // a real model can be slow, above all on a CPU
    p.setDefaultTimeout(120000); if (await ev(() => suite.S.status.loaded_model) !== 'smollm2-360m') { await p.selectOption('#model', 'smollm2-360m'); await click('#load'); await wait(() => suite.view.geo.model_id === 'smollm2-360m' && suite.view.geo.basis.method !== 'synthetic_fixture'); }
    if (await ev(() => suite.S.hooks.length)) await click('#reset-hooks');
  }
  const ptr = (type, id, x, y, pt = 'touch') => ev(([type, id, x, y, pt]) => { const o = document.getElementById('over'), r = o.getBoundingClientRect(); o.dispatchEvent(new PointerEvent(type, { pointerId: id, pointerType: pt, clientX: r.x + x * r.width, clientY: r.y + y * r.height, bubbles: true, cancelable: true, button: type === 'pointermove' ? -1 : 0 })); }, [type, id, x, y, pt]);
  const drag = async (pts, pt) => { await ptr('pointerdown', 1, ...pts[0], pt); for (const q of pts.slice(1)) await ptr('pointermove', 1, ...q, pt); await ptr('pointerup', 1, ...pts.at(-1), pt); };
  const loop = [[.35, .3], [.65, .3], [.65, .7], [.35, .7], [.35, .32]], everything = [[.02, .15], [.98, .15], [.98, .85], [.02, .85]];
  // The server measures an edit in the background, so first wait for the measurement of the edits just sent: the frame on screen may still show the previous ones.
  const changed = (yes) => wait((yes) => suite.S.waiting === 0 && suite.S.preview?.key === suite.S.sent && suite.S.frame.layer === 31 && suite.S.frame.ripple_by_layer.some((v) => v > 0) === yes && (suite.S.frame.layer_kl > 0) === yes, yes);
  const finish = async () => { await wait(() => suite.S.done); await wait(() => suite.S.status.state === 'idle'); };
  // Tab 2 shows the previous capture until the new one has been written and fetched.
  const save = async () => { const old = await ev(() => suite.S.capture?.id ?? null); await click('#save'); await wait((old) => suite.S.capture && suite.S.capture.id !== old && suite.insight.capture?.id === suite.S.capture.id && !document.getElementById('compare').hidden, old); };
  const run = async () => { await ev(() => { suite.S.done = null; }); await click('#run'); await finish(); };
  await wait(() => suite.view.frames > 0);
  ok('real_geometry_2576', await ev(() => { const g = suite.view.geo, n = (m) => g.nodes.filter((x) => x.module === m).length; return g.basis.method === 'global_svd_plus_depth' && g.nodes.length === 2576 && n('attn_head') === 480 && n('mlp_neuron') === 2048 && n('resid_channel') === 48 && suite.view.pos.flat().every(Number.isFinite); }));
  ok('webgl_pixels', await ev(() => { const g = suite.view.gl, w = g.drawingBufferWidth, h = g.drawingBufferHeight, a = new Uint8Array(w * h * 4); g.readPixels(0, 0, w, h, g.RGBA, g.UNSIGNED_BYTE, a); let n = 0; for (let i = 0; i < a.length; i += 4) if (a[i + 1] > 60) n++; return n > 2000; }));
  if (shots) await p.screenshot({ path: `${shots}/start.png` });
  // Touch, stylus and selection.
  const r0 = await ev(() => suite.view.R.join()); await drag([[.4, .5], [.5, .55]]); ok('orbit', r0 !== await ev(() => suite.view.R.join()));
  const d0 = await ev(() => suite.view.dist); await ptr('pointerdown', 1, .45, .5); await ptr('pointerdown', 2, .55, .5); await ptr('pointermove', 2, .65, .5); await ptr('pointerup', 2, .65, .5); await ptr('pointerup', 1, .45, .5); ok('pinch', d0 > await ev(() => suite.view.dist)); await click('#camera');
  await drag(loop, 'pen'); ok('pen_lasso_in_orbit', await count() > 0); await click('#clear'); ok('clear', await count() === 0);
  await click('[data-v=lasso]'); await drag(loop); const n1 = await count(); ok('lasso', n1 > 0);
  await click('[data-v=sub]'); await drag([[.35, .3], [.5, .3], [.5, .7], [.35, .7]]); const n2 = await count(); ok('subtract', n2 < n1); await click('[data-v=add]'); await drag(loop); ok('add', await count() > n2); await click('[data-v=replace]');
  await click('[data-v=brush]'); await drag([[.45, .5], [.5, .5], [.55, .5]]); ok('brush', await count() > 0);
  await click('[data-v=tap]'); await click('#clear'); const at = await ev(() => { const [, x, y] = suite.view.screen()[300]; return [x / suite.view.w, y / suite.view.h]; }); await drag([at]); ok('tap', await count() === 1);
  ok('touch_targets', await ev(() => [...document.querySelectorAll('#interface button, #interface select, .top button')].filter((x) => x.checkVisibility()).every((x) => x.getBoundingClientRect().height >= 44)));
  await click('[data-v=flow]'); await set('#lo', 8); await set('#hi', 12); await click('[data-v=lasso]'); await drag(everything);
  ok('layer_slice', await ev(() => { const s = [...suite.view.selected].map((i) => suite.view.nodes[i].layer); return s.length && s.every((l) => l >= 8 && l <= 12); }));
  // Paced run: slow-mo, pause, step, a speed change while paused, resume.
  const layer = () => ev(() => suite.S.frame.layer), target = live ? 2 : 10;
  await click('#chips [data-v="0.5"]'); await set('#slow', 60); await click('#run'); await wait(() => suite.S.frame?.layer > 1); await click('#pause'); await wait(() => suite.S.status.state === 'paused'); await p.waitForTimeout(150);
  const f0 = await layer(); await p.waitForTimeout(250); ok('pause', f0 === await layer()); await click('#step-layer'); await p.waitForTimeout(250); ok('step_layer', f0 + 1 === await layer());
  // From the middle of a token, the live server finishes that token and then runs one more. Wait for both, however slow the model is.
  const due = live ? 2 : 1; await click('#step-token'); await wait((n) => suite.S.tokens.length >= n && suite.S.frame.layer === 31 && suite.S.status.state === 'paused', due); await p.waitForTimeout(200); ok('step_token', await ev((n) => suite.S.tokens.length === n, due));
  await set('#slow', 0); await click(`#chips [data-v="${target}"]`); const f1 = await ev(() => [suite.S.tokens.length, suite.S.frame.layer].join()); await p.waitForTimeout(300); ok('speed_change_stays_paused', f1 === await ev(() => [suite.S.tokens.length, suite.S.frame.layer].join()));
  await click('#pause'); await wait(() => suite.S.tokens.length >= 10); const rate = await ev(() => suite.S.tokens.at(-1).actual_tok_per_sec); ok('speed_limit', rate > .65 * target && rate < 1.15 * target);
  await set('#speed', 0); await wait(() => suite.S.status.pace.tok_per_sec === 1); ok('speed_slider', true); await click('#chips [data-v=MAX]'); await finish(); ok('zero_without_edits', await ev(() => suite.S.tokens.length > 0 && suite.S.tokens.every((t) => Math.abs(t.total_kl) < 1e-6 && !t.diverged)));
  // The five edit types: clamp, add_vec, scale, isolate, patch.
  const one = (op) => ev((op) => { const h = suite.S.hooks; return h.length === 1 && h[0].op === op; }, op), reset = async () => { await click('#reset-hooks'); await changed(false); };
  await click('#apply-poke'); await changed(true); ok('hook_clamp', await one('clamp')); const r = await ev(() => suite.S.frame.ripple_by_layer); ok('ripple_starts_at_edit', r.slice(0, 8).every((v) => v === 0) && r[8] > 0 && r[31] > 0);
  await reset(); await p.selectOption('#poke-op', 'add_vec'); await click('#apply-poke'); await changed(true); ok('hook_add_vec', await one('add_vec')); await p.selectOption('#poke-op', 'clamp');
  await reset(); await click('#apply-gain'); await changed(true); ok('hook_scale_gain', await one('scale'));
  await reset(); await click('#knock'); await changed(true); ok('hook_scale_knockout', await one('scale') && await ev(() => suite.S.hooks[0].value === 0));
  // Solo mutes the unselected weights of the same kind in the same layer. With every head selected there is nothing to mute, so neither backend may show a change.
  const heads = () => ev(() => { const all = {}, on = {}; suite.view.nodes.forEach((n, i) => { if (n.module === 'attn_head' && suite.view.visible(i)) { all[n.layer] = (all[n.layer] ?? 0) + 1; if (suite.view.selected.has(i)) on[n.layer] = (on[n.layer] ?? 0) + 1; } }); const sum = (o) => Object.values(o).reduce((a, b) => a + b, 0); return { all: sum(all), on: sum(on), only: sum(on) === suite.view.selected.size, split: Object.keys(on).some((l) => on[l] < all[l]) }; });
  await reset(); await click('[data-v=attn_head]'); await drag(everything); let hs = await heads(); await click('#solo'); await changed(false); ok('isolate_all_heads_is_noop', hs.all === 75 && hs.on === 75 && hs.only && await one('isolate'));
  // A useful subset must split a layer: all of layer 8 and none of layer 9 would also mute nothing.
  await reset(); await drag([[.02, .15], [.98, .15], [.98, .5], [.02, .5]]); hs = await heads();
  if (!(hs.on > 0 && hs.on < hs.all && hs.split)) { await click('#clear'); await click('[data-v=tap]'); await click('[data-v=add]'); for (const at of await ev(() => suite.view.screen().slice(0, 3).map(([, x, y]) => [x / suite.view.w, y / suite.view.h]))) await drag([at]); await click('[data-v=replace]'); await click('[data-v=lasso]'); hs = await heads(); }
  ok('isolate_strict_subset', hs.on > 0 && hs.on < hs.all && hs.only && hs.split); await click('#solo'); await changed(true); ok('hook_isolate', await one('isolate'));
  await reset(); await click('#snap'); await wait(() => suite.S.patch); await set('#prompt', 'The horse ran across the'); await run(); await click('#inject'); await changed(true); ok('hook_patch', await one('patch'));
  await reset(); await set('#prompt', 'The capital of France is'); await click('[data-v=all]'); await drag(everything); await set('#poke', 3); await click('#apply-poke'); await changed(true); await run(); ok('output_diverges', await ev(() => suite.S.tokens.some((t) => t.diverged) && document.querySelector('#live-stream .div')));
  if (shots) { await p.waitForTimeout(300); await p.screenshot({ path: `${shots}/tab1.png` }); }
  // Tab 2: the saved run, then the real shipped capture, then the original panel.
  await save(); ok('save_opens_capture', await ev(() => suite.insight.capture.hook_program.ops.length > 0 && document.querySelectorAll('#c-kl rect').length === 32)); const fr = await ev(() => suite.view.frames); await p.waitForTimeout(250); ok('tab1_paused', fr === await ev(() => suite.view.frames));
  const saved = await ev(() => suite.insight.capture.id);
  if (!live) {
    const id = await ev(() => [...document.querySelectorAll('#source option')].find((o) => o.textContent.startsWith('SmolLM2-360M Live'))?.value); ok('real_capture_listed', id);
    await p.selectOption('#source', id); await wait((id) => suite.insight.capture.id === id, id); await p.waitForTimeout(150);
    ok('real_capture_shown', await ev(() => { const c = suite.insight.capture, t = document.getElementById('compare').innerText; return c.source === 'live' && c.mean_kl === 0.252409 && document.querySelectorAll('#c-kl rect').length === 32 && document.querySelectorAll('#c-ripple rect').length === 32 && document.querySelectorAll('#compare tr').length === 3 + 33 + 13 * 3 + 3 && t.includes('Real model output') && t.includes('0.2524') && !/undefined|NaN|\[object|Not recorded/.test(t) && suite.insight.trail.frames > 0; }));
    if (shots) await p.screenshot({ path: `${shots}/compare.png`, fullPage: true });
    await click('#reload-hooks'); await wait(() => suite.S.hooks.length === 2 && suite.S.hooks.every((h) => suite.view.hooked.has(h.ids[0]))); ok('real_capture_hooks_reload', await ev(() => suite.S.hooks[0].ids.length === 6 && suite.S.hooks[1].ids.length === 16)); await click('#tab-insight');
  }
  await p.selectOption('#source', ''); const h = await p.waitForSelector('iframe'), f = await h.contentFrame(); await f.waitForSelector('html[data-ready=true]'); await p.waitForTimeout(200);
  const empty = () => f.evaluate(() => [...document.querySelectorAll('canvas,svg')].filter((x) => x.checkVisibility()).filter((x) => { const r = x.getBoundingClientRect(); return !(r.width && r.height); }).length);
  ok('v1_views_models', await f.evaluate(() => document.querySelectorAll('main .panel').length === 5 && document.querySelectorAll('#model option').length === 6));
  const plan = await f.evaluate(() => panel.stories.map((s) => [s.id, s.steps.length])); let steps = 0, bad = 0; for (const [id, n] of plan) for (let k = 0; k < n; k++) { await f.evaluate(([i, k]) => panel.tell(i, k), [id, k]); await p.waitForTimeout(40); bad += await empty(); steps++; } ok('v1_stories_18_steps', plan.length === 5 && steps === 18 && bad === 0);
  await click('#tab-interface'); await wait(() => suite.insight.queue.length > 0); ok('tab2_paused', true); await click('#tab-insight'); await wait(() => suite.insight.queue.length === 0); await p.waitForTimeout(150); ok('tab2_resumed', await ev(() => suite.insight.queue.length === 0));
  await ev(() => { suite.S.hooks = []; }); await p.selectOption('#source', saved); await click('#reload-hooks'); await wait(() => suite.S.hooks.length === 1 && suite.view.running); await changed(true); ok('reload_hooks', await one('clamp')); await reset();
  await weightGroups();
  // ---------- saved weight groups and the lab notebook ----------
  async function weightGroups() {
    const mine = () => ev(async (n) => (await suite.api.request('GET', '/api/groups')).groups.find((g) => g.name === n), GROUP), sel = () => ev(() => [...suite.view.selected].map((i) => suite.view.nodes[i].id).sort()), cards = () => p.locator('#trials article').allInnerTexts(), hook = () => ev(() => suite.S.hooks.filter((h) => h.enabled).map((h) => [h.op, h.value, h.group_id]));
    await click('[data-v=cloud]'); await click('#camera'); await click('[data-v=all]'); await click('[data-v=lasso]'); await click('[data-v=replace]'); await set('#lo', 16); await set('#hi', 18); await click('#clear'); ok('save_group_needs_selection', await p.isDisabled('#save-group'));
    await drag(loop); const ids = await sel(), n = ids.length; await click('#save-group'); await set('#group-name', GROUP); await click('[data-color="#22d3ee"]'); if (shots) await p.screenshot({ path: `${shots}/save.png` }); await click('#group-save'); await wait((n) => suite.notebook.all.some((g) => g.name === n), GROUP);
    const g = await mine(), row = `[data-group-id="${g.id}"]`, text = await p.innerText(`#group-list ${row}`), sum = createHash('sha256').update(`smollm2-360m|${ids.join(',')}`).digest('hex');
    ok('group_saved_exactly', n > 1 && g.schema === 'weight_group_v1' && g.color === '#22d3ee' && g.node_ids.join() === ids.join() && g.summary.node_count === n && g.summary.layers.every((l) => l >= 16 && l <= 18) && g.fingerprint_sha256 === sum && text.includes(`${n}n`) && text.includes(sum.slice(0, 8)) && text.includes('0 notes'));
    // Filters that hide the group must not stop an exact re-select.
    await click('#clear'); await set('#lo', 0); await set('#hi', 4); await click(`${row} [data-act=select]`); ok('group_reselect_exact', (await sel()).join() === ids.join() && await ev(() => [...suite.view.selected].every((i) => suite.view.visible(i))) && await p.getAttribute(`${row} [data-act=select]`, 'aria-pressed') === 'true');
    await set('#lo', 0); await set('#hi', 4); await drag(loop); const m = await count(); await click('[data-v=add]'); await click(`${row} [data-act=select]`); ok('group_add_mode', m > 0 && await count() === m + n && await p.getAttribute(`${row} [data-act=select]`, 'aria-pressed') === 'false'); await click('[data-v=replace]'); await click(`${row} [data-act=select]`);
    // Trial 1: gain 2.5, a full run, and its capture.
    await click('#chips [data-v=MAX]'); await set('#prompt', 'The capital of France is'); await run(); await set('#gain', 2.5); await click('#apply-gain'); await changed(true); await run();
    ok('hook_keeps_group_id', await ev(async (id) => (await suite.api.request('GET', '/api/health')).active_hooks.ops.every((o) => o.group_id === id), g.id));
    await save(); ok('capture_names_group', await ev(([id, n]) => suite.insight.capture.group_ids.includes(id) && suite.insight.capture.group_names.includes(n) && document.getElementById('compare').innerText.includes(n), [g.id, GROUP])); await click('#tab-interface');
    await click(`${row} [data-act=notes]`); await p.waitForSelector('#attach-preview .attach'); ok('attach_defaults_on', await p.isChecked('#attach') && (await p.innerText('#attach-preview')).includes('scale 2.5×'));
    if (shots) await p.screenshot({ path: `${shots}/notebook.png` });
    const note = async (text, tag, total) => { await set('#note-text', text); await click(`#log [data-tag=${tag}]`); await click('[data-do=save-note]'); await wait((k) => document.querySelectorAll('#trials article').length === k, total); };
    await note('Gain sharpened the answer.', 'gain-sweep', 1); await click('[data-do=close]'); ok('drawer_closes', await p.isHidden('#notebook'));
    // Trial 2: knockout with no new run. Only the one-token measurement may be attached, never the old text.
    await click('#knock'); await changed(true); await click(`${row} [data-act=notes]`); await p.waitForSelector('#attach-preview :text("next token only")'); await note('Knockout changed the answer.', 'knockout', 2);
    const c = await cards(), [a, z] = (await mine()).notes; ok('two_trials_contrast', c[0].includes('scale 0.0×') && c[1].includes('scale 2.5×') && [a, z].every((x) => x.context.prompt === 'The capital of France is' && Number.isFinite(x.context.mean_kl) && x.context.hooks_snapshot.length));
    ok('attached_run_is_current', a.context.token_count > 1 && a.context.capture_id && a.context.steered_text === await ev(() => suite.insight.capture.generated_text) && z.context.token_count === 1 && z.context.capture_id === null && z.context.steered_text !== a.context.steered_text);
    ok('drawer_fits', await ev(() => { const d = document.getElementById('notebook'), r = d.getBoundingClientRect(), s = document.getElementById('stage').getBoundingClientRect(); return d.scrollWidth <= d.clientWidth && r.left >= s.right - 1 && [...d.querySelectorAll('button,textarea,summary,.check,#nb-name')].filter((x) => x.checkVisibility()).every((x) => x.getBoundingClientRect().height >= 48); }));
    await click('#trial-filter [data-filter=knockout]'); const some = await cards(); await click('#trial-filter [data-filter=""]'); ok('filter_by_tag', some.length === 1 && some[0].includes('scale 0.0×') && (await cards()).length === 2);
    await click(`[data-note="${a.id}"] [data-do=edit]`); await set(`[data-note="${a.id}"] textarea`, 'Gain made it <b>surer</b>.'); await click('[data-do=keep]'); await p.waitForSelector(`[data-note="${a.id}"] .text`); ok('note_edit', (await mine()).notes[0].text === 'Gain made it <b>surer</b>.' && (await cards())[1].includes('<b>surer</b>') && (await mine()).notes[0].context.value === 2.5);
    await click(`[data-note="${a.id}"] [data-do=reapply]`); await wait(() => suite.S.hooks[0].value === 2.5); await changed(true); ok('reapply_op', JSON.stringify(await hook()) === JSON.stringify([['scale', 2.5, g.id]]) && await count() === n);
    if (shots) { await ev(() => document.getElementById('trial-count').scrollIntoView()); await p.screenshot({ path: `${shots}/trials.png` }); }
    const file = async (s) => { const [d] = await Promise.all([p.waitForEvent('download'), click(s)]); return [d.suggestedFilename(), await readFile(await d.path(), 'utf8')]; };
    const [mdName, md] = await file('#notebook [data-do=md]'), [, js] = await file('#notebook [data-do=json]'), out = JSON.parse(js); ok('export_atlas', mdName.endsWith('.md') && [GROUP, sum.slice(0, 16), 'Knockout changed the answer.'].every((x) => md.includes(x)) && out.schema === 'weight_cloud_atlas_v1' && out.groups.find((x) => x.id === g.id).notes.length === 2);
    await click('[data-do=close]');
    // The 3D marker shows while nothing is selected, and goes when unpinned.
    await click('#clear'); await click('#reset-hooks'); await changed(false); const cyan = async () => { await p.waitForTimeout(1500); return ev(() => { const v = suite.view; v.draw(); const g = v.gl, w = g.drawingBufferWidth, h = g.drawingBufferHeight, a = new Uint8Array(w * h * 4); g.readPixels(0, 0, w, h, g.RGBA, g.UNSIGNED_BYTE, a); let n = 0; for (let i = 0; i < a.length; i += 4) if (a[i] < 60 && a[i + 1] > 140 && a[i + 2] > 160) n++; return n; }); };
    const pinned = await cyan(); if (shots) await p.screenshot({ path: `${shots}/pinned.png` }); const marks = await ev(() => suite.view.marks); await click(`${row} [data-act=pin]`); await wait((id) => !suite.notebook.find(id).pinned_overlay, g.id); const bare = await cyan(); ok('landmark_pin', pinned > bare + 100 && marks - await ev(() => suite.view.marks) === n); await click(`${row} [data-act=pin]`); await wait((id) => suite.notebook.find(id).pinned_overlay, g.id);
    // Tab 2: both trials, the linked capture, and the way back.
    const shut = 'body:has(#atlas[hidden])', atlas = async () => { await click('#tab-insight'); if (await p.$(shut)) await click('#atlas-toggle'); await p.waitForSelector(`#atlas ${row}`); };
    await atlas(); if (shots) await p.screenshot({ path: `${shots}/atlas.png` }); const card = await p.innerText(`#atlas ${row}`); ok('tab2_shows_trials', [GROUP, 'scale 2.5×', 'scale 0.0×', 'Knockout changed the answer.', sum].every((x) => card.includes(x)) && await p.locator(`#atlas ${row} [data-note]`).count() === 2 && await p.innerText('#atlas-count') === String(await ev(() => suite.notebook.all.length)));
    await click(`#atlas ${row} [data-capture]`); await p.waitForSelector('#compare:not([hidden])'); ok('tab2_opens_capture', await ev((id) => suite.insight.capture.id === id, a.context.capture_id));
    await atlas(); await click(`#atlas ${row} [data-revisit]`); await wait((n) => suite.view.selected.size === n && suite.view.running, n); ok('tab2_revisit', (await sel()).join() === ids.join());
    // Everything survives a reload.
    // A reload aborts requests, and that counts as a failure. One request can lead to the next, so wait for a quiet half second.
    for (let i = 0, quiet = 0; quiet < 10 && i < 400; i++) { await p.waitForTimeout(50); quiet = open.size ? 0 : quiet + 1; }
    await p.reload(); await p.waitForSelector('html[data-ready=true]'); const back = await mine(); ok('group_persists', back?.fingerprint_sha256 === sum && back.notes.length === 2 && back.notes[1].context.value === 0);
    await click(`${row} [data-act=notes]`); await click('[data-do=drop] >> nth=0'); await click(':text-is("Tap again to delete")'); await wait(() => document.querySelectorAll('#trials article').length === 1); ok('note_delete', true);
    await click('[data-do=delete]'); await click('[data-do=delete]'); await p.waitForSelector(row, { state: 'detached' }); ok('group_delete', await p.isHidden('#notebook') && !await mine());
  }
} catch (e) { errors.push(String(e.stack)); } finally {
  // Whatever happened above, remove this run's group from the server and confirm it is gone.
  try { ok('no_test_group_left', await p.evaluate(async (n) => { const find = async () => (await suite.api.request('GET', '/api/groups')).groups.filter((g) => g.name === n); for (const g of await find()) await suite.api.request('DELETE', `/api/groups/${g.id}`); return !(await find()).length; }, GROUP)); } catch (e) { errors.push(`Cleanup failed: ${e.message}`); }
  await b?.close(); server?.closeAllConnections(); server?.close(); }
console.log(JSON.stringify({ mode: live ? 'live' : 'offline', checks, errors, failed, outside }));
process.exitCode = errors.length || failed.length || outside.length || Object.values(checks).includes(false) ? 1 : 0;
