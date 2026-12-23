// Headless browser test of the suite. Prints one JSON line; exits 1 if anything failed.
//   node smoke_suite_headless.mjs                      serves app/ itself on a free port, tests offline mode
//   node smoke_suite_headless.mjs --url <url>          tests a server that is already running (starts none)
//   node smoke_suite_headless.mjs --live-url <url>     same, and fails unless that server is the live one
//   add --shots <dir> for screenshots. PLAYWRIGHT_ROOT and CHROMIUM override the installed copies.
import { createRequire } from 'node:module';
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
const errors = [], failed = [], outside = [], checks = {}, ok = (n, v) => { checks[n] = !!v; };
let b, live = false;
try {
  b = await chromium.launch({ headless: true, executablePath: exe, args: ['--enable-unsafe-swiftshader', '--use-angle=swiftshader'] });
  const p = await b.newPage({ viewport: { width: 1920, height: 1080 } }); p.setDefaultTimeout(10000);
  p.on('console', (m) => m.type() === 'error' && errors.push(m.text())); p.on('pageerror', (e) => errors.push(String(e.stack)));
  p.on('response', (r) => r.status() >= 400 && failed.push(`${r.url()} ${r.status()}`)); p.on('requestfailed', (r) => failed.push(r.url())); p.on('request', (r) => !r.url().startsWith(url) && !/^(data|blob):/.test(r.url()) && outside.push(r.url()));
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
  const changed = (yes) => wait((yes) => suite.S.frame.layer === 31 && suite.S.frame.ripple_by_layer.some((v) => v > 0) === yes && (suite.S.frame.layer_kl > 0) === yes, yes);
  const finish = async () => { await wait(() => suite.S.done); await wait(() => suite.S.status.state === 'idle'); };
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
  // The live server finishes the current token and may also run the next one.
  await click('#step-token'); await wait(() => suite.S.tokens.length >= 1 && suite.S.frame.layer === 31 && suite.S.status.state === 'paused'); await p.waitForTimeout(200); ok('step_token', await ev((most) => suite.S.tokens.length <= most, live ? 2 : 1));
  await set('#slow', 0); await click(`#chips [data-v="${target}"]`); const f1 = await ev(() => [suite.S.tokens.length, suite.S.frame.layer].join()); await p.waitForTimeout(300); ok('speed_change_stays_paused', f1 === await ev(() => [suite.S.tokens.length, suite.S.frame.layer].join()));
  await click('#pause'); await wait(() => suite.S.tokens.length >= 10); const rate = await ev(() => suite.S.tokens.at(-1).actual_tok_per_sec); ok('speed_limit', rate > .65 * target && rate < 1.15 * target);
  await set('#speed', 0); await wait(() => suite.S.status.pace.tok_per_sec === 1); ok('speed_slider', true); await click('#chips [data-v=MAX]'); await finish(); ok('zero_without_edits', await ev(() => suite.S.tokens.length > 0 && suite.S.tokens.every((t) => Math.abs(t.total_kl) < 1e-6 && !t.diverged)));
  // The five edit types: clamp, add_vec, scale, isolate, patch.
  const one = (op) => ev((op) => { const h = suite.S.hooks; return h.length === 1 && h[0].op === op; }, op), reset = async () => { await click('#reset-hooks'); await changed(false); };
  await click('#apply-poke'); await changed(true); ok('hook_clamp', await one('clamp')); const r = await ev(() => suite.S.frame.ripple_by_layer); ok('ripple_starts_at_edit', r.slice(0, 8).every((v) => v === 0) && r[8] > 0 && r[31] > 0);
  await reset(); await p.selectOption('#poke-op', 'add_vec'); await click('#apply-poke'); await changed(true); ok('hook_add_vec', await one('add_vec')); await p.selectOption('#poke-op', 'clamp');
  await reset(); await click('#apply-gain'); await changed(true); ok('hook_scale_gain', await one('scale'));
  await reset(); await click('#knock'); await changed(true); ok('hook_scale_knockout', await one('scale') && await ev(() => suite.S.hooks[0].value === 0));
  await reset(); await click('[data-v=attn_head]'); await drag(everything); await click('#solo'); await changed(true); ok('hook_isolate', await one('isolate'));
  await reset(); await click('#snap'); await wait(() => suite.S.patch); await set('#prompt', 'The horse ran across the'); await run(); await click('#inject'); await changed(true); ok('hook_patch', await one('patch'));
  await reset(); await set('#prompt', 'The capital of France is'); await click('[data-v=all]'); await drag(everything); await set('#poke', 3); await click('#apply-poke'); await run(); ok('output_diverges', await ev(() => suite.S.tokens.some((t) => t.diverged) && document.querySelector('#live-stream .div')));
  if (shots) { await p.waitForTimeout(300); await p.screenshot({ path: `${shots}/tab1.png` }); }
  // Tab 2: the saved run, then the real shipped capture, then the original panel.
  await click('#save'); await p.waitForSelector('#reload-hooks'); ok('save_opens_capture', await ev(() => suite.insight.capture.hook_program.ops.length > 0 && document.querySelectorAll('#c-kl rect').length === 32)); const fr = await ev(() => suite.view.frames); await p.waitForTimeout(250); ok('tab1_paused', fr === await ev(() => suite.view.frames));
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
  await click('#tab-interface'); await p.waitForTimeout(150); ok('tab2_paused', await ev(() => suite.insight.queue.length > 0)); await click('#tab-insight'); await p.waitForTimeout(150); ok('tab2_resumed', await ev(() => suite.insight.queue.length === 0));
  await p.selectOption('#source', saved); await click('#reload-hooks'); await wait(() => suite.S.hooks.length === 1 && suite.view.running); ok('reload_hooks', true); await click('#reset-hooks');
} catch (e) { errors.push(String(e.stack)); } finally { await b?.close(); server?.closeAllConnections(); server?.close(); }
console.log(JSON.stringify({ mode: live ? 'live' : 'offline', checks, errors, failed, outside }));
process.exitCode = errors.length || failed.length || outside.length || Object.values(checks).includes(false) ? 1 : 0;
