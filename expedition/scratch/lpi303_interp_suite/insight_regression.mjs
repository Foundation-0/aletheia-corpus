// Headless-only check: loads the panel, plays every story, presses every control, and reports errors as JSON.
import { createRequire } from 'node:module';
const [, , url, playwrightPath, chromiumPath, shots] = process.argv;
const { chromium } = createRequire(import.meta.url)(playwrightPath);
const browser = await chromium.launch({ headless: true, executablePath: chromiumPath, args: ['--enable-unsafe-swiftshader', '--use-angle=swiftshader'] });
const errors = [], outside = [], page_errors = [], failed = [], empty = [];
const out = { webgl: false, linked: false, playback: false, stories: 0, steps: 0, controls: 0, graphics: 0, overflow: [], bad_text: [] };
// Each job gets its own page, so the jobs run at the same time.
async function open() {
  const page = await browser.newPage({ viewport: { width: 1680, height: 1050 } });
  page.on('console', (m) => { if (m.type() === 'error') errors.push(m.text()); });
  page.on('pageerror', (e) => page_errors.push(String(e.stack ?? e)));
  page.on('requestfailed', (r) => failed.push(`${r.url()} ${r.failure()?.errorText}`));
  page.on('response', (r) => { if (r.status() >= 400) failed.push(`${r.url()} ${r.status()}`); });
  page.on('request', (r) => { if (!r.url().startsWith(url) && !/^(data|blob):/.test(r.url())) outside.push(r.url()); });
  await page.goto(url);
  await page.waitForSelector('html[data-ready=true]', { timeout: 20000 });
  const settle = () => page.evaluate(() => new Promise((r) => requestAnimationFrame(() => requestAnimationFrame(r))));
  const inspect = async (where) => {
    const t = await page.evaluate(() => {
      const text = document.body.innerText;
      return { bad: text.match(/\b(NaN|undefined|Infinity)\b|\[object/)?.[0], graphics: [...document.querySelectorAll('canvas, svg')].filter((x) => x.checkVisibility()).map((x) => {
        const r = x.getBoundingClientRect();
        const ok = r.width > 0 && r.height > 0 && (x.tagName !== 'CANVAS' || (x.width > 0 && x.height > 0));
        return [x.id || x.parentElement.id || x.tagName, ok];
      }), ids: text.match(/\b(LPI|SOP|CS|EXP|AUDIT|KG)-\w+/)?.[0], wide: document.documentElement.scrollWidth - innerWidth };
    });
    if (t.bad || t.ids) out.bad_text.push(`${where}: ${t.bad ?? t.ids}`);
    if (!t.graphics.length) empty.push(`${where}: nothing drawn`);
    for (const [name, ok] of t.graphics) { out.graphics++; if (!ok) empty.push(`${where}: ${name}`); }
    if (t.wide > 0) out.overflow.push(`${where}: ${t.wide}px`);
  };
  const shot = async (name) => { if (shots) { await page.waitForTimeout(900); await page.screenshot({ path: `${shots}/${name}.png`, fullPage: true }); } };
  return { page, settle, inspect, shot };
}

async function story(id, n) {
  const { page, settle, inspect, shot } = await open();
  await page.click(`[data-story="${id}"]`);
  out.stories++;
  for (let k = 0; k < n; k++) {
    if (k) await page.click('#caption button:text-is("Next")');
    await settle();
    const at = await page.evaluate(() => { const s = panel.store.get(); return `${s.story}${s.step}`; });
    if (at !== `${id}${k}`) errors.push(`story ${id} step ${k} shows ${at}`);
    out.steps++;
    await inspect(`${id} ${k + 1}`);
  }
  await shot(id);
  await page.close();
}

async function model(m) {
  const { page, settle, inspect } = await open();
  await page.selectOption('#model', m);
  await settle();
  const seen = new Set();
  for (let round = 0; round < 2; round++) {
    const now = await page.$$eval('main [data-set]', (b) => b.filter((x) => x.offsetParent && !x.dataset.set.startsWith('model:')).map((x) => x.dataset.set));
    for (const v of now) {
      if (seen.has(v)) continue;
      seen.add(v);
      const el = await page.$(`main [data-set="${v}"]`);
      if (!el || !(await el.isVisible())) continue;
      await el.click();
      await settle();
      out.controls++;
      await inspect(`${m} ${v}`);
    }
  }
  await page.close();
}

async function linked() {
  const { page, settle, inspect, shot } = await open();
  out.webgl = await page.evaluate(() => document.getElementById('gl-error').hidden);
  await shot('start');
  for (const sc of ['algebra', 'horse', 'sentence']) { await page.selectOption('#scene', sc); await settle(); await inspect(sc); }
  // Transport sliders, step buttons, channel menu and camera buttons.
  await page.click('#reset');
  await settle();
  const state = () => page.evaluate(() => { const x = panel.store.get(); return [x.layer, x.token]; });
  const expect = async (what, l, t) => { await settle(); const [a, b] = await state(); if (a !== l || b !== t) errors.push(`${what}: layer ${a}, token ${b}, wanted ${l}, ${t}`); out.controls++; await inspect(what); };
  await page.locator('#layer').fill('5');
  await expect('layer slider', 5, 4);
  await page.locator('#token').fill('2');
  await expect('token slider', 5, 2);
  await page.click('#next');
  await expect('next layer', 6, 2);
  await page.click('#back');
  await expect('previous layer', 5, 2);
  for (const c of await page.$$eval('#channel option:not([disabled])', (o) => o.map((x) => x.value))) { await page.selectOption('#channel', c); await expect(`channel ${c}`, 5, 2); }
  for (const v of ['top', 'axis', 'isometric']) { await page.click(`[data-look=${v}]`); await expect(`camera ${v}`, 5, 2); }
  const box = await page.locator('#map').boundingBox();
  await page.mouse.click(box.x + box.width * 0.6, box.y + 100);
  await settle();
  const s = await page.evaluate(() => { const x = panel.store.get(); return { layer: x.layer, token: x.token, where: document.getElementById('where').textContent }; });
  out.linked = s.layer > 10 && s.token === 5 && s.where.includes(`layer ${s.layer}`);
  const node = await page.evaluate(() => { const r = document.getElementById('over').getBoundingClientRect(); return { x: r.x + r.width / 2, y: r.y + r.height / 2 }; });
  await page.mouse.move(node.x, node.y);
  await page.mouse.down();
  await page.mouse.move(node.x + 80, node.y + 30, { steps: 4 });
  await page.mouse.up();
  await page.mouse.wheel(0, -300);
  await page.selectOption('[data-key=speed]', '4');
  await page.evaluate(() => panel.store.set({ layer: 3 }));
  await settle();
  await page.click('#play');
  await page.waitForFunction(() => panel.store.get().layer > 6, null, { timeout: 15000 });
  await page.click('#play');
  out.playback = true;
  await page.setViewportSize({ width: 390, height: 844 });
  await settle();
  await inspect('phone width');
  await shot('phone');
  await page.close();
}

try {
  const { page } = await open();
  const plan = await page.evaluate(() => [panel.stories.map((s) => [s.id, s.steps.length]), [...document.querySelectorAll('#model option')].map((o) => o.value)]);
  await page.close();
  const jobs = [linked, ...plan[1].map((m) => () => model(m)), ...plan[0].map(([id, n]) => () => story(id, n))];
  const worker = async () => { while (jobs.length) { try { await jobs.shift()(); } catch (e) { errors.push(String(e.stack ?? e)); } } };
  await Promise.all(Array.from({ length: 4 }, worker));
} catch (e) { errors.push(String(e.stack ?? e)); } finally { await browser.close(); }
out.overflow.sort();
out.bad_text.sort();
console.log(JSON.stringify({ ...out, errors, page_errors, failed, empty, outside }));
process.exit(errors.length + page_errors.length + failed.length + empty.length ? 1 : 0);
