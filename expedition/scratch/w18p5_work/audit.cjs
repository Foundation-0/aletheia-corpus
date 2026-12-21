const { chromium } = require('[REDACTED_SECRET:unix_home_path]/.local/share/mise/installs/playwright/latest/node_modules/playwright');
const fs = require('fs');
(async () => {
  const [base, out] = process.argv.slice(2);
  fs.mkdirSync(out, { recursive: true });
  const pages = [['home', ''], ['papers', 'paper/'], ['value-brake', 'paper/value-brake-bit-allocation/'], ['sleep', 'paper/sleep-consolidation-resolvent/']];
  const vps = [['desktop', 1440, 900], ['mobile', 390, 844]];
  const b = await chromium.launch({ executablePath: '/usr/bin/chromium' });
  const report = [];
  for (const [name, path] of pages) for (const [vn, w, h] of vps) {
    const ctx = await b.newContext({ viewport: { width: w, height: h }, deviceScaleFactor: vn === 'mobile' ? 2 : 1 });
    const p = await ctx.newPage();
    const bad = [], cons = [];
    p.on('response', r => { if (r.status() >= 400) bad.push(r.status() + ' ' + r.url()); });
    p.on('requestfailed', r => bad.push('FAILED ' + r.url() + ' ' + (r.failure() || {}).errorText));
    p.on('console', m => { if (m.type() === 'error') cons.push(m.text()); });
    p.on('pageerror', e => cons.push('pageerror ' + e.message));
    await p.goto(base + path, { waitUntil: 'networkidle' });
    await p.evaluate(() => document.fonts.ready);
    // scroll through to trigger lazy images
    await p.evaluate(() => document.querySelectorAll('img[loading=lazy]').forEach(i => i.loading = 'eager'));
    await p.evaluate(async () => { const H = document.documentElement.scrollHeight; for (let y = 0; y < H; y += 700) { window.scrollTo({top: y, behavior: 'instant'}); await new Promise(r => setTimeout(r, 40)); } window.scrollTo({top: 0, behavior: 'instant'}); });
    await p.waitForLoadState('networkidle');
    await p.waitForTimeout(600);
    const r = await p.evaluate(() => {
      const de = document.documentElement, vw = de.clientWidth; de.style.overflowX = 'visible'; document.body.style.overflowX = 'visible'; const trueSW = de.scrollWidth; de.style.overflowX = ''; document.body.style.overflowX = '';
      const scrollable = el => { for (let e = el.parentElement; e; e = e.parentElement) { const cs = getComputedStyle(e); if (/(auto|scroll|hidden|clip)/.test(cs.overflowX) && e !== document.body && e !== de) return true; } return false; };
      const over = [];
      for (const el of document.querySelectorAll('body *')) {
        const rc = el.getBoundingClientRect();
        if (rc.width === 0 || rc.height === 0) continue;
        if ((rc.right > vw + 1 || rc.left < -1) && !scrollable(el) && getComputedStyle(el).position !== 'fixed') over.push(el.tagName + '.' + el.className + ' ' + Math.round(rc.left) + '..' + Math.round(rc.right));
      }
      const imgs = [...document.images].map(i => ({ src: i.getAttribute('src'), ok: i.complete && i.naturalWidth > 0 }));
      const art = document.querySelector('#paper');
      let leaks = [];
      if (art) {
        const tw = document.createTreeWalker(art, NodeFilter.SHOW_TEXT, { acceptNode: n => n.parentElement.closest('.katex, code, script, style') ? NodeFilter.FILTER_REJECT : NodeFilter.FILTER_ACCEPT });
        for (let n; (n = tw.nextNode());) { const t = n.nodeValue; if (/\$|\\[A-Za-z]+|\\\(|\\\[/.test(t)) leaks.push(t.trim().slice(0, 80)); }
      }
      return {
        scrollW: Math.max(de.scrollWidth, trueSW), vw, hOverflow: Math.max(de.scrollWidth, trueSW) > vw, over: over.slice(0, 8), nOver: over.length,
        imgs, badImgs: imgs.filter(i => !i.ok).map(i => i.src),
        katex: document.querySelectorAll('.katex').length, katexErr: document.querySelectorAll('.katex-error').length,
        leaks: leaks.slice(0, 8), nLeaks: leaks.length, height: de.scrollHeight,
        svgImgs: imgs.filter(i => /\.svg$/.test(i.src || '')).length,
      };
    });
    const shot = `${out}/${name}_${vn}.png`;
    if (name === 'value-brake' || name === 'sleep') {
      await p.screenshot({ path: shot });
      if (name === 'value-brake') {
        for (const [tag, sel] of [['theorem', '.theorem'], ['table', '#tab-3'], ['figure', '#fig-2'], ['refs', '#references']]) {
          await p.evaluate(s => { const e = document.querySelector(s); window.scrollTo({top: e.getBoundingClientRect().top + scrollY - 90, behavior: 'instant'}); }, sel);
          await p.waitForTimeout(700);
          await p.screenshot({ path: `${out}/${name}_${vn}_${tag}.png` });
        }
      }
    } else {
      await p.screenshot({ path: shot, fullPage: true });
    }
    report.push({ page: name, vp: vn, ...r, imgs: undefined, bad, cons });
    await ctx.close();
  }
  await b.close();
  console.log(JSON.stringify(report, null, 1));
})();
