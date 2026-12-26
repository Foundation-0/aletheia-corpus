const { chromium } = require('[REDACTED_SECRET:unix_home_path]/.local/share/mise/installs/playwright/latest/node_modules/playwright');
(async () => {
  const b = await chromium.launch({ executablePath: '/usr/bin/chromium' });
  const p = await b.newPage({ viewport: { width: 390, height: 844 }, deviceScaleFactor: 2 });
  await p.goto('http://127.0.0.1:8765/paper/value-brake-bit-allocation/', { waitUntil: 'networkidle' });
  await p.evaluate(async () => { const H = document.documentElement.scrollHeight; for (let y = 0; y < H; y += 700) { window.scrollTo(0, y); await new Promise(r => setTimeout(r, 40)); } window.scrollTo(0, 0); });
  await p.waitForTimeout(600);
  const r = await p.evaluate(() => {
    const de = document.documentElement; de.style.overflowX = 'visible'; document.body.style.overflowX = 'visible';
    const vw = de.clientWidth, out = [];
    const clipped = el => { for (let e = el.parentElement; e && e !== document.body; e = e.parentElement) { if (getComputedStyle(e).overflowX !== 'visible') return true; } return false; };
    for (const el of document.querySelectorAll('body *')) { const rc = el.getBoundingClientRect(); if (rc.right > vw + 1 && rc.width > 0 && !clipped(el)) out.push(el.tagName + '#' + el.id + '.' + el.className + ' ' + getComputedStyle(el).position + ' x=' + Math.round(rc.left) + '..' + Math.round(rc.right)); }
    return { sw: de.scrollWidth, out };
  });
  console.log(JSON.stringify(r, null, 1));
  await b.close();
})();
