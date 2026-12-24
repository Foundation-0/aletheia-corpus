const { chromium } = require('[REDACTED_SECRET:unix_home_path]/.local/share/mise/installs/playwright/latest/node_modules/playwright');
(async () => {
  const b = await chromium.launch({ executablePath: '/usr/bin/chromium' });
  const p = await b.newPage({ viewport: { width: 390, height: 844 } });
  await p.goto('http://127.0.0.1:8765/paper/value-brake-bit-allocation/', { waitUntil: 'networkidle' });
  await p.waitForTimeout(800);
  const r = await p.evaluate(async () => {
    const vw = document.documentElement.clientWidth, out = [];
    for (const el of document.querySelectorAll('body *')) { const rc = el.getBoundingClientRect(); if (rc.right > vw + 1 && rc.width > 0) { const par = el.parentElement.getBoundingClientRect(); if (par.right <= vw + 1) out.push(el.tagName + '.' + el.className + ' w=' + Math.round(rc.width) + ' right=' + Math.round(rc.right) + ' parent=' + el.parentElement.tagName + '.' + el.parentElement.className); } }
    const im = document.querySelector('#fig-1 img'); im.loading = 'eager';
    await new Promise(r => setTimeout(r, 1000));
    return { out: out.slice(0, 15), img: [im.complete, im.naturalWidth, im.currentSrc] };
  });
  console.log(JSON.stringify(r, null, 1));
  await b.close();
})();
