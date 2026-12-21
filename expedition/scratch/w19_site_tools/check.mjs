import puppeteer from 'puppeteer-core';
import fs from 'fs';
const [,, base, outdir, ogOut] = process.argv;
const pages = ['', 'paper/', 'paper/value-brake-bit-allocation/', 'paper/sleep-consolidation-resolvent/'];
const names = ['home', 'papers', 'value-brake', 'sleep'];
const vps = {desktop: {width: 1440, height: 900}, mobile: {width: 390, height: 844, isMobile: true, hasTouch: true, deviceScaleFactor: 2}};
const browser = await puppeteer.launch({executablePath: '/usr/bin/chromium', args: ['--no-sandbox', '--hide-scrollbars']});
const report = {pages: [], links: {checked: 0, broken: []}};
const linkSet = new Map();
if (ogOut) {
  const p = await browser.newPage(); await p.setViewport({width: 1200, height: 630});
  await p.goto(base + 'social/card.html#value-brake', {waitUntil: 'networkidle0'}); await new Promise(r => setTimeout(r, 800));
  await p.screenshot({path: ogOut, type: 'jpeg', quality: 88}); await p.close();
}
for (let i = 0; i < pages.length; i++) for (const [vn, vp] of Object.entries(vps)) {
  const page = await browser.newPage(); await page.setViewport(vp);
  const errs = [], bad = [], failed = [];
  page.on('console', m => { if (m.type() === 'error') errs.push(m.text()); });
  page.on('pageerror', e => errs.push(String(e)));
  page.on('response', r => { if (r.status() >= 400) bad.push(r.status() + ' ' + r.url()); });
  page.on('requestfailed', r => failed.push(r.url() + ' ' + (r.failure()||{}).errorText));
  await page.goto(base + pages[i], {waitUntil: 'networkidle0', timeout: 60000});
  await page.evaluate(async () => { for (const im of document.images) im.loading = 'eager'; for (let y = 0; y < document.body.scrollHeight; y += 600) { window.scrollTo(0, y); await new Promise(r => setTimeout(r, 30)); } window.scrollTo(0, 0); });
  await page.waitForNetworkIdle({idleTime: 500, timeout: 30000}).catch(() => {});
  await new Promise(r => setTimeout(r, 1500));
  const r = await page.evaluate(() => {
    const W = document.documentElement.clientWidth;
    const over = [...document.querySelectorAll('body *')].filter(e => { const b = e.getBoundingClientRect(); if (b.width === 0) return false; let p = e; while (p && p !== document.body) { const cs = getComputedStyle(p); if (/(auto|scroll|hidden|clip)/.test(cs.overflowX) && p !== e) return false; p = p.parentElement; } return b.right > W + 1 || b.left < -1; }).slice(0, 5).map(e => e.tagName + '.' + e.className + ' ' + Math.round(e.getBoundingClientRect().right));
    const imgs = [...document.images].filter(im => !(im.complete && im.naturalWidth > 0)).map(im => im.src);
    const art = document.querySelector('#paper');
    let raw = 0, rawEx = [];
    if (art) { const tw = document.createTreeWalker(art, NodeFilter.SHOW_TEXT); let n; while ((n = tw.nextNode())) { if (n.parentElement.closest('.katex, code, pre, script')) continue; const t = n.textContent; if (/\$|\\\(|\\\[|\\[a-zA-Z]{2,}/.test(t)) { raw++; if (rawEx.length < 3) rawEx.push(t.slice(0, 80)); } } }
    return {scrollW: document.documentElement.scrollWidth, W, over, imgs, katex: document.querySelectorAll('.katex').length, katexErr: document.querySelectorAll('.katex-error').length, raw, rawEx,
      links: [...document.querySelectorAll('a[href]')].map(a => a.href), ids: [...document.querySelectorAll('[id]')].map(e => e.id)};
  });
  const shot = `${outdir}/${names[i]}_${vn}.png`;
  await page.screenshot({path: shot, fullPage: vn === 'mobile' && names[i] !== 'value-brake' && names[i] !== 'sleep' ? true : false});
  if (names[i] === 'home') { const el = await page.$('#paper'); if (el) await el.screenshot({path: `${outdir}/home_${vn}_paper-band.png`}); }
  if (names[i] === 'value-brake') { for (const f of ['fig-5', 'fig-6']) { const el = await page.$('#' + f); if (el) { await el.scrollIntoView(); await new Promise(r => setTimeout(r, 300)); await el.screenshot({path: `${outdir}/value-brake_${vn}_${f}.png`}); } } }
  report.pages.push({page: names[i], vp: vn, overflow: r.scrollW > r.W ? r.scrollW - r.W : 0, overEls: r.over, brokenImgs: r.imgs, katex: r.katex, katexErr: r.katexErr, rawTex: r.raw, rawEx: r.rawEx, consoleErr: errs, http4xx: bad, failed});
  if (vn === 'desktop') { linkSet.set(base + pages[i], new Set(r.ids)); for (const l of r.links) if (l.startsWith(base)) linkSet.set(l, linkSet.get(l) || null); }
  await page.close();
}
// link check
const idCache = new Map([...linkSet].filter(([k, v]) => v).map(([k, v]) => [k.split('#')[0], v]));
for (const l of linkSet.keys()) {
  const [u, frag] = l.split('#'); report.links.checked++;
  const res = await fetch(u); if (res.status >= 400) { report.links.broken.push(res.status + ' ' + l); continue; }
  if (frag) { let ids = idCache.get(u); if (!ids) { const t = await res.text(); ids = new Set([...t.matchAll(/\sid="([^"]+)"/g)].map(m => m[1])); idCache.set(u, ids); } if (!ids.has(decodeURIComponent(frag))) report.links.broken.push('anchor ' + l); }
}
await browser.close();
console.log(JSON.stringify(report, null, 1));
