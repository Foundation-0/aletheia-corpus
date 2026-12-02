/* Text effects: bring headings to life.
 *
 * Mark an element with data-effect="<name>" and it animates when it scrolls
 * into view, then reacts to the pointer. Every effect is self-contained and
 * needs no asset; without JS or under prefers-reduced-motion the finished text
 * is what renders.
 *
 *   Hand-drawn marks (generated to fit the words; hover redraws them)
 *     strike      a marker line through the words
 *     underline   a marker line under the words
 *     underline-thick  one thick, single stroke of a broad marker under the words
 *     bubble      a wobbly speech bubble around the words
 *     scribble    scratched-out, diagonal scribbles over the last part
 *     rays        short dashes radiating around the words, like the rays
 *                 round a sketched sun
 *     contour     a hand-drawn outline that follows the silhouette of the
 *                 letters at a small distance
 *     draw        an existing <img src="…svg"> mark, drawn stroke by stroke
 *     marker      a highlighter sweep behind the words in a brand color
 *                 (data-fx-color="sage|teal|forest|ink", default sage)
 *     circle      a loop round the words, like circling one on paper (Who, Face)
 *     box         a rectangle in one stroke, corners overshooting (Shapes)
 *     focus       four corner brackets, a camera finding its subject (Eye)
 *     ticks       a rule under the words with a tick at every word edge,
 *                 like word timestamps (Align)
 *     wave        a waveform under the words (Ear, Clear)
 *     redact      a marker bar over the words; hover lifts it for a moment (Redact)
 *     cut         dashed trim lines either side of the words, in and out points (Clips)
 *     question    a scribbled question mark after the words, a little tilted (Who)
 *
 *   Type treatments
 *     blur        out of focus, breathes while idle, sharpens near the pointer
 *     noise       film grain inside the glyphs, agitated by the pointer
 *     pixelate    resolves from coarse blocks; the pointer re-pixelates.
 *                 With data-fx-hold it stays pixelated (a censored part of a
 *                 word); hover resolves it, leaving pixelates it again
 *     outline     stroke first, the ink pours in; hover drains it
 *     pulse       a filled, faint copy beats behind the words like a heart (Emo)
 *     wipe        an eraser sweeps the words away and they come back (Clear)
 *     dissolve    the ink breaks into grains that drift off, then settle back (Clear, Redact)
 *     speak       a fast wipe whose leading edge is a live waveform; the letters
 *                 appear as the wave passes over them (Voz)
 *
 * Optional: data-fx-delay="ms"; data-fx-stroke="0.05" (or --fx-stroke in CSS)
 * sets a mark's stroke width in em, overriding the effect's default. Other
 * tunables are the --fx-* variables in css/components/effects.css
 * (section "text effects") so designers can tune them without touching this.
 * data-fx="hover" on <html> makes every effect idle until the pointer arrives:
 * marks render finished, the canvas treatments and the heartbeat wait, nothing
 * plays on scroll-in. The guide uses it; a product page leaves it off.
 * window.DALEffects.register(name, fn) adds a new one. */
(function () {
  'use strict';
  var reduce = window.matchMedia('(prefers-reduced-motion: reduce)').matches;
  var fine = window.matchMedia('(hover: hover) and (pointer: fine)').matches;
  var hoverOnly = document.documentElement.getAttribute('data-fx') === 'hover';
  var DPR = Math.min(2, window.devicePixelRatio || 1);
  var SVGNS = 'http://www.w3.org/2000/svg';

  function cssNum(el, name, fallback) {
    var v = parseFloat(getComputedStyle(el).getPropertyValue(name));
    return isNaN(v) ? fallback : v;
  }
  function rng(seed) { return function () { seed = (seed * 9301 + 49297) % 233280; return seed / 233280; }; }

  // ---- reveal on scroll ---------------------------------------------------
  var io = 'IntersectionObserver' in window
    ? new IntersectionObserver(function (entries) {
        entries.forEach(function (en) {
          var el = en.target;
          if (en.isIntersecting) {
            if (el.__fxReveal) { var run = el.__fxReveal; el.__fxReveal = null; setTimeout(run, parseInt(el.getAttribute('data-fx-delay') || '0', 10)); }
            if (el.__fxVisible) el.__fxVisible(true);
          } else if (el.__fxVisible) el.__fxVisible(false);
        });
      }, { rootMargin: '0px 0px -10% 0px', threshold: 0.15 })
    : null;
  function onReveal(el, run) { el.__fxReveal = run; if (io) io.observe(el); else run(); }
  function onVisible(el, fn) { el.__fxVisible = fn; if (io) io.observe(el); else fn(true); }

  // ---- shared: draw SVG strokes like a pen ---------------------------------
  function prepareStrokes(svg) {
    var items = [], total = 0;
    svg.querySelectorAll('path, line, polyline, circle, ellipse').forEach(function (p) {
      var len = 0;
      try { len = p.getTotalLength(); } catch (e) {}
      if (!len) return;
      p.style.strokeDasharray = len + ' ' + len;
      p.style.strokeDashoffset = len;
      items.push({ el: p, len: len, at: total });
      total += len;
    });
    return { items: items, total: total };
  }
  function drawStrokes(svg, meta) {
    var perPx = cssNum(svg, '--fx-draw-ms-per-100px', 90);
    var dur = Math.min(2600, Math.max(450, meta.total / 100 * perPx));
    meta.items.forEach(function (it) {
      var d = dur * (it.len / meta.total), delay = dur * (it.at / meta.total);
      it.el.style.transition = 'none';
      it.el.style.strokeDashoffset = it.len;
      void it.el.getBoundingClientRect();
      it.el.style.transition = 'stroke-dashoffset ' + d + 'ms cubic-bezier(0.45, 0, 0.2, 1) ' + delay + 'ms';
      it.el.style.strokeDashoffset = 0;
    });
    svg.classList.add('is-drawn');
    return dur;
  }
  function finishStrokes(meta) { meta.items.forEach(function (it) { it.el.style.strokeDashoffset = 0; }); }
  // reveal + hover-replay wiring shared by every drawn mark
  function liveStrokes(host, svg, getMeta) {
    if (reduce) { finishStrokes(getMeta()); return; }
    if (hoverOnly) finishStrokes(getMeta()); else onReveal(host, function () { drawStrokes(svg, getMeta()); });
    if (fine) {
      var busy = 0;
      host.addEventListener('pointerenter', function () {
        if (busy > Date.now()) return;
        busy = Date.now() + drawStrokes(svg, getMeta());
      });
    }
  }
  // Re-run `fn` whenever the host's box changes: web font swap, wrap, resize.
  // The site loads its fonts through a print-media stylesheet, so fonts.ready
  // can resolve before the swap; a short poll after init covers that gap.
  // One shared poll and one ResizeObserver for every host, not one per host.
  var watched = [], watchPoll = 0, watchRO = 'ResizeObserver' in window ? new ResizeObserver(function (entries) { entries.forEach(function (en) { var w = en.target.__fxWatch; if (w) w.check(); }); }) : null;
  function checkAll() { watched.forEach(function (w) { w.check(); }); }
  function watchSize(host, fn) {
    var w = { last: host.offsetWidth + 'x' + host.offsetHeight, check: function () { var now = host.offsetWidth + 'x' + host.offsetHeight; if (now !== w.last) { w.last = now; fn(); } } };
    host.__fxWatch = w; watched.push(w);
    if (watchRO) watchRO.observe(host);
    if (watched.length > 1) return;                       // the shared hooks below are set up once
    if (document.fonts) {
      if (document.fonts.ready) document.fonts.ready.then(checkAll);
      document.fonts.addEventListener && document.fonts.addEventListener('loadingdone', checkAll);
    }
    var n = 0; watchPoll = setInterval(function () { checkAll(); if (++n > 24) clearInterval(watchPoll); }, 250);
    if (!watchRO) window.addEventListener('resize', checkAll);
  }

  // an SVG overlay the size of the host, holding one generated path. With a
  // `play` function the mark is not pen-drawn: play(svg) runs on reveal and on
  // hover instead (the ticks slide in, for instance).
  function overlay(host, name, build, play) {
    host.classList.add('fx-host', 'fx-host--' + name);
    var svg = document.createElementNS(SVGNS, 'svg');
    svg.setAttribute('class', 'fx-svg fx-mark fx-mark--' + name);
    svg.setAttribute('aria-hidden', 'true');
    host.appendChild(svg);
    var meta;
    function layout() {
      // an inline host that wraps spans several lines; the mark follows the last one
      svg.style.display = 'none';
      var rects = host.getClientRects(), hostBox = host.getBoundingClientRect(), ox = 0, oy = 0;
      var w = host.offsetWidth, h = host.offsetHeight;
      svg.style.display = '';
      if (rects.length > 1) {
        var last = rects[rects.length - 1];
        ox = last.left - hostBox.left; oy = last.top - hostBox.top; w = last.width; h = last.height;
      }
      while (svg.firstChild) svg.removeChild(svg.firstChild);
      var box = build(w, h, svg);          // returns {x, y, w, h} of the overlay in host px
      svg.setAttribute('viewBox', box.x + ' ' + box.y + ' ' + box.w + ' ' + box.h);
      svg.style.left = (box.x + ox) + 'px'; svg.style.top = (box.y + oy) + 'px';
      svg.style.width = box.w + 'px'; svg.style.height = box.h + 'px';
      if (play) return;
      var drawn = svg.classList.contains('is-drawn');
      meta = prepareStrokes(svg);
      if (reduce || drawn) finishStrokes(meta);
    }
    layout();
    // the words move when the web font lands or the line wraps: follow them
    var t; function relayout() { clearTimeout(t); t = setTimeout(layout, 60); }
    watchSize(host, relayout);
    if (play) {
      if (reduce) return;
      if (!hoverOnly) onReveal(host, function () { play(svg); });
      if (fine) host.addEventListener('pointerenter', function () { play(svg); });
      return;
    }
    liveStrokes(host, svg, function () { return meta; });
  }
  // Stroke width for a mark: --fx-stroke (em) on the host or its ancestors wins;
  // otherwise the effect's own default, a fraction of the host's height.
  function strokeWidth(host, h, factor, floor) {
    var em = cssNum(host, '--fx-stroke', NaN);
    if (!isNaN(em)) return em * (parseFloat(getComputedStyle(host).fontSize) || h);
    return Math.max(floor || 2, h * factor);
  }
  function pathEl(svg, d, width) {
    var p = document.createElementNS(SVGNS, 'path');
    p.setAttribute('d', d);
    if (width) p.setAttribute('stroke-width', width);
    svg.appendChild(p);
    return p;
  }
  // quadratic smoothing through a point list: every point becomes a control
  // point and the curve passes through the midpoints, so nothing is angular
  function smooth(pts) {
    var d = 'M ' + pts[0][0].toFixed(1) + ' ' + pts[0][1].toFixed(1);
    for (var i = 1; i < pts.length - 1; i++) {
      var mx = (pts[i][0] + pts[i + 1][0]) / 2, my = (pts[i][1] + pts[i + 1][1]) / 2;
      d += ' Q ' + pts[i][0].toFixed(1) + ' ' + pts[i][1].toFixed(1) + ' ' + mx.toFixed(1) + ' ' + my.toFixed(1);
    }
    var l = pts[pts.length - 1];
    return d + ' L ' + l[0].toFixed(1) + ' ' + l[1].toFixed(1);
  }
  // a marker pass from x0 to x1 around baseline y: a slow wave with a slight
  // drift, smoothed, so it moves like a hand rather than a jittered line
  function markerPass(rnd, x0, x1, y, amp, n) {
    var pts = [], phase = rnd() * Math.PI * 2, drift = (rnd() - 0.5) * amp * 1.2;
    for (var i = 0; i <= n; i++) {
      var t = i / n, x = x0 + (x1 - x0) * t;
      var yy = y + drift * (t - 0.5) + Math.sin(t * Math.PI * 1.3 + phase) * amp * 0.7 + (rnd() - 0.5) * amp * 0.35;
      pts.push([x, yy]);
    }
    return smooth(pts);
  }

  // ---- 1. strike ------------------------------------------------------------
  function initStrike(el) {
    overlay(el, 'strike', function (w, h, svg) {
      var rnd = rng(w * 3 + 7), pad = w * 0.06, y = h * 0.48, amp = h * 0.05;
      var d = markerPass(rnd, -pad, w + pad, y, amp, 8) + ' ' + markerPass(rnd, w + pad * 0.6, -pad * 0.4, y + h * 0.05, amp, 8);
      pathEl(svg, d, strokeWidth(el, h, 0.045, 3));
      return { x: -pad, y: 0, w: w + pad * 2, h: h };
    });
  }

  // ---- 2. underline ---------------------------------------------------------
  function initUnderline(el) {
    overlay(el, 'underline', function (w, h, svg) {
      var rnd = rng(w * 7 + 13), y = h * 0.98, amp = h * 0.04;
      // one line across, then the marker doubles back over the last third
      var d = markerPass(rnd, 0, w, y, amp, 7) + ' ' + markerPass(rnd, w + 4, w * 0.62, y + h * 0.035, amp * 0.6, 3);
      pathEl(svg, d, strokeWidth(el, h, 0.035, 2.5));
      return { x: 0, y: 0, w: w, h: h + h * 0.2 };
    });
  }

  // ---- 2b. underline-thick -----------------------------------------------------
  function initUnderlineThick(el) {
    overlay(el, 'underline-thick', function (w, h, svg) {
      var rnd = rng(w * 17 + 5), y = h * 1.02, amp = h * 0.03;
      pathEl(svg, markerPass(rnd, -h * 0.04, w + h * 0.06, y, amp, 6), strokeWidth(el, h, 0.11, 4));
      return { x: -h * 0.1, y: 0, w: w + h * 0.2, h: h + h * 0.25 };
    });
  }

  // ---- 3. bubble ------------------------------------------------------------
  function initBubble(el) {
    overlay(el, 'bubble', function (w, h, svg) {
      var rnd = rng(w + h * 5), px = w * 0.07 + 8, py = h * 0.12 + 4;
      var x0 = -px, y0 = -py, x1 = w + px, y1 = h + py, r = Math.min(h * 0.55, 60);
      function seg(ax, ay, bx, by, n) {   // straight edge with hand tremor
        var s = '';
        for (var i = 1; i <= n; i++) {
          var t = i / n, x = ax + (bx - ax) * t + (rnd() - 0.5) * 3, y = ay + (by - ay) * t + (rnd() - 0.5) * 3;
          s += ' L ' + x.toFixed(1) + ' ' + y.toFixed(1);
        }
        return s;
      }
      var tailX = x0 + r * 1.2;
      var d = 'M ' + (x0 + r) + ' ' + y0
        + seg(x0 + r, y0, x1 - r, y0, 6)
        + ' Q ' + x1 + ' ' + y0 + ' ' + x1 + ' ' + (y0 + r)
        + seg(x1, y0 + r, x1, y1 - r, 3)
        + ' Q ' + x1 + ' ' + y1 + ' ' + (x1 - r) + ' ' + y1
        + seg(x1 - r, y1, tailX + r * 0.9, y1, 5)
        // the tail, bottom-left, like the Figma mark
        + ' L ' + (tailX + r * 0.2) + ' ' + (y1 + h * 0.22) + ' L ' + tailX + ' ' + y1
        + seg(tailX, y1, x0 + r * 0.6, y1, 2)
        + ' Q ' + x0 + ' ' + y1 + ' ' + x0 + ' ' + (y1 - r)
        + seg(x0, y1 - r, x0, y0 + r, 3)
        + ' Q ' + x0 + ' ' + y0 + ' ' + (x0 + r + 6) + ' ' + (y0 + 2);
      pathEl(svg, d, strokeWidth(el, h, 0.04, 3));
      return { x: x0 - 6, y: y0 - 6, w: x1 - x0 + 12, h: y1 - y0 + h * 0.3 };
    });
  }

  // ---- 4. scribble ----------------------------------------------------------
  // A loose, leaning squiggle over the last part of the words, like the Redact
  // mark: diagonal strokes with rounded turns, uneven height, a second
  // lighter pass on top. Points are smoothed with quadratic curves so nothing
  // is a straight line.
  // ---- 4. scribble ----------------------------------------------------------
  // A loose, leaning scribble over the last part of the words, like the Redact
  // mark. One continuous stroke: each pass bows a little (a bulge point mid
  // stroke), the turns are tight, the lean and the reach vary pass to pass.
  function initScribble(el) {
    overlay(el, 'scribble', function (w, h, svg) {
      var rnd = rng(w * 11 + 3);
      var x0 = w * 0.52, x1 = w * 1.06, top = -h * 0.42, bottom = h * 1.18;
      var n = Math.max(7, Math.round((x1 - x0) / (h * 0.24)));
      var span = (x1 - x0) / n, pts = [], prev = null;
      for (var i = 0; i <= n; i++) {
        var t = i / n, reach = 1 - 0.25 * t * t;
        var lean = h * (0.2 + rnd() * 0.25);
        var x = x0 + span * i + (rnd() - 0.5) * span * 0.4 + (i % 2 ? lean : 0);
        var y = i % 2 === 0
          ? bottom - (1 - reach) * h * 0.3 - rnd() * h * 0.12
          : top + (1 - reach) * h * 0.4 + rnd() * h * 0.12;
        var v = [x, y];
        if (prev) {
          // bow the stroke: a bulge point off the straight line between turns
          var mx = (prev[0] + v[0]) / 2, my = (prev[1] + v[1]) / 2;
          var dx = v[0] - prev[0], dy = v[1] - prev[1], len = Math.hypot(dx, dy) || 1;
          var bow = (rnd() - 0.5) * h * 0.42;
          pts.push([mx - dy / len * bow, my + dx / len * bow]);
          // tight turn: come in close to the vertex and leave close to it
          pts.push([v[0] - dx / len * h * 0.04, v[1] - dy / len * h * 0.04]);
          pts.push(v);
        } else pts.push(v);
        prev = v;
      }
      pathEl(svg, smooth(pts), strokeWidth(el, h, 0.06, 3));
      return { x: x0 - 12, y: top - 8, w: x1 - x0 + h * 0.7, h: bottom - top + 16 };
    });
  }

  // ---- 4b. rays ---------------------------------------------------------------
  // Dashes radiate from a rounded box around the words, each one its own
  // stroke so they appear in sequence, clockwise from the top left. Length,
  // angle and spacing carry a little hand tremor.
  function initRays(el) {
    overlay(el, 'rays', function (w, h, svg) {
      var rnd = rng(w * 13 + h * 3);
      var gap = h * 0.22, len = h * 0.26, r = h * 0.5;                // gap to the text, ray length, corner radius
      var x0 = -gap, y0 = -gap, x1 = w + gap, y1 = h + gap;          // the box the rays start from
      var perim = 2 * (x1 - x0 - 2 * r) + 2 * (y1 - y0 - 2 * r) + 2 * Math.PI * r;
      var n = Math.max(10, Math.round(perim / (h * 0.42)));
      // walk the rounded box clockwise from the top-left corner
      function at(d) {
        var sw = x1 - x0 - 2 * r, sh = y1 - y0 - 2 * r, q = Math.PI * r / 2;
        var segs = [
          { l: sw, f: function (t) { return [x0 + r + sw * t, y0, 0, -1]; } },
          { l: q,  f: function (t) { var a = -Math.PI / 2 + t * Math.PI / 2; return [x1 - r + Math.cos(a) * r, y0 + r + Math.sin(a) * r, Math.cos(a), Math.sin(a)]; } },
          { l: sh, f: function (t) { return [x1, y0 + r + sh * t, 1, 0]; } },
          { l: q,  f: function (t) { var a = t * Math.PI / 2; return [x1 - r + Math.cos(a) * r, y1 - r + Math.sin(a) * r, Math.cos(a), Math.sin(a)]; } },
          { l: sw, f: function (t) { return [x1 - r - sw * t, y1, 0, 1]; } },
          { l: q,  f: function (t) { var a = Math.PI / 2 + t * Math.PI / 2; return [x0 + r + Math.cos(a) * r, y1 - r + Math.sin(a) * r, Math.cos(a), Math.sin(a)]; } },
          { l: sh, f: function (t) { return [x0, y1 - r - sh * t, -1, 0]; } },
          { l: q,  f: function (t) { var a = Math.PI + t * Math.PI / 2; return [x0 + r + Math.cos(a) * r, y0 + r + Math.sin(a) * r, Math.cos(a), Math.sin(a)]; } },
        ];
        for (var i = 0; i < segs.length; i++) { if (d <= segs[i].l) return segs[i].f(d / segs[i].l); d -= segs[i].l; }
        return segs[0].f(0);
      }
      var width = strokeWidth(el, h, 0.045, 2.5);
      for (var i = 0; i < n; i++) {
        var p = at(((i + 0.5) / n + (rnd() - 0.5) * 0.25 / n) * perim);
        var L = len * (0.7 + rnd() * 0.6), tilt = (rnd() - 0.5) * 0.35;
        var c = Math.cos(tilt), sn = Math.sin(tilt);
        var dx = p[2] * c - p[3] * sn, dy = p[2] * sn + p[3] * c;      // outward normal with a little tilt
        var sx = p[0] + dx * 2, sy = p[1] + dy * 2;
        pathEl(svg, 'M ' + sx.toFixed(1) + ' ' + sy.toFixed(1) + ' L ' + (sx + dx * L).toFixed(1) + ' ' + (sy + dy * L).toFixed(1), width);
      }
      var pad = gap + len + 8;
      return { x: -pad, y: -pad, w: w + pad * 2, h: h + pad * 2 };
    });
  }

  // ---- 4c. contour ------------------------------------------------------------
  // The words are rendered to a small canvas, the silhouette is dilated by
  // --fx-contour-gap (em) and its outer boundary traced (Moore neighbor
  // tracing on the thresholded alpha), resampled, given a little tremor and
  // smoothed. Each connected shape gets its own stroke.
  function traceBoundary(mask, W, H) {
    var seen = new Uint8Array(W * H), loops = [];
    var DIRS = [[1, 0], [1, 1], [0, 1], [-1, 1], [-1, 0], [-1, -1], [0, -1], [1, -1]];
    function at(x, y) { return x >= 0 && y >= 0 && x < W && y < H && mask[y * W + x]; }
    for (var y = 0; y < H; y++) for (var x = 0; x < W; x++) {
      if (!mask[y * W + x] || seen[y * W + x] || at(x - 1, y)) continue;
      // start on a left edge; walk clockwise keeping the shape on the right
      var sx = x, sy = y, cx = x, cy = y, dir = 6, pts = [], guard = W * H * 4;
      do {
        pts.push([cx, cy]); seen[cy * W + cx] = 1;
        var found = false;
        for (var k = 0; k < 8; k++) {
          var d = (dir + 6 + k) % 8, nx = cx + DIRS[d][0], ny = cy + DIRS[d][1];   // start looking back-left
          if (at(nx, ny)) { cx = nx; cy = ny; dir = d; found = true; break; }
        }
        if (!found) break;
      } while ((cx !== sx || cy !== sy) && --guard > 0);
      if (pts.length > 12) loops.push(pts);
      // flood the component so its inner edges are not traced again
      var stack = [[x, y]];
      while (stack.length) {
        var q = stack.pop(), qx = q[0], qy = q[1];
        if (!at(qx, qy) || seen[qy * W + qx] === 2) continue;
        seen[qy * W + qx] = 2;
        stack.push([qx + 1, qy], [qx - 1, qy], [qx, qy + 1], [qx, qy - 1]);
      }
    }
    return loops;
  }
  function initContour(el) {
    el.classList.add('fx-host', 'fx-host--contour');
    var svg = document.createElementNS(SVGNS, 'svg');
    svg.setAttribute('class', 'fx-svg fx-mark fx-mark--contour');
    svg.setAttribute('aria-hidden', 'true');
    el.appendChild(svg);
    var meta = { items: [], total: 0 };
    var off = document.createElement('canvas'), o = off.getContext('2d', { willReadFrequently: true });
    function layout() {
      while (svg.firstChild) svg.removeChild(svg.firstChild);
      var cs = getComputedStyle(el), fs = parseFloat(cs.fontSize) || 48;
      var gap = cssNum(el, '--fx-contour-gap', 0.18) * fs, pad = gap * 2 + 8;
      var box = el.getBoundingClientRect(), lines = lineBoxes(el);
      if (!lines.length) return;
      var S = Math.min(1, 160 / fs);                             // trace at a modest resolution: smoother, cheaper
      var W = Math.ceil((box.width + pad * 2) * S), H = Math.ceil((box.height + pad * 2) * S);
      off.width = W; off.height = H;
      o.setTransform(S, 0, 0, S, pad * S, pad * S);
      o.clearRect(-pad, -pad, W / S, H / S);
      o.font = cs.fontStyle + ' ' + cs.fontWeight + ' ' + cs.fontSize + '/' + cs.lineHeight + ' ' + cs.fontFamily;
      o.fillStyle = '#000'; o.textBaseline = 'alphabetic';
      if ('letterSpacing' in o) o.letterSpacing = cs.letterSpacing;
      // dilate: a fat stroke round the glyphs is the silhouette pushed out by gap
      o.lineJoin = 'round'; o.lineWidth = gap * 2; o.strokeStyle = '#000';
      lines.forEach(function (l) {
        var yy = l.top - box.top + baselineIn(o, l.text, l.bottom - l.top), xx = l.left - box.left;
        o.strokeText(l.text, xx, yy); o.fillText(l.text, xx, yy);
      });
      var d = o.getImageData(0, 0, W, H).data, mask = new Uint8Array(W * H);
      for (var i = 0; i < mask.length; i++) mask[i] = d[i * 4 + 3] > 96 ? 1 : 0;
      var loops = traceBoundary(mask, W, H), rnd = rng(W * 3 + H);
      svg.setAttribute('viewBox', -pad + ' ' + -pad + ' ' + (W / S) + ' ' + (H / S));
      svg.style.left = -pad + 'px'; svg.style.top = -pad + 'px'; svg.style.width = (W / S) + 'px'; svg.style.height = (H / S) + 'px';
      loops.forEach(function (loop) {
        var step = Math.max(3, Math.round(loop.length / 90)), pts = [];   // resample to ~90 points a loop
        for (var k = 0; k < loop.length; k += step) {
          var p = loop[k], jitter = fs * 0.012;
          pts.push([p[0] / S - pad + (rnd() - 0.5) * jitter, p[1] / S - pad + (rnd() - 0.5) * jitter]);
        }
        pts.push(pts[0], pts[1]);                                // close the loop through the smoothing
        pathEl(svg, smooth(pts), strokeWidth(el, fs, 0.045, 2.5));
      });
      var drawn = svg.classList.contains('is-drawn');
      meta = prepareStrokes(svg);
      if (reduce || drawn) finishStrokes(meta);
    }
    var ready = document.fonts && document.fonts.ready ? document.fonts.ready : Promise.resolve();
    ready.then(function () {
      layout();
      var t; function relayout() { clearTimeout(t); t = setTimeout(layout, 60); }
      watchSize(el, relayout);
      liveStrokes(el, svg, function () { return meta; });
    });
  }

  // ---- 5. draw (an existing SVG asset) --------------------------------------
  function initDraw(img) {
    var src = img.getAttribute('src');
    if (!src) return;
    fetch(src).then(function (r) { return r.text(); }).then(function (text) {
      var svg = new DOMParser().parseFromString(text, 'image/svg+xml').documentElement;
      if (!svg || svg.nodeName !== 'svg') return;
      svg = document.importNode(svg, true);
      svg.setAttribute('class', (img.className || '') + ' fx-svg');
      svg.setAttribute('aria-hidden', 'true');
      svg.removeAttribute('width'); svg.removeAttribute('height');
      // the export hard-codes ink or cream; the mark should take the color of the text it sits on
      svg.removeAttribute('stroke'); svg.removeAttribute('fill');
      svg.querySelectorAll('[stroke]').forEach(function (el) { el.removeAttribute('stroke'); });
      svg.style.cssText = img.style.cssText;
      img.replaceWith(svg);
      var meta = prepareStrokes(svg);
      if (!meta.total) return;
      var host = svg.closest('[data-fx-host]') || svg.parentElement;
      liveStrokes(host || svg, svg, function () { return meta; });
    }).catch(function () { /* keep the <img> */ });
  }

  // ---- 5b. marker -----------------------------------------------------------
  // A highlighter stroke behind the words: one thick, slightly tilted pass
  // with round caps, drawn left to right, in a brand color. The host gets
  // its own stacking context so the stroke sits under the text.
  function initMarker(el) {
    overlay(el, 'marker', function (w, h, svg) {
      var rnd = rng(w * 5 + h), y = h * 0.55, amp = h * 0.05, over = h * 0.18;
      var d = markerPass(rnd, -over, w + over, y, amp, 6);
      var p = pathEl(svg, d, strokeWidth(el, h, 0.78, 8));
      p.setAttribute('class', 'fx-marker-ink');
      return { x: -over - h * 0.4, y: 0, w: w + over * 2 + h * 0.8, h: h };
    });
    var color = el.getAttribute('data-fx-color');
    if (color) el.style.setProperty('--fx-marker', 'var(--color-' + color + ')');
  }

  // Where the baseline sits inside a line box: the box is centered on the
  // font's content area, so the baseline is the ascent below the top of that
  // area. Falls back to a guess where the metrics are missing.
  function baselineIn(ctx, text, lineHeight) {
    var m = ctx.measureText(text), asc = m.fontBoundingBoxAscent, desc = m.fontBoundingBoxDescent;
    return asc != null && desc != null ? (lineHeight - (asc + desc)) / 2 + asc : lineHeight * 0.78;
  }
  // straight segments through a point list, for shapes that should stay angular
  function poly(pts) {
    return pts.map(function (p, i) { return (i ? ' L ' : 'M ') + p[0].toFixed(1) + ' ' + p[1].toFixed(1); }).join('');
  }
  // the words of a host as rects relative to its last line's left edge
  function wordRects(el) {
    var rects = el.getClientRects(), line = rects[rects.length - 1] || el.getBoundingClientRect(), out = [];
    var walker = document.createTreeWalker(el, NodeFilter.SHOW_TEXT), node, range = document.createRange();
    while ((node = walker.nextNode())) {
      if (node.parentElement.closest('svg, canvas, .fx-pulse-ring')) continue;
      var re = /\S+/g, m;
      while ((m = re.exec(node.nodeValue))) {
        range.setStart(node, m.index); range.setEnd(node, m.index + m[0].length);
        var r = range.getBoundingClientRect();
        if (r.width && Math.abs(r.top - line.top) < r.height * 0.5) out.push({ left: r.left - line.left, right: r.right - line.left });
      }
    }
    return out;
  }

  // ---- shared: canvas over the text, line boxes measured off the layout -----
  function lineBoxes(el) {
    var lines = [], walker = document.createTreeWalker(el, NodeFilter.SHOW_TEXT), node, range = document.createRange();
    while ((node = walker.nextNode())) {
      if (node.parentElement.closest('svg, canvas, .fx-pulse-ring')) continue;
      var text = node.nodeValue, re = /\S+/g, m;
      while ((m = re.exec(text))) {
        range.setStart(node, m.index); range.setEnd(node, m.index + m[0].length);
        var rect = range.getBoundingClientRect();
        if (!rect.width) continue;
        var last = lines[lines.length - 1];
        if (last && Math.abs(last.top - rect.top) < rect.height * 0.5) {
          last.text += ' ' + m[0]; last.right = rect.right; last.bottom = Math.max(last.bottom, rect.bottom);
        } else lines.push({ text: m[0], left: rect.left, top: rect.top, right: rect.right, bottom: rect.bottom });
      }
    }
    return lines;
  }
  function textCanvas(el, name) {
    el.classList.add('fx-' + name);
    var canvas = document.createElement('canvas');
    canvas.className = 'fx-canvas';
    canvas.setAttribute('aria-hidden', 'true');
    el.appendChild(canvas);
    var t = { el: el, canvas: canvas, ctx: canvas.getContext('2d'), showing: false };
    t.measure = function () {
      var cs = getComputedStyle(el);
      t.font = cs.fontStyle + ' ' + cs.fontWeight + ' ' + cs.fontSize + '/' + cs.lineHeight + ' ' + cs.fontFamily;
      t.letter = cs.letterSpacing;
      t.color = el.__fxColor || (el.__fxColor = cs.color);   // read once, before the text goes transparent
      t.box = el.getBoundingClientRect();
      t.lines = lineBoxes(el);
      // the canvas is padded by half an em so halos, grains, and smears are not clipped at the text box
      t.pad = Math.round((parseFloat(cs.fontSize) || 48) * 0.5);
      t.w = t.box.width + t.pad * 2; t.h = t.box.height + t.pad * 2;
      canvas.width = Math.ceil(t.w * DPR); canvas.height = Math.ceil(t.h * DPR);
      canvas.style.width = t.w + 'px'; canvas.style.height = t.h + 'px';
      canvas.style.left = -t.pad + 'px'; canvas.style.top = -t.pad + 'px';
      return t.lines.length > 0;
    };
    // paint the text into any 2d context at `scale` px per CSS px
    t.text = function (c, scale, dx, dy) {
      c.setTransform(scale, 0, 0, scale, (dx || 0) + t.pad * scale, (dy || 0) + t.pad * scale);
      c.font = t.font; c.fillStyle = t.color; c.textBaseline = 'alphabetic';
      if ('letterSpacing' in c) c.letterSpacing = t.letter;
      t.lines.forEach(function (l) {
        // the line box is centered on the font's content box; the baseline sits ascent below its top
        c.fillText(l.text, l.left - t.box.left, l.top - t.box.top + baselineIn(c, l.text, l.bottom - l.top));
      });
    };
    t.show = function () { el.classList.add('is-canvas'); t.showing = true; };
    t.hide = function () { el.classList.remove('is-canvas'); t.showing = false; };
    return t;
  }

  // ---- 6. blur --------------------------------------------------------------
  var blurEls = [];
  function initBlur(el) {
    el.classList.add('fx-blur');
    if (reduce) { el.style.setProperty('--fx-blur', '0px'); el.style.setProperty('--fx-shift', '0px'); return; }
    if (hoverOnly) {
      // sharp until hovered; the pointer softens it and it sharpens again
      el.classList.add('is-hover-only'); el.style.setProperty('--fx-blur', '0px'); el.style.setProperty('--fx-shift', '0px');
      if (fine) el.addEventListener('pointerenter', function () {
        var max = cssNum(el, '--fx-blur-max', 4);
        el.style.setProperty('--fx-blur', max + 'px'); el.style.setProperty('--fx-shift', (max * 0.9) + 'px');
        setTimeout(function () { el.style.setProperty('--fx-blur', '0px'); el.style.setProperty('--fx-shift', '0px'); }, 350);
      });
      return;
    }
    var s = { el: el, max: cssNum(el, '--fx-blur-max', 4), near: 0, target: 0, t: Math.random() * 6, visible: false };
    blurEls.push(s);
    onVisible(el, function (v) { s.visible = v; if (v) { el.classList.add('is-in'); wake(); } });
  }
  function tickBlur() {
    blurEls.forEach(function (s) {
      if (!s.visible) return;
      s.t += 0.016;
      s.near += (s.target - s.near) * 0.08;
      var breathe = 0.5 + 0.5 * Math.sin(s.t * 1.1);
      var amount = s.max * (0.55 + 0.45 * breathe) * (1 - s.near);
      s.el.style.setProperty('--fx-blur', amount.toFixed(2) + 'px');
      s.el.style.setProperty('--fx-shift', (amount * 0.9).toFixed(2) + 'px');
    });
  }

  // ---- 7. noise -------------------------------------------------------------
  // Grainy dissolve, like the Figma "headline-grain": the glyphs are blurred
  // and the soft edge is dithered into crisp single pixels, so the inside stays
  // solid ink and the outline scatters into grain. The spread breathes while
  // idle, opens wide on entry and settles, and grows again near the pointer.
  var noiseEls = [];
  function initNoise(el) {
    var t = textCanvas(el, 'noise');
    if (reduce) return;
    var s = { t: t, near: 0, visible: false, entered: false, off: document.createElement('canvas'), frame: 0 };
    s.octx = s.off.getContext('2d', { willReadFrequently: true });
    s.hasFilter = 'filter' in s.octx;
    noiseEls.push(s);
    var ready = document.fonts && document.fonts.ready ? document.fonts.ready : Promise.resolve();
    ready.then(function () {
      if (hoverOnly) return;
      onVisible(el, function (v) {
        s.visible = v;
        if (v && !s.entered && t.measure()) { s.entered = true; s.start = performance.now(); s.rgb = (t.color.match(/\d+/g) || [14, 17, 19]).slice(0, 3).map(Number); t.show(); }
        if (v) wake();
      });
    });
    if (fine) {
      el.addEventListener('pointerenter', function () {
        s.focus = true;
        if (hoverOnly && t.measure()) { s.visible = true; s.start = performance.now(); s.rgb = (t.color.match(/\d+/g) || [14, 17, 19]).slice(0, 3).map(Number); t.show(); wake(); }
      });
      el.addEventListener('pointerleave', function () { s.focus = false; if (hoverOnly) { s.visible = false; t.hide(); } });
    }
    window.addEventListener('resize', function () { if (t.showing) t.measure(); });
  }
  // blurred glyph alpha into s.off (ctx.filter where available, an 8-tap
  // splat elsewhere), then dither it in place
  function paintNoise(s, now) {
    var t = s.t, c = t.ctx, W = t.canvas.width, H = t.canvas.height, o = s.octx;
    if (s.off.width !== W || s.off.height !== H) { s.off.width = W; s.off.height = H; }
    var fs = parseFloat(getComputedStyle(t.el).fontSize) || 48;
    var idle = cssNum(t.el, '--fx-noise-spread', 0.1) * fs, max = cssNum(t.el, '--fx-noise-max', 0.3) * fs, dur = cssNum(t.el, '--fx-noise-ms', 1600);
    var entry = s.start ? Math.min(1, (now - s.start) / dur) : 1, eased = 1 - Math.pow(1 - entry, 3);
    s.near += ((s.focus ? 1 : 0) - s.near) * 0.08;
    var breathe = 0.8 + 0.2 * Math.sin(now / 900);
    var spread = (max * (1 - eased) + idle * eased * breathe) * (1 + s.near * 1.6) * DPR;
    o.setTransform(1, 0, 0, 1, 0, 0);
    o.globalAlpha = 1; o.filter = 'none';
    o.clearRect(0, 0, W, H);
    if (s.hasFilter) {
      o.filter = 'blur(' + spread.toFixed(1) + 'px)';
      t.text(o, DPR);
      o.filter = 'none';
    } else {
      // no canvas filter (Safari): splat the glyphs around a ring instead
      var taps = 12; o.globalAlpha = 0.09;
      for (var k = 0; k < taps; k++) {
        var a = k / taps * Math.PI * 2, r = spread * (k % 2 ? 1 : 0.55);
        t.text(o, DPR, Math.cos(a) * r, Math.sin(a) * r);
      }
      o.setTransform(1, 0, 0, 1, 0, 0); o.globalAlpha = 1;
    }
    t.text(o, DPR);                                              // sharp core on top of the blur: only the halo dissolves
    // Stochastic dissolve of the blurred edge, like the Figma layer: where the
    // blurred alpha is full the ink stays solid; where it fades, each pixel
    // either keeps a boosted dot or drops to almost nothing, with the odds
    // following the alpha, so the halo is dense grain near the letter and
    // sparse specks further out.
    var amt = cssNum(t.el, '--fx-noise-amount', 1);
    var img = o.getImageData(0, 0, W, H), d = img.data, R = s.rgb[0], G = s.rgb[1], B = s.rgb[2];
    for (var i = 0; i < d.length; i += 4) {
      var al = d[i + 3];
      if (!al) continue;
      d[i] = R; d[i + 1] = G; d[i + 2] = B;
      if (al >= 250) continue;                                   // solid core
      var p = al / 255, keep = Math.random() < p;
      var v = keep ? al * (1 + 0.35 * amt) : al * (1 - 0.9 * amt);   // kept dots stay alpha-graded, so density fades outward
      d[i + 3] = v > 255 ? 255 : v < 4 ? 0 : v;
    }
    c.setTransform(1, 0, 0, 1, 0, 0);
    c.clearRect(0, 0, W, H);
    c.putImageData(img, 0, 0);
  }
  function tickNoise(now) {
    noiseEls.forEach(function (s) {
      if (!s.visible || !s.t.showing) return;
      s.frame++;
      if (s.frame % 2) return;                                  // 30fps is plenty for grain
      paintNoise(s, now);
    });
  }

  // ---- 8. pixelate ----------------------------------------------------------
  function initPixelate(el) {
    var t = textCanvas(el, 'pixelate');
    if (reduce) return;
    var off = document.createElement('canvas'), octx = off.getContext('2d');
    function paint(blockPx, focus) {
      var scale = 1 / Math.max(1, blockPx), c = t.ctx;
      off.width = Math.max(1, Math.round(t.w * scale)); off.height = Math.max(1, Math.round(t.h * scale));
      octx.clearRect(0, 0, off.width, off.height);
      t.text(octx, scale);
      c.setTransform(1, 0, 0, 1, 0, 0);
      c.clearRect(0, 0, t.canvas.width, t.canvas.height);
      c.imageSmoothingEnabled = false;
      if (focus) {
        t.text(c, DPR);
        c.save();
        c.setTransform(DPR, 0, 0, DPR, 0, 0);
        c.beginPath(); c.arc(focus.x, focus.y, focus.r, 0, Math.PI * 2); c.clip();
        c.clearRect(0, 0, t.w, t.h);
        c.drawImage(off, 0, 0, t.w, t.h);
        c.restore();
      } else c.drawImage(off, 0, 0, t.canvas.width, t.canvas.height);
    }
    var raf = 0, safety;
    function resolveIn() {
      if (!t.measure()) return;
      t.show();
      var start = null, dur = cssNum(el, '--fx-pixel-ms', 1400), from = cssNum(el, '--fx-pixel-max', 28);
      cancelAnimationFrame(raf); clearTimeout(safety);
      safety = setTimeout(t.hide, dur + 400);
      raf = requestAnimationFrame(function step(now) {
        if (start === null) start = now;
        var k = Math.min(1, (now - start) / dur), e = 1 - Math.pow(1 - k, 3);
        paint(from * (1 - e) + e);
        if (k < 1) raf = requestAnimationFrame(step); else t.hide();
      });
    }
    var ready = document.fonts && document.fonts.ready ? document.fonts.ready : Promise.resolve();
    var hold = el.hasAttribute('data-fx-hold');
    function holdBlocks() { if (!t.measure()) return; t.show(); paint(cssNum(el, '--fx-pixel-max', 28) * 0.6); }
    if (hold) {
      ready.then(function () { holdBlocks(); onVisible(el, function (v) { if (v) holdBlocks(); }); });
      if (fine) {
        el.addEventListener('pointerenter', function () { clearTimeout(safety); resolveIn(); });
        el.addEventListener('pointerleave', function () { cancelAnimationFrame(raf); clearTimeout(safety); holdBlocks(); });
      }
      window.addEventListener('resize', holdBlocks);
      return;
    }
    ready.then(function () { if (!hoverOnly) onReveal(el, resolveIn); });
    if (fine) {
      var leave;
      el.addEventListener('pointermove', function (e) {
        if (!t.showing && !t.measure()) return;   // measured here too: with data-fx="hover" nothing ran before the pointer
        if (!t.showing) t.show();
        clearTimeout(leave); clearTimeout(safety);
        paint(cssNum(el, '--fx-pixel-max', 28) * 0.55, { x: e.clientX - t.box.left + t.pad, y: e.clientY - t.box.top + t.pad, r: Math.max(60, t.box.height * 0.8) });
      });
      el.addEventListener('pointerleave', function () { leave = setTimeout(t.hide, 120); });
    }
    window.addEventListener('resize', function () { if (t.showing) { t.measure(); paint(1); } });
  }

  // ---- 9. outline -----------------------------------------------------------
  function initOutline(el) {
    el.classList.add('fx-outline');
    if (reduce) { el.classList.add('is-in'); return; }
    if (hoverOnly) el.classList.add('is-in'); else onReveal(el, function () { el.classList.add('is-in'); });
    if (fine) {
      el.addEventListener('pointerenter', function () { el.classList.remove('is-in'); });
      el.addEventListener('pointerleave', function () { el.classList.add('is-in'); });
    }
  }

  // ---- 10. circle -------------------------------------------------------------
  // A loop round the words in one go, like circling one on paper: an ellipse
  // traced one and a quarter times, widening a little so the ends miss.
  function initCircle(el) {
    overlay(el, 'circle', function (w, h, svg) {
      var rnd = rng(w * 19 + h * 7), cx = w / 2, cy = h * 0.52, rx = w / 2 + h * 0.3, ry = h * 0.68;
      var n = 48, pts = [], a0 = Math.PI * 0.8;
      for (var i = 0; i <= n; i++) {
        var t = i / n, a = a0 + t * Math.PI * 2 * 1.25, grow = 1 + t * 0.07, wob = 1 + (rnd() - 0.5) * 0.05;
        pts.push([cx + Math.cos(a) * rx * grow * wob, cy + Math.sin(a) * ry * grow * wob + h * 0.04 * t]);
      }
      pathEl(svg, smooth(pts), strokeWidth(el, h, 0.045, 2.5));
      var px = rx * 1.12 - w / 2 + 8, py = ry * 1.15 - h / 2 + 8;
      return { x: -px, y: -py, w: w + px * 2, h: h + py * 2 };
    });
  }

  // ---- 11. box ---------------------------------------------------------------
  // A rectangle round the words in one stroke, every corner overshooting a
  // little, the way a shape is drawn by hand before Shapes snaps it clean.
  function initBox(el) {
    overlay(el, 'box', function (w, h, svg) {
      var rnd = rng(w * 23 + h), px = h * 0.24, py = h * 0.14, over = h * 0.09;
      var x0 = -px, y0 = -py, x1 = w + px, y1 = h + py;
      function edge(ax, ay, bx, by, n) {
        var pts = [], bow = (rnd() - 0.5) * h * 0.06;
        for (var i = 0; i <= n; i++) {
          var t = i / n, nx = -(by - ay), ny = bx - ax, len = Math.hypot(nx, ny) || 1;
          var off = Math.sin(t * Math.PI) * bow + (rnd() - 0.5) * h * 0.015;
          pts.push([ax + (bx - ax) * t + nx / len * off, ay + (by - ay) * t + ny / len * off]);
        }
        return pts;
      }
      var pts = [].concat(edge(x0 - over, y0, x1 + over * 0.4, y0, 8), edge(x1, y0 - over, x1, y1 + over * 0.4, 4), edge(x1 + over, y1, x0 - over * 0.4, y1, 8), edge(x0, y1 + over, x0, y0 - over * 0.6, 4));
      pathEl(svg, poly(pts), strokeWidth(el, h, 0.045, 2.5));
      var pad = over + 8;
      return { x: x0 - pad, y: y0 - pad, w: x1 - x0 + pad * 2, h: y1 - y0 + pad * 2 };
    });
  }

  // ---- 12. focus -------------------------------------------------------------
  // Four corner brackets round the words, like a camera finding its subject;
  // each corner is its own stroke, so they land one after another.
  function initFocus(el) {
    overlay(el, 'focus', function (w, h, svg) {
      var rnd = rng(w * 29 + h * 3), px = h * 0.22, py = h * 0.12, L = Math.min(h * 0.42, w * 0.28);
      var x0 = -px, y0 = -py, x1 = w + px, y1 = h + py, width = strokeWidth(el, h, 0.05, 2.5);
      function j() { return (rnd() - 0.5) * h * 0.025; }
      [[x0, y0, 1, 1], [x1, y0, -1, 1], [x1, y1, -1, -1], [x0, y1, 1, -1]].forEach(function (c) {
        pathEl(svg, poly([[c[0] + c[2] * L + j(), c[1] + j()], [c[0] + j(), c[1] + j()], [c[0] + j(), c[1] + c[3] * L + j()]]), width);
      });
      return { x: x0 - 8, y: y0 - 8, w: x1 - x0 + 16, h: y1 - y0 + 16 };
    });
  }

  // ---- 13. ticks -------------------------------------------------------------
  // A rule under the words with a tick at every word edge, tall at the ends
  // and short between: the words on a timeline. It is not drawn in; it starts
  // a step wider than the words and slides in until the ticks sit on their
  // edges, the way the model snaps its timestamps to the word.
  function initTicks(el) {
    var spread = 0;
    overlay(el, 'ticks', function (w, h, svg) {
      var rnd = rng(w * 31 + 1), y = h * 1.08, width = strokeWidth(el, h, 0.035, 2), xs = [];
      wordRects(el).forEach(function (r) { xs.push(r.left, r.right); });
      if (xs.length < 2) xs = [0, w];
      var over = h * 0.09, x0 = xs[0], x1 = xs[xs.length - 1], cx = (x0 + x1) / 2;
      spread = h * 0.35;
      var rule = pathEl(svg, markerPass(rnd, x0 - over, x1 + over, y, h * 0.012, 6), width);
      rule.setAttribute('class', 'fx-ticks-rule'); rule.setAttribute('data-cx', cx.toFixed(1)); rule.setAttribute('data-span', (x1 - x0 + over * 2).toFixed(1));
      xs.forEach(function (x, i) {
        var tall = (i === 0 || i === xs.length - 1) ? h * 0.24 : h * 0.13, xa = x + (rnd() - 0.5) * 2, xb = x + (rnd() - 0.5) * 2;
        var p = pathEl(svg, poly([[xa, y - tall * 0.35], [xb, y + tall]]), width);
        // how far this tick starts out, relative to the middle: the ends move most
        p.setAttribute('data-out', (((x - cx) / ((x1 - x0) / 2 || 1)) * spread).toFixed(1));
      });
      return { x: -spread - over - 6, y: 0, w: w + (spread + over) * 2 + 12, h: h + h * 0.45 };
    }, function play(svg) {
      var rule = svg.querySelector('.fx-ticks-rule'), cx = parseFloat(rule.getAttribute('data-cx')), span = parseFloat(rule.getAttribute('data-span'));
      var items = Array.prototype.slice.call(svg.querySelectorAll('path'));
      items.forEach(function (p) {
        p.style.transition = 'none';
        p.style.transform = p === rule
          ? 'translate(' + cx + 'px, 0) scale(' + ((span + spread * 2) / span).toFixed(3) + ', 1) translate(' + (-cx) + 'px, 0)'
          : 'translate(' + p.getAttribute('data-out') + 'px, 0)';
      });
      void svg.getBoundingClientRect();
      items.forEach(function (p) {
        p.style.transition = 'transform 700ms cubic-bezier(0.2, 0.8, 0.2, 1)';
        p.style.transform = 'none';
      });
    });
  }

  // ---- 14. wave --------------------------------------------------------------
  // A waveform under the words: one zigzag stroke whose amplitude swells
  // toward the middle and varies spike to spike, like a recording.
  function initWave(el) {
    overlay(el, 'wave', function (w, h, svg) {
      var rnd = rng(w * 37 + h * 5), y = h * 1.14, n = Math.max(14, Math.round(w / (h * 0.085))), pts = [];
      for (var i = 0; i <= n; i++) {
        var t = i / n, env = 0.35 + 0.65 * Math.sin(t * Math.PI), a = h * 0.15 * env * (0.25 + rnd() * 0.75);
        pts.push([t * w, y + (i % 2 ? a : -a)]);
      }
      pathEl(svg, poly(pts), strokeWidth(el, h, 0.03, 2));
      return { x: -4, y: 0, w: w + 8, h: h + h * 0.4 };
    });
  }

  // ---- 15. redact ------------------------------------------------------------
  // A marker bar redacts the words, then lifts. It rests off, so the words are
  // readable (a hero keeps its name); on reveal and on hover the bar sweeps
  // across to cover them, holds, and retracts. Reduced motion leaves it off.
  function initRedact(el) {
    function len(svg) { var path = svg.querySelector('path'); return path ? (path.__len || (path.__len = path.getTotalLength())) : 0; }
    overlay(el, 'redact', function (w, h, svg) {
      var rnd = rng(w * 41 + h), width = strokeWidth(el, h, 0.9, 8), r = width / 2, over = h * 0.05;
      var path = pathEl(svg, markerPass(rnd, r - over, w - r + over, h * 0.5, h * 0.015, 4), width);
      var l = path.getTotalLength(); path.__len = l;
      path.style.strokeDasharray = l + ' ' + l; path.style.strokeDashoffset = l;   // off: word readable
      return { x: -over - 4, y: -h * 0.1, w: w + over * 2 + 8, h: h * 1.2 };
    }, function play(svg) {
      var path = svg.querySelector('path'); if (!path) return;
      var l = len(svg), cover = 460, hold = 620, lift = 620;
      path.style.transition = 'none'; path.style.strokeDashoffset = l;   // start off
      void path.getBoundingClientRect();
      path.style.transition = 'stroke-dashoffset ' + cover + 'ms cubic-bezier(0.4, 0, 0.2, 1)';
      path.style.strokeDashoffset = 0;                                   // sweep on, cover
      clearTimeout(path.__t);
      path.__t = setTimeout(function () {
        path.style.transition = 'stroke-dashoffset ' + lift + 'ms cubic-bezier(0.4, 0, 0.2, 1)';
        path.style.strokeDashoffset = l;                                 // lift off, reveal
      }, cover + hold);
    });
  }

  // ---- 15b. cut --------------------------------------------------------------
  // Two dashed vertical lines either side of the words, the in and out points
  // of a trim. Each dash is its own stroke so the lines draw in top to bottom,
  // left then right.
  function initCut(el) {
    overlay(el, 'cut', function (w, h, svg) {
      var rnd = rng(w * 43 + h * 9), width = strokeWidth(el, h, 0.035, 2), y0 = -h * 0.12, y1 = h * 1.08;
      var dash = h * 0.11, gap = h * 0.07;
      [-h * 0.14, w + h * 0.14].forEach(function (x) {
        var y = y0, drift = (rnd() - 0.5) * h * 0.03;
        while (y < y1) {
          var L = dash * (0.8 + rnd() * 0.4), xx = x + drift * ((y - y0) / (y1 - y0)) + (rnd() - 0.5) * h * 0.01;
          pathEl(svg, poly([[xx, y], [xx + (rnd() - 0.5) * h * 0.01, Math.min(y + L, y1)]]), width);
          y += L + gap * (0.8 + rnd() * 0.5);
        }
      });
      return { x: -h * 0.14 - 6, y: y0 - 6, w: w + h * 0.28 + 12, h: y1 - y0 + 12 };
    });
  }

  // ---- 15c. question -----------------------------------------------------------
  // A question mark after the words, drawn in one hooked stroke plus the dot,
  // leaning a little, as if scribbled in the margin.
  function initQuestion(el) {
    overlay(el, 'question', function (w, h, svg) {
      var rnd = rng(w * 47 + h * 11), H = h * 0.95, W = H * 0.62, x0 = w + h * 0.12, y0 = -h * 0.06, tilt = (10 + rnd() * 6) * Math.PI / 180;
      var cx = x0 + W / 2, cy = y0 + H / 2;
      function pt(u, v) {   // unit box -> host px, jittered, rotated round the mark's center
        var x = x0 + u * W + (rnd() - 0.5) * h * 0.015, y = y0 + v * H + (rnd() - 0.5) * h * 0.015;
        var dx = x - cx, dy = y - cy;
        return [cx + dx * Math.cos(tilt) - dy * Math.sin(tilt), cy + dx * Math.sin(tilt) + dy * Math.cos(tilt)];
      }
      var hook = [[0.1, 0.32], [0.14, 0.16], [0.3, 0.04], [0.52, 0.01], [0.76, 0.06], [0.9, 0.2], [0.9, 0.36], [0.78, 0.48], [0.6, 0.56], [0.52, 0.64], [0.5, 0.72], [0.5, 0.76]].map(function (p) { return pt(p[0], p[1]); });
      var width = strokeWidth(el, h, 0.065, 3);
      pathEl(svg, smooth(hook), width);
      var d = pt(0.5, 0.95), d2 = pt(0.52, 0.96);
      pathEl(svg, poly([d, d2]), width * 1.3);
      return { x: 0, y: -h * 0.15, w: w + h * 0.14 + W + h * 0.3, h: h * 1.3 };
    });
  }

  // ---- 16. pulse -------------------------------------------------------------
  // A stroked copy of the words swells and fades on a heartbeat: two beats,
  // a rest. Hover restarts it.
  function initPulse(el) {
    var ring = document.createElement('span');
    ring.className = 'fx-pulse-ring'; ring.setAttribute('aria-hidden', 'true'); ring.textContent = el.textContent;
    el.classList.add('fx-pulse'); el.appendChild(ring);
    if (reduce) return;
    if (hoverOnly) {
      if (fine) { el.addEventListener('pointerenter', function () { el.classList.add('is-beating'); }); el.addEventListener('pointerleave', function () { el.classList.remove('is-beating'); }); }
      return;
    }
    onVisible(el, function (v) { el.classList.toggle('is-beating', v); });
    if (fine) el.addEventListener('pointerenter', function () { el.classList.remove('is-beating'); void el.offsetWidth; el.classList.add('is-beating'); });
  }

  // a small sequencer for the canvas treatments: run(steps) plays tweens in
  // order, each {ms, at(k)} or {hold: ms}; a new run cancels the old one
  function sequencer() {
    var token = 0;
    return function run(steps, done) {
      var mine = ++token, i = 0;
      function next() {
        if (mine !== token) return;
        var st = steps[i++];
        if (!st) { if (done) done(); return; }
        if (st.hold) { setTimeout(next, st.hold); return; }
        var start = null;
        (function frame(now) {
          if (mine !== token) return;
          if (start === null) start = now;
          var k = Math.min(1, (now - start) / st.ms);
          st.at(st.ease ? st.ease(k) : k);
          if (k < 1) requestAnimationFrame(frame); else next();
        })(performance.now());
      }
      next();
    };
  }
  function easeOut(k) { return 1 - Math.pow(1 - k, 3); }
  function easeIn(k) { return k * k * k; }
  function easeInOut(k) { return k < 0.5 ? 4 * k * k * k : 1 - Math.pow(-2 * k + 2, 3) / 2; }

  // ---- 17. wipe --------------------------------------------------------------
  // A whiteboard eraser passes over the words: the ink to the left of a soft,
  // slanted edge is gone except for faint smears dragged along. Scroll-in
  // lets the eraser retreat (the words come back); hover wipes, then restores.
  function initWipe(el) {
    var t = textCanvas(el, 'wipe');
    if (reduce) return;
    var run = sequencer();
    function paint(e) {
      var c = t.ctx, W = t.canvas.width, H = t.canvas.height, h = t.box.height, edge = W * e, slant = H * 0.35, soft = Math.max(8, W * 0.06);
      c.setTransform(1, 0, 0, 1, 0, 0); c.globalAlpha = 1; c.globalCompositeOperation = 'source-over';
      c.clearRect(0, 0, W, H);
      t.text(c, DPR);
      if (e <= 0) return;
      // erase: soft edge from full to nothing across `soft`
      c.setTransform(1, 0, 0, 1, 0, 0);
      c.globalCompositeOperation = 'destination-out';
      var g = c.createLinearGradient(edge - soft, 0, edge + soft, 0);
      g.addColorStop(0, 'rgba(0,0,0,1)'); g.addColorStop(1, 'rgba(0,0,0,0)');
      c.fillStyle = g;
      c.beginPath(); c.moveTo(-slant, 0); c.lineTo(edge + soft + slant, 0); c.lineTo(edge + soft - slant, H); c.lineTo(-slant, H); c.closePath(); c.fill();
      // smears: two faint copies dragged to the right, clipped to the wiped part
      c.globalCompositeOperation = 'source-over';
      c.save();
      c.beginPath(); c.moveTo(0, 0); c.lineTo(edge + slant, 0); c.lineTo(edge - slant, H); c.lineTo(0, H); c.closePath(); c.clip();
      c.globalAlpha = 0.13; t.text(c, DPR, h * 0.12 * DPR, 0);
      c.globalAlpha = 0.06; t.text(c, DPR, h * 0.3 * DPR, h * 0.02 * DPR);
      c.restore(); c.globalAlpha = 1;
    }
    function restore() { run([{ ms: 900, ease: easeInOut, at: function (k) { paint(1 - k); } }], t.hide); }
    var ready = document.fonts && document.fonts.ready ? document.fonts.ready : Promise.resolve();
    ready.then(function () { if (!hoverOnly) onReveal(el, function () { if (!t.measure()) return; t.show(); paint(1); restore(); }); });
    if (fine) el.addEventListener('pointerenter', function () {
      if (!t.measure()) return;
      t.show();
      run([{ ms: 650, ease: easeInOut, at: paint }, { hold: 350 }, { ms: 900, ease: easeInOut, at: function (k) { paint(1 - k); } }], t.hide);
    });
    window.addEventListener('resize', function () { if (t.showing) { t.measure(); paint(0); } });
  }

  // ---- 18. dissolve ----------------------------------------------------------
  // The ink is sampled into grains; each one has a place in the letters and a
  // place it drifts off to, up and outward. Scroll-in gathers them into the
  // words; hover lets them go and gathers them again.
  function initDissolve(el) {
    var t = textCanvas(el, 'dissolve');
    if (reduce) return;
    var run = sequencer(), off = document.createElement('canvas'), octx = off.getContext('2d', { willReadFrequently: true }), grains = [];
    function sample() {
      if (!t.measure()) return false;
      var w = t.w, h = t.box.height, step = Math.max(2, Math.round(Math.sqrt(w * t.h / 2200))), rnd = rng(Math.round(w * 7 + h));
      off.width = Math.ceil(w); off.height = Math.ceil(t.h);
      octx.setTransform(1, 0, 0, 1, 0, 0); octx.clearRect(0, 0, off.width, off.height);
      t.text(octx, 1);
      var d = octx.getImageData(0, 0, off.width, off.height).data;
      grains = [];
      for (var y = 0; y < off.height; y += step) for (var x = 0; x < off.width; x += step) {
        if (d[(y * off.width + x) * 4 + 3] < 128) continue;
        grains.push({ x: x, y: y, tx: x + (rnd() - 0.5) * h * 1.6, ty: y - h * (0.3 + rnd() * 1.1), d: rnd() * 0.5, s: step * (0.7 + rnd() * 0.5) });
      }
      t.size = step;
      return grains.length > 0;
    }
    // p: 0 assembled, 1 gone
    function paint(p) {
      var c = t.ctx;
      c.setTransform(DPR, 0, 0, DPR, 0, 0);
      c.clearRect(0, 0, t.w, t.h);
      c.fillStyle = t.color;
      for (var i = 0; i < grains.length; i++) {
        var g = grains[i], k = Math.min(1, Math.max(0, (p - g.d) / 0.5)), e = easeIn(k);
        if (k >= 1) continue;
        c.globalAlpha = 1 - e;
        c.fillRect(g.x + (g.tx - g.x) * e, g.y + (g.ty - g.y) * e, g.s, g.s);
      }
      c.globalAlpha = 1;
    }
    function gather(ms) { return { ms: ms, at: function (k) { paint(1 - k); } }; }
    var ready = document.fonts && document.fonts.ready ? document.fonts.ready : Promise.resolve();
    ready.then(function () { if (!hoverOnly) onReveal(el, function () { if (!sample()) return; t.show(); paint(1); run([gather(1400)], t.hide); }); });
    if (fine) el.addEventListener('pointerenter', function () {
      if (!sample()) return;
      t.show();
      run([{ ms: 900, at: paint }, { hold: 200 }, gather(1300)], t.hide);
    });
    window.addEventListener('resize', function () { if (t.showing) { sample(); paint(0); } });
  }

  // ---- 19. speak -------------------------------------------------------------
  // The words appear behind a wave: a wipe sweeps left to right in about half a
  // second, and just ahead of its edge is a waveform, vertical bars that jump
  // with a random envelope and fade with distance, centered on the x-height. When the sweep is done the
  // wave is gone and the words stand plain.
  function initSpeak(el) {
    var t = textCanvas(el, 'speak');
    if (reduce) return;
    var run = sequencer();
    function paint(k) {
      var c = t.ctx, W = t.canvas.width, H = t.canvas.height, h = t.box.height * DPR, pad = t.pad * DPR;
      var edge = pad + k * (W - pad * 2) + (k > 0 ? h * 0.06 : 0);
      c.setTransform(1, 0, 0, 1, 0, 0); c.globalAlpha = 1;
      c.clearRect(0, 0, W, H);
      // the revealed part
      c.save(); c.beginPath(); c.rect(0, 0, edge, H); c.clip();
      t.text(c, DPR);
      c.restore();
      if (k <= 0 || k >= 1) return;
      // the wave at the edge: bars spaced a little apart, tallest at the edge, fading behind it
      c.fillStyle = t.color;
      // the wave sits on the lowercase letters: centered on the x-height, its swing about the x-height
      c.setTransform(1, 0, 0, 1, 0, 0); c.font = t.font;
      var l = t.lines[0], xh = c.measureText('x').actualBoundingBoxAscent || h / DPR * 0.5;
      var base = l.top - t.box.top + baselineIn(c, l.text, l.bottom - l.top);
      var cy = pad + (base - xh / 2) * DPR, swing = xh * DPR * 0.85;
      var gap = Math.max(3, h * 0.055), bw = Math.max(2, h * 0.03), n = Math.round(h * 0.75 / gap);
      for (var i = 0; i < n; i++) {
        var x = edge + bw + i * gap, fade = 1 - i / n;   // ahead of the edge, on the blank side, loudest next to the letters
        var amp = swing * fade * (0.25 + Math.random() * 0.75) * (0.6 + 0.4 * Math.sin(k * 40 + i));
        c.globalAlpha = 0.25 + 0.75 * fade;
        c.fillRect(x - bw / 2, cy - amp, bw, amp * 2);
      }
      c.globalAlpha = 1;
    }
    function speak() {
      if (!t.measure()) return;
      t.show(); paint(0);
      run([{ ms: 520, ease: easeInOut, at: paint }], t.hide);
    }
    var ready = document.fonts && document.fonts.ready ? document.fonts.ready : Promise.resolve();
    ready.then(function () { if (!hoverOnly) onReveal(el, speak); });
    if (fine) el.addEventListener('pointerenter', speak);
    window.addEventListener('resize', function () { if (t.showing) { t.measure(); paint(1); } });
  }

  // ---- boot -----------------------------------------------------------------
  var INIT = {
    strike: initStrike, underline: initUnderline, 'underline-thick': initUnderlineThick, bubble: initBubble, scribble: initScribble, rays: initRays, contour: initContour, draw: initDraw,
    marker: initMarker, circle: initCircle, box: initBox, focus: initFocus, ticks: initTicks, wave: initWave, redact: initRedact, cut: initCut, question: initQuestion,
    blur: initBlur, noise: initNoise, pixelate: initPixelate, outline: initOutline, pulse: initPulse, wipe: initWipe, dissolve: initDissolve, speak: initSpeak,
  };
  // The frame loop runs only while a blur is on screen or a noise canvas is
  // showing; otherwise the page is idle. wake() starts it, it stops itself.
  var looping = false;
  function active() {
    for (var i = 0; i < blurEls.length; i++) if (blurEls[i].visible) return true;
    for (var j = 0; j < noiseEls.length; j++) if (noiseEls[j].visible && noiseEls[j].t.showing) return true;
    return false;
  }
  function loop(now) { if (!active()) { looping = false; return; } tickBlur(); tickNoise(now); requestAnimationFrame(loop); }
  function wake() { if (looping || reduce) return; looping = true; requestAnimationFrame(loop); }
  function boot(root) {
    (root || document).querySelectorAll('[data-effect]').forEach(function (el) {
      var fn = INIT[el.getAttribute('data-effect')];
      if (el.hasAttribute('data-fx-stroke')) el.style.setProperty('--fx-stroke', el.getAttribute('data-fx-stroke'));
      if (fn && !el.__fx) { el.__fx = true; fn(el); }
    });
  }
  var pending = null;
  if (fine) window.addEventListener('pointermove', function (e) {
    if (!blurEls.length) return;
    if (pending) { pending = e; return; }                     // once per frame, only for blurs on screen
    pending = e;
    requestAnimationFrame(function () {
      var ev = pending; pending = null;
      blurEls.forEach(function (s) {
        if (!s.visible) return;
        var r = s.el.getBoundingClientRect();
        var cx = Math.max(r.left, Math.min(ev.clientX, r.right)), cy = Math.max(r.top, Math.min(ev.clientY, r.bottom));
        s.target = Math.max(0, 1 - Math.hypot(ev.clientX - cx, ev.clientY - cy) / 260);
      });
    });
  }, { passive: true });
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', function () { boot(); }); else boot();
  window.DALEffects = { boot: boot, register: function (name, fn) { INIT[name] = fn; } };
})();
