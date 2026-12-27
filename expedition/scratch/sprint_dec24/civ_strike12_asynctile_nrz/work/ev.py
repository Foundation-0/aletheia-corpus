from pathlib import Path
f=Path('events.cpp')
s=f.read_text().replace('uint32_t','uint64_t').replace('255u <<','255ULL <<').replace('< 4;', '< lanes;').replace('int nn, nc,','int lanes, nn, nc,').replace('rng() & 15','rng() & 255').replace('A = vec(); B', 'A = vec(); lanes = A.size()/8; B').replace('NZ, ACCP;', 'NZ, ACCP, EN;').replace('ACCP = vec();', 'ACCP = vec(); EN = vec();')
s=s.replace('    mt19937_64 rng;', '''    mt19937_64 rng;
    int pulses = 0, choices = 0, samples = 0;
    vector<int> edges;
    vector<int> batch;
    vector<char> changed;
    int pending = 0;
    bool dp_arc(int arc) {
        const Cell &c = cell[arc/3];
        return c.cls == DP || (c.cls == ACC && arc%3 == 0);
    }''')
s=s.replace('for (int arc : fan[n]) q.push({now + d[arc], id++, arc, v});', '''for (int arc : fan[n]) {
            if (dp_arc(arc)) pending++;
            q.push({now + d[arc], id++, arc, v});
        }''')
s=s.replace('        uint64_t na = k.a, nb = k.b;', '''        quiet = !z;
        pulses = choices = samples = 0;
        edges.assign(lanes, 0);
        uint64_t na = k.a, nb = k.b;''')
s=s.replace('        if (n == REQA) { out_a = true; if (slow && counting) { settle_mark(); quiet = !flags((*tok)[cur]); } }','''        if (!counting) return;
        if (cur >= tok->size()) {
            if (n == ACK || n == X || n == T0 || n == T1 || dpnet[n]) fail("late activity");
            return;
        }
        if (n == REQA) { out_a = true; if (slow) settle_mark(); }''')
s=s.replace('        if (n == ACK) {','''        if (n == T0 || n == T1) {
            if (!out_a || !out_b || (n == T1) != live || ++choices != 1) fail("wrong select");
        }
        if (n == X && (!live || ++pulses > 2)) fail("enable glitch");
        if (!dpnet[n]) for (int i=0; i<lanes; i++) if (n == EN[i]) {
            if (!live || !(flags((*tok)[cur]) >> i & 1) || ++edges[i] > 2) fail("lane glitch");
        }
        if (n == ACK) {''')
s=s.replace('            uint64_t want = (acc', '''            if (net[REQA] != net[ACK] || net[REQB] != net[ACK] || choices != 1 ||
                pulses != 2*live || samples != 20*live || net[X]) {fail("premature ack"); return;}
            for (int i=0; i<lanes; i++) if (net[EN[i]] || edges[i] != 2*((flags((*tok)[cur]) >> i) & 1)) {
                fail("lane not closed"); return;
            }
            if (pending) {fail("unsettled at ack"); return;}
            uint64_t want = (acc''')
s=s.replace('                set(n, p[0] ^ (c.type == INVQ_FF', '''                if (!sync_ && counting) samples++;
                set(n, p[0] ^ (c.type == INVQ_FF''')
s=s.replace('            if (pin == 0 && p[0] && now - last[a3 + 1] < setup) viol++;','''            if (pin == 0 && p[0]) {
                if (now - last[a3 + 1] < setup) viol++;
                fall[ci] = now;
            }
            if (pin == 1 && now - fall[ci] < hold) viol++;''')
s=s.replace('        q = {}; now', '        pending = 0; changed.assign(nc, 0); batch.clear();\n        q = {}; now')
i=s.index('        Ev e = q.top()')
j=s.index('    // Stream',i)
s=s[:i]+'''        // Equal-time arrivals are simultaneous. Evaluate a combinational cell once per tick.
        // Storage still checks both pins for coincident data and clock changes.
        now = q.top().t;
        do {
            Ev e = q.top(); q.pop();
            pops++;
            if (e.arc < 0) { set(-1 - e.arc, e.val); continue; }
            if (dp_arc(e.arc)) pending--;
            int ci = e.arc / 3, old = pv[e.arc];
            if (old == e.val) continue;
            pv[e.arc] = e.val;
            if (cell[ci].type < C2) {
                if (!changed[ci]) { batch.push_back(ci); changed[ci] = 1; }
            } else eval(ci, e.arc % 3, old);
            last[e.arc] = now;
        } while (!q.empty() && q.top().t == now && err.empty());
        for (int ci : batch) { changed[ci] = 0; eval(ci, 0, 0); }
        batch.clear();
        return true;
    }
'''+s[j:]
s=s.replace('ll(t.size()) * 60000','ll(t.size()) * 200000')
s=s.replace('        if (word(ACCP) != acc)', '        if (dpzero) fail("zero activity");\n        if (word(ACCP) != acc)')
s=s.replace('        put(at, A, 0);','        uint64_t expected = 0;').replace('            want = (want + dot(k)) & 0xFFFFF;', '''            if (i) {
                while (step(at + 7000)) {}
                if (word(ACCP) != expected) fail("pipeline mismatch");
                expected = want;
            }
            want = (want + dot(k)) & 0xFFFFF;''').replace('t.size() + 3','t.size() + 2')
s=s.replace('    auto rd = []() { int x; cin >> x; return x; };','    auto rd = []() { int x = 0; if (!(cin >> x)) exit(2); return x; };')
f.write_text(s)
