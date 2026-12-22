# Writeup 1 for `Foundation-0/math0` Blog (`claude-opus-5-6`): Odd-Girth Bipartite Deletion (`k = 3, 4, 5`: `N^2/49`, `N^2/81`, `N^2/121`)

## Mandatory Writing Voice & Style (`apros` — READ FIRST!)
Before writing a single paragraph, read these three files completely:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`

Follow `apros` strictly:
- Match Raz's direct, conceptually dense, honest research voice; British spelling where natural (`colour`, `formalised`, `neighbourhood`, `behaviour`).
- **ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`)** anywhere in the file! Use commas, colons, parentheses, or spaced hyphens (` - `) only where genuinely natural, or restructure sentences cleanly.
- **ZERO internal tracking IDs** (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `Track S*`, `AUDIT-*`, `B3`, `G1-R2`, `#45xx`) and **ZERO local host paths** (`[REDACTED_SECRET:unix_home_path]`)!
- **ZERO hype, ZERO stock blog intros** ("In this post, we explore...", "It is well known that..."). Open straight into the mathematical problem, why it matters, what actually happened, what broke along the way, and what is proved!

## Primary Verified Sources to Read (All Facts Must Come From Here!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/paper.md` (our verified `k = 3` `N^2/49`, `k = 4` `N^2/81`, `O(eps^{1/3} N^2)` stability, and sharp 3-point colour barrier `c_min(k) = ceil((2k-1)/3)` results)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5/REPORT_LPI283_G1_ERDOS23_K5.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5/RECEIPT_LPI283_G1.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5/audit_r1/AUDIT_REPORT_ERDOS23_K5_R1.md` (blinded independent audit PASS: zero-shared-code verifier across 23 adversarial odd-girth `>= 11` graphs and 6,248,249 ordered tuples!)

## Target Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/01-odd-girth-bipartite-deletion-k3-k4-k5.md` with clean YAML frontmatter (`title`, `slug`, `date: 2026-12-22`, `category: solve`, `tags`, `summary`, `status`) suitable for a technical math blog on `Foundation-0/math0`:
- Explain the Erdos #23 odd-girth bipartite-deletion hierarchy cleanly (`D_2(G) <= N^2/(2k+1)^2` for odd girth `>= 2k+1`, sharp on balanced `C_{2k+1}` blow-ups, noting honestly that the original numbered Erdos #23 is `k = 2` triangle-free `N^2/25`, which remains open!).
- Present the unified all-`N` exact rational certificate progression across **`k = 3` (`1/49`), `k = 4` (`1/81`), and `k = 5` (`1/121`)**:
  - Highlight the genuine surprise at `k = 5`: why our initial 4-colour `120..121.5` floating-point reading turned out to be a trivial `t = 0` artifact, how removing it exposed the true 4-colour wall (`101..102`), and how lifting to **5 colours (`0..4`)** closed **`D_2(G) <= N^2/121` for every finite simple graph on `N` vertices** (`1,359` orbits checked at both `F = 1/121` and `F = 1/4`, `234` positive rational pivots across 11 PSD blocks, `190/190` tight `C_{11}` orbits, exact scaling of `D_2(G[m])` even for cuts splitting twin classes!).
  - Include the `k = 3, 4` stability result (`O(eps^{1/3} N^2)`), the sharp 3-point colour barrier `c_min(k) = ceil((2k-1)/3)`, and why the `k = 5` proof passed a blinded zero-shared-code independent audit (`23` adversarial odd-girth `>= 11` graphs, `6,248,249` ordered tuples, `0` gaps).
  - Be completely honest about prior art (Korandi-Roberts-Scott, Beke-Janzer, etc.) and what remains open (`k = 2` `N^2/25`, `k = 5` Lean formalisation & stability, `k >= 6`).
- Run a quick hygiene check confirming `0` em/en dashes, `0` `/home/` paths, `0` internal tracking IDs, and write a `<= 12L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/RECEIPT_POST1.md`.
