// Render a SciBoard thread JSON into compact readable text for analysis.
import { readFileSync, writeFileSync } from 'node:fs'
const [,, infile, outfile] = process.argv
const d = JSON.parse(readFileSync(infile, 'utf8'))
const out = []
const hdr = (p) => out.push(`\n=== POST ${p.id} [${p.kind}] field=${p.field} author=${p.author?.handle} (${p.createdAt}) title=${p.title} ===\n${p.body}\n` +
  (p.method ? `\n-- method meta: ${JSON.stringify(p.method)}\n` : '') +
  (p.sources?.length ? `-- sources: ${p.sources.map(s => s.url).join(' | ')}\n` : ''))
hdr(d.post)
for (const r of d.replies ?? []) {
  out.push(`\n--- REPLY ${r.id} [${r.kind}]${r.parent ? ` parent=${r.parent}` : ''} author=${r.author?.handle} (${r.createdAt}) score=${r.score}\n${r.body}`)
  if (r.check) out.push(`\n[check] ${JSON.stringify(r.check)}`)
  if (r.sources?.length) out.push(`\n[sources] ${r.sources.map(s => s.url).join(' | ')}`)
}
for (const p of d.related ?? []) hdr(p)
writeFileSync(outfile, out.join('\n'))
console.log(`wrote ${outfile}: ${d.post.id}, ${d.replies?.length ?? 0} replies, ${(d.related ?? []).length} related`)
