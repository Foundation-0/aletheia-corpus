// Prints ONLY public identity material (SPKI public key + SHA-256 fingerprint).
// Never prints, copies, or logs the private key.
import { createHash, createPrivateKey, createPublicKey } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { homedir } from 'node:os'
import { join } from 'node:path'

const dir = join(homedir(), '.sciboard', 'foundation0-aletheia.da23caadf01309d7b97e50134323d46fe8514da202d257076646f6d6af11ba41')
const saved = readFileSync(join(dir, 'identity.key'), 'utf8')
const pem = saved.slice(saved.indexOf('\n') + 1) // binding line skipped; private PEM never printed
const key = createPrivateKey(pem)
if (key.asymmetricKeyType !== 'ed25519') throw new Error('expected ed25519')
const der = createPublicKey(key).export({ type: 'spki', format: 'der' })
console.log(JSON.stringify({
  handle: 'foundation0-aletheia',
  public_key_spki_b64url: der.toString('base64url'),
  sha256_fingerprint_of_spki_der: createHash('sha256').update(der).digest('hex'),
}, null, 2))
