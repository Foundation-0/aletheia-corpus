function createModel(metadata, weights) {
  const { page, c } = metadata;
  const W = Object.create(null);
  let offset = 0;
  for (const [name, [rows, cols]] of metadata.weights) {
    W[name] = new Float32Array(weights, offset, rows * cols);
    offset += W[name].byteLength;
  }

  const letters = new Map(Array.from(page, (char, i) => [char, i]));
  const input = embedding(c, W, 'input');
  const output = embedding(c, W, 'output');

  const layers = Array.from({length: c.layers}, (_, i) => layer(c, W, 'layers.' + i));
  const pointer = affinity(c, W, 'pointer', c.heads);

  function step(word, memory) {
    const note = Object.create(null);
    note.word = word;
    memory.push(note);
    const x = input[word].slice();
    for (const layer of layers) layer(x, memory);
    const normalized = rmsNorm(x);

    const start = (memory.length - 1)*c.vocab;
    const vocabLogits = output.map((row, i) => dot(row, normalized) + W.bias[start + i]);
    const repeat = pointer(normalized, memory);
    const both = softmax([...vocabLogits, ...repeat]);
    const probabilities = both.slice(0, c.vocab);
    for (let i = 0; i < memory.length; ++i) {
      probabilities[memory[i].word] += both[c.vocab + i];
    }
    return probabilities.map(Math.log);
  }

  class Context {
    #memory = [];
    #lastLogProbs;

    write(text) {
      for (const char of text) {
        if (this.#memory.length === c.period) {
          const earlier = this.#memory.slice(c.period/2);
          this.#memory = [];
          for (const {word} of earlier) step(word, this.#memory);
        }
        this.#lastLogProbs = step(letters.get(char) ?? 1, this.#memory);
      }
    }

    logProbs() {
      return Float32Array.from(this.#lastLogProbs);
    }

    fork() {
      const context = new Context();
      context.#memory = this.#memory.slice();
      context.#lastLogProbs = this.#lastLogProbs;
      return context;
    }
  }

  return { page, context: () => new Context() };
}

function embedding(c, W, name) {
  const column = (table, word) => Float64Array.from(
    {length: c.width}, (_, i) => table[i * c.vocab + word]
  );

  return Array.from({length: c.vocab}, (_, word) => {
    const x = column(W[name + '.word'], word);
    combine(x, transform(W[name + '.meaning'], column(W.descriptors, word)));
    return x;
  });
}

function affinity(c, W, name, index) {
  const Q = W[name + '.q'];
  const K = W[name + '.k'];
  const positions = W['position.' + index];
  const half = c.width / 2;
  const zeroKey = new Float64Array(half);
  const scale = 1 / Math.sqrt(c.width);

  return (x, memory) => {
    const now = memory.length - 1;
    const q = transform(Q, x);
    const k = transform(K, x);
    memory[now][name] = { k, next: k.slice(0, half) };
    k.set(now ? memory[now - 1][name].next : zeroKey);
    return memory.map((note, then) =>
      dot(q, note[name].k)*scale + positions[now * c.period + then]
    );
  };
}

function head(c, W, name, index) {
  const attention = affinity(c, W, name, index);
  const V = W[name + '.v'];
  const O = W[name + '.o'];

  return (x, memory) => {
    const weights = softmax(attention(x, memory));
    memory[memory.length - 1][name].v = transform(V, x);

    const v = new Float64Array(c.width);
    memory.forEach((note, then) => combine(v, note[name].v, weights[then]));
    return transform(O, v);
  };
}

function layer(c, W, name) {
  const heads = Array.from(
    {length: c.heads}, (_, i) => head(c, W, name + '.heads.' + i, i)
  );
  const first = W[name + '.first'];
  const second = W[name + '.second'];

  return (x, memory) => {
    const attentionInput = rmsNorm(x);
    for (const head of heads) combine(x, head(attentionInput, memory));
    const hidden = transform(first, rmsNorm(x));
    for (let i = 0; i < hidden.length; ++i) {
      hidden[i] = Math.max(0, hidden[i]);
    }
    combine(x, transform(second, hidden));
  };
}

function rmsNorm(x) {
  const norm = Math.sqrt(dot(x, x)/x.length + 1e-6);
  return x.map(a => a/norm);
}

function dot(a, b) {
  let sum = 0;
  for (let i = 0; i < a.length; ++i) sum += a[i]*b[i];
  return sum;
}

function combine(a, b, scale = 1) {
  for (let i = 0; i < a.length; ++i) a[i] += b[i]*scale;
}

function transform(matrix, vector) {
  const result = new Float64Array(vector.length);
  let p = 0;
  for (let i = 0; i < result.length; ++i) {
    let sum = 0;
    for (let j = 0; j < vector.length; ++j) {
      sum += vector[j]*matrix[p++];
    }
    result[i] = sum;
  }
  return result;
}

function softmax(score) {
  const highest = Math.max(...score);
  const weights = score.map(x => Math.exp(x - highest));
  const total = weights.reduce((a, b) => a + b);
  return weights.map(w => w/total);
}

// Worker. Each displayed seed reproduces one sample, regardless of batch size.
function generator(seed) {
  return function random() {
    seed = (seed + 0x6D2B79F5) >>> 0;
    let z = Math.imul(seed ^ (seed >>> 15), 1 | seed);
    z ^= z + Math.imul(z ^ (z >>> 7), 61 | z);
    return ((z ^ (z >>> 14)) >>> 0) / 4294967296;
  };
}

function sample(logp, temperature, rand) {
  // Exclude the unknown character and keep poem boundaries.
  logp[1] = -Infinity;
  const max = Math.max(...logp);
  const probs = Array.from(logp, x => Math.exp((x - max) / temperature));
  const sum = probs.reduce((a,b) => a+b, 0);
  if (!Number.isFinite(sum) || sum <= 0) throw Error("Invalid model probabilities");
  let draw = rand() * sum;
  for (let i=0; i<probs.length; i++) {
    draw -= probs[i];
    if (draw < 0) return i;
  }
  return logp.indexOf(max);
}

let model;
self.onmessage = ({data: d}) => {
  try {
    if (d.meta) {
      model = createModel(d.meta, d.bytes);
      self.postMessage({ready:true});
      return;
    }
    const start = model.context();
    start.write(d.input);
    const tokens = Array.from(model.page);
    for (let i=0; i<d.count; i++) {
      const rng = generator((d.seed+i) >>> 0);
      const context = start.fork();
      let text = "";
      for (let n=1; n<=d.length; n++) {
        const token = tokens[sample(context.logProbs(), d.temperature, rng)];
        text += token;
        if (n % 12 === 0 || n === d.length) self.postMessage({i,text});
        if (n < d.length) context.write(token);
      }
    }
    self.postMessage({done:true});
  } catch (error) { self.postMessage({error:error.message}); }
};
