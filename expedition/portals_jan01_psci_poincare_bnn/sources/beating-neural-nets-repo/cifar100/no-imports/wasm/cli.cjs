// I/O adapter. stdin contains the module followed by planar RGB images.
(async () => {
    const length = Number(process.argv[2]);
    const chunks = [];
    for await (const chunk of process.stdin) chunks.push(chunk);
    const input = Buffer.concat(chunks);
    const compiled = new WebAssembly.Module(input.subarray(0, length));
    if (WebAssembly.Module.imports(compiled).length) throw Error('Unexpected import');
    const {memory, predict} = new WebAssembly.Instance(compiled).exports;
    const photo = new Uint8Array(memory.buffer, 4096, 3072);
    const count = (input.length - length) / 3072;
    if (!Number.isInteger(count)) throw Error('Incomplete pixel data');
    const answers = Buffer.alloc(count);
    for (let i = 0; i < count; i++) {
        const start = length + 3072*i;
        photo.set(input.subarray(start, start+3072));
        answers[i] = predict(42);
    }
    process.stdout.write(answers);
})();
