# Reproduction environment

Paths below are relative to the extracted core directory `$P` in [the build guide](../BUILDING.md).

The recorded test used Apple silicon, macOS 27.2.1 (26B131), Apple clang 21.0.0 (clang-2100.1.1.101), Python 3.14.8. Allow tens of GB for the toolchain, public dependencies and optional retained proof streams. A test of the proof build in a fresh path does not establish a portable build of all upstream dependencies on another computer. No external resources are contacted by the verifier.

## Lean and Lake dependencies

Set LEAN to an unpacked official arm64 macOS release of leanprover/lean4 v4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. The install includes bin/lean, leanexport, leanchecker, leanc, libraries and sources. Use Xcode command line tools. PKGS is a directory with the nine built packages as subdirectories. Each must contain its own .lake/build/lib/lean tree. The exact revision and repository for every dependency are in the distributed lake-manifest.json. The portable build authenticates the required toolchain and import bytes, including auxiliary object files. Avoid symlinks inside the selected roots.

For acquisition, use an isolated public-only workspace with the three files in `lake/`, or provision from independently checked local copies. If acquiring via public services, install the indicated lean-toolchain and run `lake exe cache get` from that public-only workspace. Use its .lake/packages as PKGS. Do not run a dependency update. If the pinned cache is unavailable, obtain the specified revisions and compile with the matching toolchain. A source rebuild can give different object bytes. These acquisition directions are separate from this machine's offline test, which used the available public objects. A different build that fails the digest checks is unvalidated by this profile. The source extraction places complete pinned manifests in inputs/runtime.json and inputs/{firstaudit1,lowaudit1}/imports.sha256.

## Offline Doppio

The public input URLs and SHA-256 values appear together in `vm/prepare.py`. Supply raw files under a separate INPUT directory as share/doppio, qemu.deb, initramfs-virt and vmlinuz-virt. Doppio is pinned at 519cff12133ef034313107a7b46c8822be52f905, the Debian QEMU user package at 10.0.13+ds-0+deb13u1 for arm64 and the Alpine aarch64 images by content. Distribution mirrors may change, so keep an authenticated local copy. VM must be a new external directory.

```sh
python3 -B "$P/vm/prepare.py" "$INPUT" "$VM"
```

This extracts the emulator and kernel, reconstructs the pinned init archive and compiles and locally signs the VM launcher. All five output bytestrings have fixed hashes. The diskless VM uses macOS Virtualization, one virtual CPU, 2,544 MiB memory, no network device and a read-only data share. Inside it, QEMU runs the x86-64 checker. The host must permit local virtualization. No guest or compiler binaries are bundled.

## Nanoda

Use the unmodified public archive from [Nanoda revision 7aa17cf6](https://codeload.github.com/ammkrn/nanoda_lib/tar.gz/7aa17cf6d5aca6a298db935f5a317076db2d1e25) as TAR, SHA-256 beaea6ee34af53036ac46e87fd8cb1d8040cce8520ff1a958a85e5b09d94391b. Use aarch64-apple-darwin Rust 1.94.0 (4a4ef493e3a1488c6e321570238084b38948f6db) as RUST, the toolchain directory containing bin/rustc and bin/cargo. Provision the public Cargo.lock dependency archives and sparse registry index separately. On a connected machine with just the public archive unpacked, `cargo +1.94.0 fetch --locked` there prepares a registry in CARGO_HOME. REGISTRY is CARGO_HOME/registry, with index and cache subdirectories. The build copies the index and locked archives into a new local directory, runs Cargo offline and verifies every unpacked source plus all 20 active dependency digests against third_deps.json. Set N to a new external directory.

```sh
python3 -B "$P/build_third.py" "$TAR" "$REGISTRY" "$RUST" "$N"
CHECKER="$N/target/release/nanoda_bin"
```

The pinned original worker compiler output included local paths. For a fresh path the compiler wrapper passes only a debugging path remap to rustc. This profile binds a second binary identity. `identity.py` records the raw hash and checks the normalized digest of exactly 1,220,080 bytes, masking only the 16-byte Mach-O link UUID and the 32-byte SHA-256 of its containing page in the code directory. It authenticates the UUID command, recomputes the page digest, verifies the actual ad hoc signature and compares the whole file again. No binary is edited. The verifier also accepts the worker build by its exact original SHA-256. Both profiles use the exact same config and proof hashes. No other profile is accepted.
