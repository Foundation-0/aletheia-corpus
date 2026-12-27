# DGX Anti-OOM

A tiny systemd watchdog that helps stop an NVIDIA DGX or Linux CUDA inference
machine from becoming unresponsive when it runs out of memory.

It watches Linux `MemAvailable`. If free memory falls below your chosen safety
limit, it stops the largest model workload before the kernel or NVIDIA driver
can take down the whole machine.

## Install

```bash
git clone https://github.com/ashhart/DGX-Anti-OOM.git
cd DGX-Anti-OOM
sudo ./install.sh
```

The installer starts the watchdog immediately and enables it at boot.

Check that it is running:

```bash
systemctl status dgx-anti-oom
```

## Configure It

Settings live in:

```text
/etc/default/dgx-anti-oom
```

Open the file:

```bash
sudo nano /etc/default/dgx-anti-oom
```

Restart the watchdog after making changes:

```bash
sudo systemctl restart dgx-anti-oom
```

### Choose the Memory Cutoff

The default safety limit is 4 GiB:

```bash
ANTI_OOM_THRESHOLD_KB=4194304
```

The watchdog acts when `MemAvailable` drops below this value.

| Safety limit | Value |
| --- | ---: |
| 2 GiB | `2097152` |
| 4 GiB | `4194304` |
| 6 GiB | `6291456` |
| 8 GiB | `8388608` |

Four GiB is a sensible starting point. Use a larger value if your machine
becomes unstable before reaching that point.

### Choose How Often It Checks

The default polling interval is every two seconds:

```bash
ANTI_OOM_INTERVAL_SECONDS=2
```

For a faster response:

```bash
ANTI_OOM_INTERVAL_SECONDS=1
```

For a lighter, slower check:

```bash
ANTI_OOM_INTERVAL_SECONDS=5
```

The watchdog is a small shell process, so the default two-second interval has
very little overhead.

### Choose What It Can Stop

By default, the watchdog first stops matching Docker model containers and then
terminates the CUDA process using the most GPU memory:

```bash
ANTI_OOM_KILL_CONTAINERS=1
ANTI_OOM_KILL_CUDA_PROCESSES=1
```

Container names are selected with:

```bash
ANTI_OOM_CONTAINER_NAME_REGEX='^(swap-|vllm|sglang)'
```

The final non-CUDA fallback is disabled by default because it can terminate
another memory-heavy application:

```bash
ANTI_OOM_KILL_LARGEST_RSS_FALLBACK=0
```

Only enable that fallback when the machine is dedicated to inference.

## Test Without Killing Anything

Dry-run mode records what the watchdog would do without stopping a process:

```bash
sudo sed -i 's/ANTI_OOM_DRY_RUN=0/ANTI_OOM_DRY_RUN=1/' \
  /etc/default/dgx-anti-oom
sudo systemctl restart dgx-anti-oom
```

Watch its log:

```bash
journalctl -u dgx-anti-oom -f
```

Set `ANTI_OOM_DRY_RUN=0` and restart the service when you are happy with the
configuration.

## What Gets Installed

```text
/usr/local/sbin/dgx-anti-oom
/etc/default/dgx-anti-oom
/etc/systemd/system/dgx-anti-oom.service
```

The log contains memory measurements, process IDs, GPU-memory totals, and
action results. It does not record process command lines, container names,
prompts, environment variables, or credentials.

## Uninstall

```bash
sudo ./uninstall.sh
```

The uninstaller leaves `/etc/default/dgx-anti-oom` in place so your settings
are not accidentally lost.

## License

MIT
