# Nonce-reuse attack on AES-GCM firmware (MIT BWSI 2024)

My attack from the final event of the Embedded Security and Hardware Hacking
course at MIT Beaver Works Summer Institute, 2024.

The target team's build script picked one nonce and used it for every
firmware file. AES-GCM with a reused nonce makes the same keystream every
time. So:

1. keystream = known plaintext XOR its ciphertext (firmware version 3)
2. secret plaintext = keystream XOR target ciphertext (firmware version 1)

## Run it

```
python3 fw_crack.py
```

No packages needed. It prints the decrypted version 1 firmware. The output
holds the exercise flag:

```
embsec{intellectual_property_60525a7772408395}
```

The version 3 plaintext the script uses has no flag in it.

## Files

| File | What it does |
|---|---|
| `fw_crack.py` | Holds the firmware bytes, builds the keystream from version 3, decrypts version 1. |
| `fw_decrypt.py` | Pulls the encrypted bytes out of a protected firmware file. It skips the 276-byte header and the first 16 bytes of each 272-byte block. |

The files are copied unchanged from my Google Drive backup of the attack,
modified 2024-08-02. The final event was 2024-08-04.
