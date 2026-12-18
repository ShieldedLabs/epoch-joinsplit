# Recovery test transaction

**The spending key in this fixture is public. Never use it for real funds.**

The [Orchard fixture](https://github.com/zcash/orchard/blob/c7d0bf3c6ca88fd1e1c82b2c8fa4043c13389bcc/src/circuit/recovery/fixture.rs)
spends notes worth 9 and 5, creates notes worth 7 and 6 and releases 1.
It uses ZIP 2005 derivations and Orchard’s 32-level BLAKE3 tree with its
per-level domains. The [Rust example](../../examples/transfer.rs) uses the
same transaction with fresh proving randomness.

| File | Purpose |
| --- | --- |
| [public.bin](public.bin) | The 200 bytes submitted to the verifier |
| [private.bin](private.bin) | Test witness, including the spending key |
| [kernel.blake3](kernel.blake3) | Digest of the Lean export, used as the circuit identity in the transcript |
| [packed.blake3](packed.blake3) | Digest of the packed runtime image produced with locked Rust dependencies |
| [proof.txt](proof.txt) | Length, domain and digest of the deterministic regression proof |

The deterministic RSM4 vector uses private seed `[0x5a; 32]` and public
scalar `F128::new(37, 53)`. Only the regression test fixes these values.
