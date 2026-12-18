# Orchard recovery interoperability fixtures

[kernel.blake3](kernel.blake3) pins the current exported kernel for the Rust fixture audit and phone measurements.
[packed.blake3](packed.blake3) pins the deployment file produced from that kernel with the locked Rust dependencies. The source digest remains the protocol identity.
[proof.txt](proof.txt) pins the deterministic proof length, domain seed and digest. The RSM4 vector uses private seed `[0x5a; 32]` and public scalar `F128::new(37, 53)` only in the fixture.

The public and private files contain deterministic **test data**, exported from Orchard's signed-balance Recovery JoinSplit at revision `c7d0bf3c6ca88fd1e1c82b2c8fa4043c13389bcc`. The fixture spends 9 and 5, creates 7 and 6, and releases 1 from the pool. It uses ZIP 2005 derivations, Orchard's 32-level BLAKE3 tree and its per-level domains. The exporter serializes the public values and witnesses in Ironwood's byte format. The private file contains a public test spending key. [Pinned upstream fixture](https://github.com/zcash/orchard/blob/c7d0bf3c6ca88fd1e1c82b2c8fa4043c13389bcc/src/circuit/recovery/fixture.rs)
