# Merkle swap placement in Recovery JoinSplit

This experiment changes where the circuit puts the 256-bit conditional swap in each of two 32-level Merkle paths. Each step puts the running digest on the left when the position bit is zero and on the right when it is one.

* **Parent** is the certified [Recovery layout](../../lean/Circuit/JoinSplit.lean). The path frame receives each digest, swaps it with the sibling and passes both halves to BLAKE3.
* **Fused** sends the digest directly to the next compression. The compression frame takes the sibling and direction bit, constrains the swap and hashes the ordered pair. The leaf uses the same frame with direction fixed to zero.
* **Separate** forwards the digest to a dedicated swap frame, which sends its two outputs to the ordinary compression. This gives the same ordering using a sequence of calls to leaf chips.

Both [alternative layouts](../../lean/Bench/Merkle.lean) keep the position in the parent so the private fixture still reads the position before the siblings. They place each sibling directly in its consuming frame. The last digest returns to the parent for the conditional anchor check.

| Layout | Copy equations | Packed ports | Allocated frame words | Allocated gate packets |
|---|---:|---:|---:|---:|
| Parent | 4,494,366 | 70,578 | 2,065,096 | 2,036,200 |
| Fused | 4,461,664 | 70,082 | 2,064,136 | 2,035,704 |
| Separate | 4,494,430 | 70,608 | 2,065,160 | 2,035,960 |

The fused layout saves 512 message copies per level and adds one direction copy per compression, including the leaf. Across both paths that saves 32,702 equations. The compression uses 191 of 256 witness words instead of 186. The parent shrinks from 512 to 32 allocated words per invocation. All three fit the same global power-of-two domains.

## Reproduce

Run `./check prepare` first. From the repository root run

```sh
lake exe export_merkle_bench
cargo test --release --locked --features merkle-bench --lib compare_merkle_layouts -- --ignored --nocapture
```

The [test harness](../../src/composition/recovery/merkle_bench.rs) pins the two experimental kernel digests independently. The public Recovery constructor still accepts only the [original kernel](../../fixtures/recovery/kernel.blake3). The Lean membership certificate checks the original gate and copy layout. The alternatives have runtime checks only.
