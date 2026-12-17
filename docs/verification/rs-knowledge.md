# RSM2 knowledge soundness in the typed game

For proof bytes and a single compression oracle, start with the
[compression theorem](rs-compression.md). The query units and bounds differ.

Run `./check rs-knowledge`. Start with [Reference.lean](../../verification/Boundary/Reference.lean).
Go straight to `knowledge_soundness`. Its statement contains the whole
game and the failure event. Read `verify` and `extract` for the algorithms.
The intervening replay lemmas are internal to the proof.
The [audit](../../verification/AuditTyped.lean) writes both theorem signatures,
the oracle equations, the transfer rules and the axiom report to
`target/typed-review.txt`.

## What does the theorem say?

Fix a certified circuit and any layout. An adversary makes adaptive
oracle calls and submits the 200 public bytes and typed proof messages.
The verifier continues with the same oracle. The probability that **the
verifier accepts and the extractor fails to return a transfer opening
those exact bytes** is at most `q / 2^128 + 4 q (q + 1) / 2^256`.

This is a joint probability. It gives no lower bound on honest acceptance.
The theorem uses [`maxCalls`](../../verification/Boundary/Ideal.lean)
to set *q* to the longest path in the combined query tree. This counts repeated keys, speculative trials and
verification. The maximum also ranges over branches with inconsistent
answers to repeated queries, which can make the bound conservative.
Each new key gets an independent uniform answer. One trial can return
many field elements. For example,
a position trial reserves a work tag, an ordered sample of distinct
positions and a tape of 64 candidate words. The typed verifier sees the
tag and sample through [`reveal`](../../verification/Ironwood/Outer/Link.lean).
The tape supports the simulation of duplicate draws and exhaustion.
Each Merkle compression costs one call.

## What needs human review?

1. **The game.** Read `Proof`, `stamp` and the definition of `run` inside
   `knowledge_soundness`. Structured
   [keys](../../verification/Ironwood/Online/Log.lean) bind the 200 public
   bytes directly, along with the branch identifiers and roots. Merkle
   compression has a separate domain. Check whether that idealization
   describes the intended protocol.
2. **Acceptance.** Follow `verify` to [the inner rounds](../../verification/Boundary/VerifyInner.lean),
   `bridge` and [the RS stages](../../verification/Boundary/VerifyOuter.lean).
   The inner proof carries masked messages and 31 trial identifiers.
   Lean checks the order of the 31 inner draws, from the packet
   and skip through 21 sumcheck rounds, one mix and seven Frobenius rounds.
   Each [inner query](../../verification/Boundary/InnerTrial.lean) includes
   the function mapping each possible pad to its clear request. One draw
   serves all pads. Within an inner branch, Lean proves that two verifier
   queries reuse an answer exactly when their labels and requests agree
   for every pad. The type conversions and price proofs cannot distinguish
   queries. Lean also derives the common replay from verifier success,
   even in the presence of unrelated trials.
3. **The target.** Read `failure` and [`Opens`](../../lean/Security/Opening.lean).
   Compare the [transfer rules](../../lean/Spec/RecoveryJoinSplit.lean)
   with the transaction you intend to authorize. Check that the supplied
   circuit is the intended one.
4. **The algorithm and cost.** Read `extract` and `extraction_cost`.
   Lean proves the counted algorithm returns the same result. Review
   the cost of implementing each operation below.

### Why can the layout be arbitrary?

The verifier builds its claim using the same private addresses the
extractor reads. [Restoration](../../verification/Ironwood/Composition/Layout.lean)
takes the first 13 packed words from the statement and reads a missing
private word as zero. Even if two addresses coincide, acceptance still
has to support a satisfying assignment under that interpretation. A bad
layout can prevent honest proofs from passing.

To apply the theorem to the Rust allocation, use the checked placement's
[`p.layout`](../../verification/Boundary/Layout.lean) and compare the
addresses with the implementation. The [Recovery privacy proof](rs-rank.md)
uses coverage to establish the bridge equation. `./check rs-placement`
checks the exported allocation for this application.

### What binds the statement?

The [composition proof](../../verification/Ironwood/Composition/Knowledge.lean)
uses the first stamp to select the instance for each branch. The adversary
can choose a branch after seeing answers, but changing the statement
changes the structured keys. The composition proof accounts for collisions
and late guesses when relating earlier tree snapshots to the final log.

This is a mathematical verifier. Relating Rust to it requires checking
the byte parser, how the streaming hash binds the statement and trial
identifiers, the representation of masked requests, challenge sampling
and exhaustion, and the separation from Merkle compression. The theorem
makes no concrete BLAKE3 security claim.

## How does extraction work?

1. Verification saves the three roots, fold paths and final column.
   The 27 entry and five final equations determine the 32 missing
   coordinates alongside the 96 supplied.
2. Build a [reverse index](../../verification/Boundary/Index.lean) from
   each Merkle digest to its producing compression input. The
   [backward pass](../../verification/Boundary/BackwardPass.lean) uses
   no new oracle calls or prover rewinds.
3. Recover partial words from the three Merkle roots. The log argument
   proves that, outside the charged events, these words agree with
   the earlier snapshots used in the soundness proof. The extractor
   can wait for the completed log.
4. Work backwards through the [three stages](../protocol/rs.md).
   At each stage the recovered child and the fold path select the
   agreement set. Use that set to decode each parent lane. The
   [list bounds](../../verification/Ironwood/Outer/ReedSolomon.lean) control error
   probabilities. The algorithm never enumerates those lists.
5. Restore the packed witness from the private addresses and the public
   statement. [Read each 64-bit word](../../verification/Boundary/Packed.lean)
   from the low or high half of its field element. The
   [transfer decoder](../../lean/Proofs/Transaction/Transfer.lean) uses the
   circuit's root groups to locate the spending key, notes and paths.

The verifier uses the circuit and its dimensions. The extractor takes
only the root groups, private address map, statement, verifier outputs
and compression history. The theorem uses the circuit certificate to
connect these inputs to the transfer rules. The cost bound holds for
arbitrary root groups and address maps.

The [normalized additive basis](../../verification/Ironwood/Outer/Additive.lean)
multiplies the normalized vanishing factors selected by the bits of
each coefficient index. Its elements have distinct degrees from zero
to *k* − 1. Lean proves that the resulting linear map is invertible.
The [decoder](../../verification/Ironwood/Outer/ReedSolomon.lean)
returns to those coordinates after polynomial recovery.

## What is counted?

[`Reference.extraction_cost`](../../verification/Boundary/Reference.lean)
counts `Reference.inspect` after verification finishes the terminal solve.
The index scans the completed compression log once. Each entry retained by
[`treeLog`](../../verification/Ironwood/Commitment/TreeLog.lean) writes
exactly 256 trie edges, one per bit of the output digest. Other entries
write none. Even an overwrite traverses the full path. Recovery then
uses at most 7,733,245 reverse probes and exactly 342 witness reads.
Once the [backward pass](../../verification/Boundary/DecodeInventory.lean)
starts, it charges these 64 full-field column decodes, even if transfer
conversion fails.

| Stage in reverse order | Positions per word | Degree below | Decodes |
|---|---:|---:|---:|
| 3 | 131,072 | 128 | 32 |
| 2 | 262,144 | 4,096 | 16 |
| 1 | 1,048,576 | 65,536 | 16 |

These are mathematical operations. Implementing and pricing the solvers,
basis conversion, support selection and field arithmetic remains a human
review task. This is not a machine-time or memory bound.
