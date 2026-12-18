# Fold dimensions for outer privacy

Run `python3 benchmarks/offline-privacy/check.py` from the repository root.
The check also runs as part of `./check privacy`. It needs Python 3.10
or newer and uses no randomness or other dependencies.

[Query.lean](../../verification/Privacy/Query.lean) explains the proof.
For every fold the script computes a conservative set of free leading
indices after opening the new leaves, reserving three lanes in the first
fold and compensating the inherited readings. It verifies the following.

* Each odd mask has a matching even mask. All terminal entries are marked.
* The remaining space has at least one more dimension than the local
  disclosure. Each relevant index bit takes both values.
* Both the number of independent local scalars and the degree of any
  ordinary or doubled minor fit the 512 limits in
  [Crossing.lean](../../verification/Privacy/Crossing.lean).

[Fold.valid](../../verification/Privacy/Folds.lean) checks the pivot and
dimension conditions in Lean. The proof constructs the minors for
arbitrary lower corrections without invoking this script. The script
provides a separate calculation and checks selected Rust parameters.
It does not certify Rust correspondence or measure failure probabilities.
For RSM4, [Lean bounds exceptional scalars](../../docs/verification/rank-free.md)
for every fixed set of positions. The prover does no elimination.
