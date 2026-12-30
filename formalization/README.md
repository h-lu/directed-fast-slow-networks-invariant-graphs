# Principal theorem formalization

Paper: [Invariant graphs, sharp regularity and first passage in directed fast–slow networks](../Network.pdf), Haibo Lu, Shanghai Institute of Technology. Frozen [commit](https://github.com/h-lu/directed-fast-slow-networks-invariant-graphs/tree/ae6d48eac5136b5dfdbb5d5a76e35800756650e8) and [DOI](https://doi.org/10.5281/zenodo.25776466).

Both frozen main results compiled and matched exactly. All 80 Solution modules passed local Lean replay; a separate Lean4Lean replay accepted 62,405 transitive constants from an empty environment. No protected Comparator or official con-ron result yet. All target proofs use only propext, Classical.choice and Quot.sound.

| Paper result | Declaration | Proof module |
| --- | --- | --- |
| Theorems 1.3 and 1.4, pp. 6–7 | `DirectedFastSlow.theorem_1_3, DirectedFastSlow.theorem_1_4` | [Solution](Solution.lean) |

[Challenge](Challenge.lean) preserves the exact frozen statements, with intentional proof placeholders separate from the proof-side [Solution](Solution.lean). Original Lean sources are byte-identical to the declared local proofs. The complete target set is in [comparator.json](comparator.json), and the grouped official checks are under comparators/. The [pinned workflow](../.github/workflows/lean.yml) requests full mechanical verification, not registry submission. No local caches or private history are distributed.

## Reproduction

In this directory with Lean 4.36.0 and pinned dependencies:

```sh
sha256sum -c SOURCES.sha256
lake exe cache get
lake build Challenge Solution
```

The Challenge intentionally has theorem placeholders. They are not part of the Solution or its proof dependencies. The official CI tracks independent verification. This is not a passing official result before it occurs.

## Attribution

Original Lean source is Apache-2.0; the original paper retains CC BY 4.0. Lean and Mathlib are pinned upstream packages. Tau Ceti commit [aa3cfad1274c06cff25f2b58848498b3c3f68d0f](https://github.com/TauCetiProject/TauCeti/tree/aa3cfad1274c06cff25f2b58848498b3c3f68d0f) retains its original licence and authorship. See [scope](../LICENSE-SCOPE.md).
