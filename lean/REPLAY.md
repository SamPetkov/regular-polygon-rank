# Reproducing the verification

Start in the `lean/` directory with Elan installed. The toolchain file selects Lean 4.31.0. The Lake configuration pins Mathlib to commit `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

```bash
lake update
lake exe cache get
lake build RegularPolygonRank
lake env lean CheckAxioms.lean
lake env leanchecker --verbose RegularPolygonRank
```

Check the exit status of every command. The fourth command prints the axioms for 46 selected declarations. Each list must be a subset of `propext`, `Classical.choice` and `Quot.sound`. Some proofs use no axioms. The last command asks the independent checker to replay the built library, including the imported modules.

The [verification record](VERIFICATION.md) describes the release check. Differences in elapsed time or the order of parallel build messages do not change the mathematical statements.
