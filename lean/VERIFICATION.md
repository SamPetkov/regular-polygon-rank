# Verification on 17 December 2026

Lean 4.31.0 elaborated the 6 proof modules in `RegularPolygonRank/`. Each compiled module passed a separate `leanchecker --verbose` replay. The import file [`RegularPolygonRank.lean`](RegularPolygonRank.lean) was then compiled against those same modules and passed its own replay. The check used prebuilt dependencies with Mathlib at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

[`CheckAxioms.lean`](CheckAxioms.lean) printed the dependencies of 46 selected declarations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. Of these declarations, 2 used no axioms.

See the [statement guide](SCOPE.md) for the hypotheses and the arguments that remain outside Lean. The [replay instructions](REPLAY.md) give the Lake commands for a fresh checkout.

## SHA-256 of the release inputs

```text
403d54aa17988a126f3493a37805f96c1b960b800b2b850ad2723831a72f3368  CheckAxioms.lean
dc7aefd002cc78cccedb8eeca3b35ea42bd9e2df52bb1fe42cfce31971bdcd47  RegularPolygonRank.lean
ed4d1fb6063cd72372d2a1a71a130d26a62bd7cce90aa7e373b91491e373e767  RegularPolygonRank/ChebyshevCert.lean
13de8568c93f0cd73c5cb50722273c6a4819f0d62ab7b155709a2d5f26fc75ba  RegularPolygonRank/Defs.lean
c139347bfbdcfc48ca161811476d01287d1fe11d3792cbdfeacec8d2b49983b1  RegularPolygonRank/Obstruction.lean
a890f6b08be04e7584fd04d572a73563a1084154a5699f91f32656cfee53ade2  RegularPolygonRank/SlackMatrix.lean
1b208e3d60a4f2a3c70445cea06ea7bede5c2bd6c4db5ddc94317acba8919433  RegularPolygonRank/UpperBound.lean
c596440a6fb1762dbffa7c25f67ea3764b6d7ffff039d904689a178c54e13e69  RegularPolygonRank/Witnesses.lean
b74b16276073f44a46cc6b0b7f3f38065b10a52a4416d81044e7d9c2571f26a3  lakefile.toml
efac0b94923b2d8b6840cd35be9177ad0fc5ab2332f4f4311c98712cee92fdee  lean-toolchain
```
