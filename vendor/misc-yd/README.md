# MiscYD source provenance

The two Lean modules in this directory are taken from
[YaelDillies/misc-yd](https://github.com/YaelDillies/misc-yd/tree/f2f1d413b681dfd7a0f0e8481aee3ab7e0bae7ba/MiscYD/AddCombi/Kneser)
at commit `f2f1d413b681dfd7a0f0e8481aee3ab7e0bae7ba`,
by Mantas Bakšys and Yaël Dillies. They are distributed under the Apache
License 2.0, whose full text is in [LICENSE](LICENSE).

They are `MiscYD/AddCombi/Kneser/Kneser.lean`, which proves Kneser's addition
theorem, and `MiscYD/AddCombi/Kneser/MulStab.lean`, which it imports, not the
whole upstream library. Lake preserves their upstream module paths, including
the import of `MulStab.lean`.

This project pins Lean and Mathlib `v4.36.0`. Both modules and the full
license are byte-for-byte copies.
