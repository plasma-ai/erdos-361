# Matijasevick361 source provenance

The three Lean files in this directory hold excerpts taken from
[matejasevick/erdos361](https://github.com/matejasevick/erdos361/tree/27f45e7f84894993c1471e952608319aebc53eee/Erdos361)
at commit `27f45e7f84894993c1471e952608319aebc53eee`,
by Mateo Matijasevick (matejasevick), under the module prefix
`Matijasevick361`. Two of them are Principia Math's, from
[Principia-Math-Solutions](https://github.com/antoshashakov/Principia-Math-Solutions/tree/6d61f02a0d19dccb6aa65289d189d4203a055f72/erdos361),
where ChristianKudeba committed them on 2026-07-28 in
[`a645930f83bfb469b2a59772da3ffb6fbf605da7`](https://github.com/antoshashakov/Principia-Math-Solutions/commit/a645930f83bfb469b2a59772da3ffb6fbf605da7).
They are distributed under the Apache License 2.0, whose full text is in
[LICENSE-APACHE](LICENSE-APACHE). In `Asymptotics.lean`, Matijasevick's
[MIT-licensed changes](LICENSE) generalize a proof from Principia Math's
Apache-licensed `BasileGlue.lean`.

Principia Math's
[metadata](https://github.com/antoshashakov/Principia-Math-Solutions/blob/6d61f02a0d19dccb6aa65289d189d4203a055f72/erdos361/formalization.yaml#L145-L148)
credits Claude with the Lean formalization. Matijasevick's
[paper](https://arxiv.org/pdf/2611.17205v1#page=15) credits Claude with
assistance on his Lean formalization.

The files hold declaration excerpts from the matching files in `Erdos361/` of
matejasevick/erdos361. The line ranges refer to that pinned revision.

| File in `Matijasevick361/` | Lines | Contents | Origin and license |
| --- | --- | --- | --- |
| `Covering.lean` | 26–113, 117–156, 211–370 | `lemma1_holes`, the `hfold` definition and lemmas used by `lemma2_dense`, `modular_rep`, and `lemma2_dense` | The same lines of Principia Math's `BasileCovering.lean`. Apache 2.0 |
| `GoodCore.lean` | 237–266 | `roth_small_nat` | The same lines of Principia Math's `BasileGreedy.lean`. Apache 2.0 |
| `Asymptotics.lean` | 39–82 | `apPairs`, `GoodCoreM`, and `goodcoreM_fresh_pair` | Matijasevick's MIT-licensed generalization of `GoodCore` and `good_fresh_pair`, using code from Principia Math's `BasileGlue.lean` under Apache 2.0 |

In matejasevick/erdos361, `GoodCore.lean` is a byte-for-byte copy of
`BasileGreedy.lean`, and `Covering.lean` differs from `BasileCovering.lean`
in three comment lines (9, 118 and 655). This copy uses Principia Math's
wording for line 118, the only one of the three inside an excerpt.
`goodcoreM_fresh_pair` follows the proof of `good_fresh_pair` with the fixed
threshold 11 replaced by a parameter. Principia Math names these files after
a question posed by Basile Beyer de Ryke.

`LICENSE` is the full `LICENSE` of matejasevick/erdos361, including its
copyright notice. `LICENSE-APACHE` is the full `LICENSE` of
Principia-Math-Solutions, which names no copyright holder. Principia Math's
Lean files carry no copyright notice, and its repository has no `NOTICE`
file.

The extraction keeps the namespace of each retained declaration other than
`roth_small_nat`, gives each excerpt a Mathlib import, and closes the
namespaces where the files are cut.

This project pins Lean and Mathlib `v4.36.0`, and all three files were
changed. Each has a header that names its source and license and says that it
was modified, and uses `module` with public sections and targeted Mathlib
imports. `Covering.lean` and `Asymptotics.lean` expose their definitions to
dependent modules.

- `Covering.lean` drops the unused `Pointwise` scope, replaces both uses of
  `push_neg` with `push Not`, and uses `have` for the local `NeZero L` proof.
- `Asymptotics.lean` keeps the `Classical` scope and drops its other unused
  opens. The fresh-pair proof uses `ite_true` and `ite_false` for the renamed
  lemmas and uses `simp` where it already closes the goal.
- `GoodCore.lean` puts `roth_small_nat` in `Erdos361Asymptotics` to avoid a
  global name. Its proof is unchanged.
