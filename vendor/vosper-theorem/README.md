# Vosper source provenance

The six Lean modules in this directory are taken from
[mattppal/vosper-theorem](https://github.com/mattppal/vosper-theorem/tree/ffae7d877258df38fb661d6d2bc2ea8295f02b93)
at commit `ffae7d877258df38fb661d6d2bc2ea8295f02b93`,
by Matt Palmer, under their upstream module names. Upstream's
[metadata](https://github.com/mattppal/vosper-theorem/blob/ffae7d877258df38fb661d6d2bc2ea8295f02b93/formalization.yaml#L95-L100)
lists Cursor Cloud Agent and the model Cursor Grok 4.6 for the Lean proofs.
Git lists `Cursor Agent` as the commit author. The modules are
distributed under the Apache License 2.0. [LICENSE](LICENSE) is a byte-for-byte
copy of the upstream file, and upstream has no `NOTICE` file.

They prove Vosper's theorem (A. G. Vosper,
[*The Critical Pairs of Subsets of a Group of Prime Order*](https://doi.org/10.1112/jlms/s1-31.2.200),
J. London Math. Soc. **31** (1956), 200–205). Let `p` be prime and let
`A, B ⊆ ZMod p` have at least two elements each. If `|A + B| = |A| + |B| - 1`
and `|A + B| ≤ p - 2`, then `A` and `B` are arithmetic progressions with the
same nonzero difference.

| File in `Vosper/` | Upstream file | Contents |
| --- | --- | --- |
| `Basic.lean` | `Vosper/Basic.lean` | Translations and sumsets in `ZMod p` |
| `AP.lean` | `Vosper/AP.lean` | `apSegment`, `IsAP` and their lemmas |
| `Overlap.lean` | `Vosper/Overlap.lean` | A set that meets a translate in all but one point is a progression |
| `Transform.lean` | `Vosper/Transform.lean` | The Davenport transform |
| `OneSided.lean` | `Vosper/OneSided.lean` | The one-sided theorem, by induction through Davenport transforms |
| `Theorem.lean` | `Vosper/Theorem.lean`, `Solution.lean` | `vosper` |

Upstream's `Solution.lean` only restates `vosper_proved` as `vosper`. The
vendored library omits the standalone `Challenge.lean` and `Solution.lean`,
the root `Vosper.lean`, scripts and metadata.

This project pins Lean and Mathlib `v4.36.0`, while upstream pins
`v4.32.0`. All six files were changed. Each keeps its upstream copyright header
and adds a modification notice.

- All six files use `module` with public sections and targeted Mathlib
  imports, and their module docstrings have titles.
- `Theorem.lean` names the main theorem `vosper` in place of `vosper_proved`.
  Its docstring comes from upstream's `Challenge.lean` with the page range
  corrected.
- The definitions `apSegment`, `IsAP`, `davenportTransform` and
  `davenportRemainder`, the main theorems, and the lemmas that other files use
  are public and have docstrings. The other upstream lemmas stay `private`.
- Lemmas that the proof does not use are dropped: `prime_fact`,
  `card_sdiff_univ`, `two_le_sdiff_iff`, `cauchy_davenport_lt` and
  `card_add_plus_two_lt` from `Basic.lean`; `apSegment_zero`,
  `nsmul_eq_zero_of_lt`, `IsAP.vadd`, `IsAP.of_vadd` and `IsAP.vadd_iff` from
  `AP.lean`; and `davenportRemainder_subset` from `Transform.lean`.
- `OneSided.lean` drops `set_option maxHeartbeats 800000`, which its proofs do
  not need, wraps one line longer than 100 characters, and uses the case name
  `ind` in place of `h` for `Nat.strong_induction_on`.
- Local `Fact` and `NeZero` proofs use `have` in place of `haveI`.
