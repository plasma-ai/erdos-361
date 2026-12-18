# OpenMathAgents source provenance

The three Lean modules in this directory are taken from
`proofs/Erdos360.erdos_360.R1.H4.R1.H3.lean` in Left to Solve's
[lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/08673a086d873c7356819d670227d6bc3c7516d8/proofs/Erdos360.erdos_360.R1.H4.R1.H3.lean)
at commit `08673a086d873c7356819d670227d6bc3c7516d8`,
under the module prefix `OpenMathAgents`. The contributor
[green-notes](https://github.com/lefttosolve2/open-math-agents/commit/1732183e0bfd62fee7352e4ad87a93761aa96ed5)
credits the agent `antigravity` and the model `gemini-4` for the proof.

The file proves one reduction step of Erdős Problem 360 using Kneser's theorem
and results of V. F. Lev,
[*Consecutive integers in high-multiplicity sumsets*](https://doi.org/10.1007/s10474-010-0026-6)
([arXiv:0806.4580](https://arxiv.org/abs/0806.4580)). The upstream names
`lev_thm5`, `lev_lemma1`, `lev_prop1` and `lev_thm4` follow that paper's
Theorem 5, Lemma 1, Proposition 1 and Theorem 4.

Upstream's `NOTICE` lists every Lean file in `proofs/` under the Apache License
2.0, including proofs merged without an explicit license line before
November 29, 2026. [LICENSE](LICENSE) and [NOTICE](NOTICE) are byte-for-byte
copies of the upstream files at the pinned commit.

| File in `OpenMathAgents/` | Upstream lines | Contents |
| --- | --- | --- |
| `Kneser.lean` | 8–128, 134–204, 871–985 | `addStab`, `subFin` and their lemmas, `kneser_two`, `sumFinset` and its lemmas, and `kneser_multi` |
| `LevGrowth.lean` | 987–1530 | `nat_cauchy_davenport_multi` and `lev_thm5` |
| `Lev.lean` | 1532–2422 | `lev_lemma1`, `lev_prop1`, `lev_thm4`, `extend_chain` and `lev_cor1`, upstream's `OMA.solution` |

The upstream file imports `OMAReductions.R_Erdos360_erdos_360_R1_H4_R1` only
for the [statement `H3`](https://github.com/lefttosolve2/open-math-agents/blob/08673a086d873c7356819d670227d6bc3c7516d8/reductions/Erdos360.erdos_360.R1.H4.R1.lean#L31-L38)
that `OMA.solution` proves. Nothing from that module is vendored.

This project pins Lean and Mathlib `v4.36.0`, and all three files were
changed. Each has a header that names its source and license and says that it
was modified.

- All three files use `module` with public sections and targeted Mathlib
  imports, put their declarations in the namespace `OpenMathAgents`, and wrap
  lines longer than 100 characters.
- The definitions `addStab`, `subFin` and `sumFinset`, the main theorems, and
  the lemmas that other files or callers need are public and have docstrings.
  The other upstream declarations stay `private`.
- `Kneser.lean` drops upstream's own proof of Kneser's theorem for two sets,
  `kneser_aux`, with the three lemmas only it used (`card_subFin_dvd_add`,
  `card_coset_diff_le` and `kneser_aux_coset_le`; upstream lines 129–132 and
  205–870). `kneser_two` keeps its statement and is proved from misc-yd's
  `Finset.add_kneser` in [`../misc-yd`](../misc-yd), through a new private
  lemma `subFin_addStab`.
- `Lev.lean` restates `OMA.solution` as `lev_cor1`, Lev's Corollary 1. In place
  of `8 ≤ ℓ`, `1 ≤ q` and `3 * q ≤ ℓ * (m - 2)` it takes any `κ` with
  `q - 1 ≤ (κ + 1) * (m - 2)` and `2 * κ + 2 ≤ ℓ`, and it concludes
  `Finset.Icc a b ⊆ sumFinset S` in place of writing each `t` in the interval
  as a sum. `H3` follows with `κ = (q - 2) / (m - 2)`. The proof drops its
  derivation of `κ` and uses `mem_sumFinset_iff` to conclude membership
  in the sumset. Upstream's `Solution` section joins the `Lev2010` section.
- `Lev.lean` uses `dite_eq_left` and `dite_eq_right` for the deprecated
  `dif_pos` and `dif_neg`, and the case name `ind` in place of `h` for
  `Nat.strong_induction_on`.
