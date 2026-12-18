# Erdős Problem 361: exact values for forbidden subset sums

This Lean 4 project concerns [Erdős Problem 361](https://www.erdosproblems.com/361), as cataloged by Thomas F. Bloom. For a positive integer `n` and a real number `c > 0`, how many integers can we choose from `{1, …, ⌊cn⌋}` without any subset summing to `n`? Write `f_c(n)` for the maximum. Each chosen integer can occur at most once in a sum.

**For every fixed real `c > 0`, Lean proves an exact formula for `f_c(n)` for all sufficiently large `n`.** The [arithmetic tables](blueprint/counts.md) use floors, square roots, divisibility tests and exact comparisons with rational cutoffs. They require no search over subsets. For `0 < c < 1`, the proof gives no numerical threshold. For `c ≥ 1` the formula simplifies to `⌊cn⌋ − ⌈n/2⌉` for every positive `n`.

**Verification.** After an incremental build on macOS, Comparator checked all fourteen targets and Lean's default kernel accepted the solution. The verification reported here covers that kernel alone. [Verification details](formalization.yaml#L593-L609)

A separate finite search computes `f_c(n)` for every `n`, including those below the threshold. It takes the integer endpoint `⌊cn⌋` as input and can take exponential time. In Lean, taking the floor of an arbitrary real is noncomputable. At `n = 0` the empty subset sums to zero, so no set qualifies. The Lean definition gives `f_c(0) = 0` for this empty family.

How irregularly does the answer depend on `n`? For `0 < c < 1`, `f_c(n)/n` has no limit. Its subsequential limits are exactly the finitely many values of a periodic coefficient `L_c(n)`. For each `c` there is a positive integer `P` such that `gcd(n, P)` determines `L_c(n)`. For example, at `c = 1/3` the ratio tends to `1/6` along odd targets, to `1/9` along even targets not divisible by three, and to `1/12` along multiples of six.

| Result | Range | Lean statement |
| --- | --- | --- |
| Exact maximum by arithmetic tables | Each fixed `c > 0`, all sufficiently large `n` | `eventual_exact` |
| Bounded error after the linear and square-root terms | Each fixed `c > 0`, all sufficiently large `n` | `square_root_bound` |
| Exact maximum at both the strict and inclusive cutoffs at `n/k` | Each fixed positive integer `k`, all sufficiently large `n` | `reciprocal_exact` |
| Finite search for `f_c(n)` | Every `c > 0` and every `n ∈ ℕ`, including zero | `all_targets` |
| Exact maximum by pairing | `c ≥ 1`, every positive `n` | `maximumSizeReal_eq_of_one_le` |
| Nonconvergence of `f_c(n)/n` | `0 < c < 1` | `maximumSizeReal_no_limit` |

The [companion paper](paper/forbidden_subset_sums.pdf) and the blueprints for the [exact formula](blueprint/exact.md) and [leading term](blueprint/proof.md) explain the arguments. The Lean proofs do not assume any result from the paper.

Plasma AI developed the leading-term argument with GPT-6.2 Sol, Qwen4 Max and Claude Opus 5.5, building on the work credited below. AI agents wrote the Lean formalization under human direction. Codex agents also worked on the exact counts and the square-root estimate. `formalization.yaml` records the known models and tools.

## The argument

**An example.** Take `c = 12/25` and `n = 150t` for a positive integer `t`. The largest allowed integer is `72t`. Let `j` be the largest integer with `j(j + 1)/2 ≤ 6t`. Take every integer in `[1, j]` and in `[50t, 72t]`. Two distinct integers in the upper interval sum to at most `144t − 1`, and all the small integers together sum to at most `6t`. Three distinct integers in the upper interval already sum to more than `150t`. Thus the set avoids `150t`. For all sufficiently large `t`, the matching upper bound in `Erdos361/Exact/HalfExact.lean` gives

```
f_{12/25}(150t) = 22t + 1 + ⌊(√(48t + 1) − 1)/2⌋.
```

**The square-root term.** The small integers contribute `√(12t) + O(1)` extra elements. More generally, for each fixed `c > 0` the following formula has an error bounded by a constant depending only on `c`.

```
f_c(n) = n · L_c(n) + R_c(n) + O_c(1).
```

For `0 < c < 1/2` put `k = ⌊1/c⌋`. If `L_c(n) = c − 1/(k + 1)`, then `R_c(n) = √(2(1 − kc)n)`. In every other case, including `c ≥ 1/2`, `R_c(n) = 0`. The correction also vanishes at reciprocal cutoffs. Let `P` be the least positive integer for which `L_c(n)` depends only on `gcd(n, P)`. The correction either vanishes identically or occurs precisely at positive multiples of `P`.

**The exact count.** For `0 < c < 1` put `s = min(c, 1 − c)`. Each row of the tables gives two counts, one at `s` and one at `1 − s`. For `c ≤ 1/2` use the left column with `M = ⌊sn⌋`. For `c > 1/2` use the right column with `N = ⌈sn⌉ − 1`, so `n − N − 1 = ⌊(1 − s)n⌋`. This difference matters when `sn` is an integer. The proof identifies the possible shapes of large sets that avoid `n`. For each shape it bounds the number of elements, including those outside the main construction. Explicit constructions attain the largest count.

**The leading term.** Three families of sets determine the coefficient for `0 < s ≤ 1/2`. The first takes integers in a union of intervals. The second chooses a prime that does not divide `n` and sets a different lower cutoff in each residue class. The third takes multiples of a prime power that does not divide `n`. Each construction avoids `n` even if summands may repeat.

For each fixed `s`, only finitely many constructions need to be tested. Counting their elements gives a density for each construction, measured relative to `n`. The largest density gives `L_s(n)`. The divisibility tests determine which constructions are available. Pairing `x` with `n − x` gives `L_c(n) = c − 1/2 + L_{1−c}(n)` for `1/2 < c < 1`.

## Literature and scope

Plasma AI makes no claim of priority. Erdős and Graham ask about positive integers strictly below `n/k`. We treat both that convention and the inclusive cutoff `⌊n/k⌋`. Alon proved that `f_{1/2}(n)/n → 1/6` along even targets. We use his argument with arithmetic progressions. [Erdős and Graham, p. 59](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=55) · [Alon, Proposition 2.5](https://doi.org/10.1016/0022-314X(87)90061-8)

Adenwalla gave constructions using intervals and multiples of a prime. StijnC gave the pairing argument for `c ≥ 1`, suggested taking multiples of the least prime power that does not divide `n` and proposed periodic dependence on `n`. For `c = 3/4`, StijnC gave examples using residue classes modulo 3 and 5. [Adenwalla](https://www.erdosproblems.com/forum/thread/361#post-962) · [StijnC](https://www.erdosproblems.com/forum/thread/361#post-964) · [Modulo 3](https://www.erdosproblems.com/forum/thread/361#post-966) · [Modulo 5](https://www.erdosproblems.com/forum/thread/361#post-1164)

Kenta Kitamura proved `f_c(n) = Θ(n)` in Lean for every fixed `c > 0`. Principia Math, Beyer de Ryke and Matijasevick proved nonconvergence of `f_c(n)/n` for `0 < c < 1`. ChanTinPing reports both the lower and upper limits. [Kitamura](https://github.com/KitaKen1/erdos-361-asymptotic/tree/01376b8a64e4814a006ed1f44cbf270b2a3fbd37) · [Principia Math](https://github.com/antoshashakov/Principia-Math-Solutions/tree/6d61f02a0d19dccb6aa65289d189d4203a055f72/erdos361) · [Beyer de Ryke](https://drive.google.com/file/d/1ltZiJN3Z4CFcrjWuLHKrxjBtLqAvq4pA/view) · [Matijasevick](https://arxiv.org/abs/2611.17205v1) · [ChanTinPing](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/README.md)

[Zhuang, Li, Cai and Yang](https://github.com/dyzz/erdos-361/releases/tag/v1.0.0) formalized the first-order asymptotic for every fixed `c > 0` in Lean. The [Lean project hosted by `daizisheng`](https://github.com/daizisheng/erdos-361/blob/2f35df02900c07b2cadf7697d6a34383d18d592c/README.md) also reports the least period of the leading coefficient for `0 < c < 1` and the limiting distribution of `f_c(n)/n`.

Adam Henriksson's [preprint](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/219df9cc8dd0cfd1461c825643b48ac1f3aa37dc/erdos-361/Erdos-361-forbidden-subset-sums.pdf) gives a finite recurrence and states that a table indexed by `gcd(n, Q)` approximates `f_c(n)/n` to any prescribed accuracy for all sufficiently large `n`. Our proof gives computable bounds for the period and threshold of this approximation.

Cinna Davis's project gives exact counts at and near reciprocal cutoffs. The triangular correction near these cutoffs already appears in Theorem 2. We formalize both formulas in Theorem 1 for `k ≥ 2` and adapt the restricted-sum argument in Section 4. Davis's uniform theorem at the least nondivisor also gives the counts in the multiples row of our tables for sufficiently large `n` when `(q − 1)s < 1`. Here `s` is fixed and `q` is the least positive integer that does not divide `n`. [Davis, Theorems 1 and 2](https://github.com/1337isnot1337/solved-conjectures/blob/d169ea9ce6420e28ffe3ad8ca42cd1f5d04a047f/results/erdos-361-critical/PROOF.md#1-exact-results) · [Restricted sums](https://github.com/1337isnot1337/solved-conjectures/blob/d169ea9ce6420e28ffe3ad8ca42cd1f5d04a047f/results/erdos-361-critical/PROOF.md#4-exact-counting-for-the-interval) · [Uniform theorem](https://github.com/1337isnot1337/solved-conjectures/blob/bb85c957b5aed5b8ac713c5df6b057b7c2a65bef/research/erdos-361/PROOF.md)

Our upper bound for the leading term at reciprocal cutoffs follows the method of Principia Math and Matijasevick, using sumset estimates of Lev. [Song et al.](https://doi.org/10.5281/zenodo.24368074) and [the Omega Institute](https://github.com/the-omega-institute/trureturing/blob/08a5a4753f63963d18d15e112a5f0da4fec15187/Library/ArithUnits/matijasevick2026forbiddensubsets.md) also use Lev's estimates to obtain a linear range for the inverse theorem. The proof for general cutoffs also uses Vosper's theorem. The table approximation uses the graph construction of Král', Serra and Vena and periodicity of the kind studied by Kamiya, Takemura and Terao. [Lev](https://doi.org/10.1006/jnth.1997.2012) · [Vosper](https://doi.org/10.1112/jlms/s1-31.2.200) · [Král' et al.](https://doi.org/10.1016/j.jcta.2008.12.003) · [Kamiya et al.](https://doi.org/10.1007/s00026-011-0105-6)

## Publication layout

`Challenge.lean` imports only Mathlib. It states fourteen comparison targets with deliberate `sorry` placeholders and proves the helper `exists_nondivisor` directly. `Solution.lean` imports the proof development and proves all fourteen targets. `comparator.json` selects them for [Comparator](https://github.com/leanprover/comparator) and allows `propext`, `Quot.sound` and `Classical.choice`.

The opening table lists six of the fourteen targets in the `Erdos361` namespace. The remaining eight describe the leading term and its approximation.

- `leading_term` gives the coefficient for every positive real cutoff. `reciprocal_leading_term` and `strict_reciprocal_leading_term` give it for both endpoint conventions at `1/k`.
- `gcd_table_approximation` and `real_gcd_table_approximation` approximate `f_c(n)/n` to any prescribed accuracy for sufficiently large `n` using a rational table indexed by `gcd(n, Q)`. `limiting_profile` identifies the unique profile that admits these uniform approximations and agrees asymptotically with `f_c(n)/n`.
- `computed_gcd_table_approximation` and `computed_real_gcd_table_approximation` give an algorithm for computing the table and its threshold. For a positive rational tolerance `ε`, a positive rational approximation to `c` within `ε/3` suffices. The threshold applies only to this approximation result.

`scripts/StatementCheck.lean` reproduces the definitions from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/3fa745850e48108a793e2fd06e1e5560650a1a50/FormalConjectures/ErdosProblems/361.lean) and proves that `subsetSumAvoidanceNumber c n` equals `maximumSizeReal c n`. Its theorem `StatementCheck.erdos_361` applies `all_targets` to recover the entire function by finite search. The least gcd period, the full set of subsequential limits and the period test for the square-root correction lie outside the fourteen targets. The script checks the first two separately.

The proof of the exact count and square-root estimate starts in `Erdos361/Exact/DirectFormula.lean`. The finite search is in `Erdos361/Exact/ExactSearch.lean`. `Erdos361/Certificates/` contains the witnesses for the finite comparisons. Lean checks these witnesses during the build. The programs that found them are outside the repository.

`Erdos361/RegularPairRectangle.lean` adapts the finite-set estimates of `RegularPairDiscrepancy.lean` and `RegularPairDegrees.lean` from [Plasma AI's Erdős 1017 formalization](https://github.com/plasma-ai/erdos-1017/tree/cdac1d10ae8d69428ce17f9762e1f83303615a78/Erdos1017/IntegerTransfer). `Erdos361/CycleRemovalCleaning.lean` adapts `FixedDensityCleaning.lean` from the same formalization and Mathlib's [triangle-removal proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Triangle/Removal.lean) by Yaël Dillies and Bhavik Mehta, whose copyright header it keeps.

Four vendored libraries live under `vendor/`, each under its own directory with its upstream license and a provenance README.

- `vendor/misc-yd/` holds two unchanged modules from [YaelDillies/misc-yd](https://github.com/YaelDillies/misc-yd/tree/f2f1d413b681dfd7a0f0e8481aee3ab7e0bae7ba) under Apache-2.0. They supply the proof of Kneser's addition theorem by Mantas Bakšys and Yaël Dillies.
- `vendor/matijasevick/` holds three excerpts from [Mateo Matijasevick's formalization](https://github.com/matejasevick/erdos361/tree/27f45e7f84894993c1471e952608319aebc53eee). `Covering.lean` and `GoodCore.lean` come from [Principia Math](https://github.com/antoshashakov/Principia-Math-Solutions/tree/6d61f02a0d19dccb6aa65289d189d4203a055f72/erdos361) under Apache-2.0. In `Asymptotics.lean`, Matijasevick's MIT-licensed changes generalize a fresh-pair lemma from Principia Math's Apache-licensed `BasileGlue.lean`.
- `vendor/open-math-agents/` holds three modules adapted from [Left to Solve's formalization](https://github.com/lefttosolve2/open-math-agents/blob/08673a086d873c7356819d670227d6bc3c7516d8/proofs/Erdos360.erdos_360.R1.H4.R1.H3.lean) under Apache-2.0. The [upstream contributor](vendor/open-math-agents/README.md) is `green-notes`. These modules supply Kneser and Lev sumset lemmas.
- `vendor/vosper-theorem/` holds six modules adapted from [Matt Palmer's formalization](https://github.com/mattppal/vosper-theorem/tree/ffae7d877258df38fb661d6d2bc2ea8295f02b93) under Apache-2.0. They supply Vosper's theorem for critical sumsets in prime cyclic groups.

The Lean formalization, project code, [companion paper](paper/forbidden_subset_sums.tex) and blueprint are licensed under [Apache 2.0](LICENSE). Third-party code carries its own terms.

Every Lean file starts with `module` after any license header. No file imports all of Mathlib. `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` fix the Lean and Mathlib versions.

Run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean scripts/StatementCheck.lean
```

The full build includes `Challenge` and therefore reports fourteen intentional `sorry` warnings. To build only the solution and its dependencies, run `lake build Solution`. On machines with limited memory, use `LEAN_NUM_THREADS=1 lake build`.

The `scripts/` directory includes three checks from the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate). `check-lean-sources.py` checks module headers and the 10,000-line limit, and `validate-formalization.rb` checks `formalization.yaml`.

- **Local comparison.** On Linux with `bwrap`, run `bash scripts/verify-comparator.sh`. The template script runs Comparator with the Lean toolchain's NanoDa and con-ron as external kernels.
- **Hosted comparison.** A maintainer or authorized contributor can start the [Palomar preflight](.github/workflows/palomar.yaml) manually. Under the [pinned verification policy](https://github.com/PalomarRegistry/PalomarSubmission/blob/371b10270cd842146ac1d535cfa756092da526ff/README.md#L281-L309), Lean checks the proof through Comparator. The workflow then checks the same solution export with con-ron. If con-ron cannot decide, con-leche takes over. If neither decides, verification stops. NanoDa runs as an advisory check. Recognized NanoDa capacity or resource limits produce warnings. Other NanoDa failures count as rejections. A rejection by any kernel blocks acceptance.

A manual run with Lean and NanoDa alone cannot establish the hosted result.

## Citation

```bibtex
@misc{PlasmaAI:erdos-361,
  author = {{Plasma AI}},
  title = {{Erdős Problem 361: exact values for forbidden subset sums}},
  howpublished = {\url{https://github.com/plasma-ai/erdos-361}},
  year = {2026}
}
```
