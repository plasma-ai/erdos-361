module

public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.Reciprocal.RepeatedSumset

/-! # Statements of the shared lemmas

Limits are taken along filters on the targets (see `Erdos361.UpperBound.Shared.Basic`). Most lemmas
hold along any filter `l ≤ atTop`. Along an ultrafilter `U`, every bounded index is eventually
constant.

The pair cap and donor bounds use `s = 11/26`, `B = 37/364` and targets divisible by `420`. The
pair cap assumes `a ≥ a₀ = 1/24`. The middle rows use `PairSaturation`, `PairCapRows` and
`PairCapRank` at other parameters as well. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Shared

open OpenMathAgents (sumFinset addStab)

/-! ## Extraction and site bound -/

/-- **Extraction.** Along an ultrafilter finer than any given filter of large targets, the
normalized prefix counts converge at every cutoff. -/
def ProfileExtraction : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop → ∀ S : ℕ → AddSubmonoid ℕ,
    ∃ (U : Ultrafilter ℕ) (P : ℝ → ℝ), (U : Filter ℕ) ≤ l ∧ IsProfile U S P

/-- A profile is nondecreasing and `1`-Lipschitz, vanishes at and below `0`, and satisfies
`P z ≤ z` for `z ≥ 0`. -/
def ProfileMonotoneLipschitz : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot] (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ), IsProfile l S P →
    Monotone P ∧ LipschitzWith 1 P ∧ (∀ z ≤ 0, P z = 0) ∧ ∀ z, 0 ≤ z → P z ≤ z

/-- Prefix counts at integer cutoffs `Z n` with `Z n / n → z` converge to `P z`. -/
def ProfileAlongCutoffs : Prop :=
  ∀ (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ), IsProfile l S P →
    ∀ (Z : ℕ → ℕ) (z : ℝ), Tendsto (fun n => (Z n : ℝ) / n) l (𝓝 z) →
      Tendsto (fun n => (semigroupPrefixCard (S n) (Z n) : ℝ) / n) l (𝓝 (P z))

/-- The profile vanishes up to the scale `a = lim x_n / n`. -/
def ProfileZeroBelowScale : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot] (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ), IsProfile l S P →
    Tendsto (fun n => (leastPositive (S n) : ℝ) / n) l (𝓝 a) → ∀ z ≤ a, P z = 0

/-- **Profiles under filter refinement.** A profile along a filter is a profile along every
finer filter. -/
def ProfileMono : Prop :=
  ∀ (l l' : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ), IsProfile l S P → l' ≤ l →
    IsProfile l' S P

/-- **Bounded reals.** Along an ultrafilter every eventually bounded real sequence converges,
with its limit in the bounds. -/
def BoundedTendsto : Prop :=
  ∀ (U : Ultrafilter ℕ) (f : ℕ → ℝ) (lo hi : ℝ), (∀ᶠ n in U, lo ≤ f n ∧ f n ≤ hi) →
    ∃ c, lo ≤ c ∧ c ≤ hi ∧ Tendsto f U (𝓝 c)

/-- **Bounded integers.** Along an ultrafilter every eventually bounded natural sequence (an
index, a residue, a Lev parameter) is eventually constant. -/
def BoundedEventuallyConst : Prop :=
  ∀ (U : Ultrafilter ℕ) (f : ℕ → ℕ) (C : ℕ), (∀ᶠ n in U, f n ≤ C) →
    ∃ c ≤ C, ∀ᶠ n in U, f n = c

/-- A row bound on multiples of `d` at the cutoff `s` follows once no ultrafilter profile of
submonoids omitting their targets, with every target divisible by `d`, has mass above `v` at
`s`. The profile comes with its scale `a ∈ [0, s]`, and each submonoid has a least positive
member of at most `s n`. -/
def MiddleThresholdOfProfiles : Prop :=
  ∀ (d : ℕ) (s v : ℝ), 0 ≤ s → s ≤ 1 → 0 ≤ v →
    (∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ), StandingProfile U S P a →
      (∀ᶠ n in U, d ∣ n ∧ 0 < leastPositive (S n) ∧ (leastPositive (S n) : ℝ) ≤ s * n) →
      0 ≤ a → a ≤ s → v < P s → False) →
    MiddleThreshold d s v

/-- **Anchors.** A proved row bound bounds the profile of every family on the same class. -/
def ProfileLeOfThreshold : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot] (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (d : ℕ) (s v : ℝ),
    IsProfile l S P → 0 ≤ s → (∀ᶠ n in l, d ∣ n ∧ n ∉ S n) → MiddleThreshold d s v → P s ≤ v

/-! ## Hits, reflection and pairs -/

/-- **Strict straddle.** If `S n` contains every integer of the class of `n` modulo `d` between
`A n` and `Z n`, with `A n / n → α < 1 < ζ ← Z n / n`, then eventually `n ∈ S n`. -/
def StrictStraddle : Prop :=
  ∀ (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (d : ℕ) (A Z : ℕ → ℝ) (α ζ : ℝ), l ≤ atTop →
    Tendsto (fun n => A n / n) l (𝓝 α) → Tendsto (fun n => Z n / n) l (𝓝 ζ) → α < 1 → 1 < ζ →
    (∀ᶠ n in l, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → (z : ZMod d) = n → z ∈ S n) →
    ∀ᶠ n in l, n ∈ S n

/-- **Reflection.** If `z₁, …, z_k ∈ S` sum to at most `n`, then `n - z₁ - ⋯ - z_k ∉ S`; and
`n / d ∉ S` for every divisor `d` of `n`. -/
def Reflection : Prop :=
  ∀ (S : AddSubmonoid ℕ) (n : ℕ), n ∉ S →
    (∀ zs : List ℕ, (∀ z ∈ zs, z ∈ S) → zs.sum ≤ n → n - zs.sum ∉ S) ∧
    ∀ d : ℕ, d ∣ n → n / d ∉ S

open Classical in
/-- **Pair count.** A set of integers up to `n` and its reflection `n - I` together hold at most
`|I|` members of `S`. -/
def PairCount : Prop :=
  ∀ (S : AddSubmonoid ℕ) (n : ℕ) (I : Finset ℕ), n ∉ S → (∀ z ∈ I, z ≤ n) →
    (I.filter (· ∈ S)).card + (I.filter (fun z => n - z ∈ S)).card ≤ I.card

/-- **Limit form.** For `0 ≤ α ≤ β ≤ 1`, `(P β - P α) + (P (1 - α) - P (1 - β)) ≤ β - α`. -/
def PairCountLimit : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot] (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ), IsProfile l S P →
    (∀ᶠ n in l, n ∉ S n) → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 1 →
      (P β - P α) + (P (1 - α) - P (1 - β)) ≤ β - α

/-- **Exclusion.** If every sequence of members with limiting scale in the open interval
`(lo, hi)` gives a hit, then eventually `S n` misses `[c n, c' n]` for every `lo < c`,
`c' < hi`, and the profile is constant on the interval. Along an ultrafilter "along any further
subsequence" is "along `U`". -/
def Exclusion : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (lo hi : ℝ), IsProfile U S P →
    (∀ᶠ n in U, n ∉ S n) →
    (∀ (z : ℕ → ℕ) (ζ : ℝ), lo < ζ → ζ < hi → (∀ᶠ n in U, z n ∈ S n) →
      Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ) → ∀ᶠ n in U, n ∈ S n) →
    (∀ c c' : ℝ, lo < c → c' < hi → ∀ᶠ n in U, ∀ z ∈ S n, ¬ (c * n ≤ z ∧ (z : ℝ) ≤ c' * n)) ∧
    ∀ z w : ℝ, lo < z → z < hi → lo < w → w < hi → P z = P w

/-! ## Padding, windows and word omission -/

/-- **Padding.** Members stay members after adding multiples of a member `y`, so each class
modulo `y` meets `S` in a final segment. -/
def Padding : Prop :=
  ∀ (S : AddSubmonoid ℕ) (y z w : ℕ), y ∈ S → z ∈ S → z ≤ w → (w : ZMod y) = z → w ∈ S

open Classical in
/-- Each occupied phase of `R(T)` has exactly one representative in `S ∩ W(T)`, so
`|R(T)| = |S ∩ W(T)|`. -/
def ProjectedPrefixCard : Prop :=
  ∀ (S : AddSubmonoid ℕ) (y T : ℕ), y ∈ S → 0 < y →
    (rowResidues S y T).card = ((lastWindow y T).filter (· ∈ S)).card ∧
    ∀ r ∈ rowResidues S y T, ∃! z, z ∈ lastWindow y T ∧ z ∈ S ∧ (z : ZMod y) = r

/-- **Limit of the normalized projected prefix.** At cutoffs `T n / n → t`,
`|R(T n)| / n → Z_Y(t)`. -/
def ProjectedPrefixLimit : Prop :=
  ∀ (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (y : ℕ → ℕ) (Y : ℝ), IsProfile l S P →
    IsActualPeriod l S y Y → ∀ (T : ℕ → ℕ) (t : ℝ), Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t) →
      Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) l
        (𝓝 (windowMass P Y t))

/-- **Window mass bounds.** With an actual period of scale `Y`, the window mass `Z_Y` is
nondecreasing and `1`-Lipschitz, with values in `[0, Y]`. -/
def WindowMassBounds : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot] (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (y : ℕ → ℕ) (Y : ℝ),
    IsProfile l S P → IsActualPeriod l S y Y →
    Monotone (windowMass P Y) ∧
      (∀ t t' : ℝ, t ≤ t' → windowMass P Y t' - windowMass P Y t ≤ t' - t) ∧
      ∀ t : ℝ, 0 ≤ windowMass P Y t ∧ windowMass P Y t ≤ Y

/-- **Word omission.** If `τ ∉ S` and the cutoffs of a word total at most `τ + y - 1`, the
projected sumset misses `τ` modulo `y`. -/
def WordOmission : Prop :=
  ∀ (S : AddSubmonoid ℕ) (τ y h : ℕ) (T : Fin h → ℕ), τ ∉ S → y ∈ S → 0 < y →
    ∑ i, T i + 1 ≤ τ + y → (τ : ZMod y) ∉ sumFinset (fun i => rowResidues S y (T i))

/-- **Inward trim.** Real cutoffs with total at most `τ + Y` have integer cutoffs below them,
with the same limits and order, whose total is at most `τ n + y n - 1`. -/
def InwardTrim : Prop :=
  ∀ (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (y : ℕ → ℕ) (Y : ℝ) (τ : ℕ → ℕ)
    (τ₀ : ℝ) (h : ℕ) (t : Fin h → ℝ), IsProfile l S P → IsActualPeriod l S y Y →
    Tendsto (fun n => (τ n : ℝ) / n) l (𝓝 τ₀) → 0 < τ₀ + Y → (∀ i, 0 ≤ t i) →
    ∑ i, t i ≤ τ₀ + Y →
    ∃ T : Fin h → ℕ → ℕ, (∀ i n, (T i n : ℝ) ≤ t i * n) ∧
      (∀ i, Tendsto (fun n => (T i n : ℝ) / n) l (𝓝 (t i))) ∧
      (∀ᶠ n in l, ∑ i, T i n + 1 ≤ τ n + y n) ∧ (∀ i j, t i ≤ t j → ∀ n, T i n ≤ T j n) ∧
      ∀ i, Tendsto (fun n => ((rowResidues (S n) (y n) (T i n)).card : ℝ) / n) l
        (𝓝 (windowMass P Y (t i)))

/-- **Two slots.** If `u + v ≤ 1 + Y` then `Z_Y(u) + Z_Y(v) ≤ Y`. -/
def TwoSlots : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot] (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (y : ℕ → ℕ) (Y : ℝ),
    StandingProfile l S P a → IsActualPeriod l S y Y →
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v ≤ 1 + Y → windowMass P Y u + windowMass P Y v ≤ Y

/-- **Filled tails from fibers.** Let `e ∣ y`, `φ = y / e`, and take `k ∈ {2, 3}` windows
`W(T i)`, labels `α i`, the least integers `w i` of those labels in the windows, and the hole
counts `d i`. If `2(d₁ + d₂) ≤ φ - 1` (for `k = 2`) or `d₁ + d₂ + d₃ ≤ φ - 1` (for `k = 3`),
every `z ≡ ∑ α i` with `z ≥ ∑ w i + e ∑ d i` is in `S`. -/
def FilledTails : Prop :=
  ∀ (S : AddSubmonoid ℕ) (y e k : ℕ) (T : Fin k → ℕ) (α : Fin k → ZMod e) (w : Fin k → ℤ),
    y ∈ S → 0 < e → e ∣ y → (k = 2 ∨ k = 3) →
    (∀ i, ((w i : ℤ) : ZMod e) = α i ∧ (T i : ℤ) - y < w i ∧ w i ≤ (T i : ℤ) - y + e) →
    (if k = 2 then 2 * ∑ i, windowHoles S y e (T i) (α i) + 1 ≤ y / e
      else ∑ i, windowHoles S y e (T i) (α i) + 1 ≤ y / e) →
    ∀ z : ℕ, (z : ZMod e) = ∑ i, α i →
      ∑ i, w i + e * ∑ i, (windowHoles S y e (T i) (α i) : ℤ) ≤ z → z ∈ S

/-! ## Kneser's theorem and its quotient corollary -/

/-- **Kneser's theorem.** See `Erdos361.Reciprocal.add_kneser` and `OpenMathAgents.kneser_two`. -/
def Kneser : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (A B : Finset G),
    A.Nonempty → B.Nonempty →
    (A + OpenMathAgents.subFin (addStab (A + B))).card +
        (B + OpenMathAgents.subFin (addStab (A + B))).card ≤
      (A + B).card + (OpenMathAgents.subFin (addStab (A + B))).card

open Classical in
/-- **Corollary in the stabilizer quotient.** For nonempty `A₁, …, A_h` with sum `Σ`, stabilizer
`K` and `π : G → G ⧸ K`: (i) `Σ` is the preimage of `∑ π(A i)`, which is aperiodic; (ii) every
initial partial sum of the images is aperiodic and has at least `∑ |π(A i)| - (k - 1)` elements;
(iii) if `g ∉ Σ` then `π g ∉ ∑ π(A i)` and the rank sum is at most `[G : K] + h - 2`; (iv)
`|A i| [G : K] ≤ |π(A i)| |G|`. -/
def KneserQuotient : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (h : ℕ) (A : Fin h → Finset G),
    1 ≤ h → (∀ i, (A i).Nonempty) →
    (∀ g, g ∈ sumFinset A ↔ QuotientAddGroup.mk' (addStab (sumFinset A)) g ∈
      sumFinset (fun i => (A i).image (QuotientAddGroup.mk' (addStab (sumFinset A))))) ∧
    addStab (sumFinset (fun i => (A i).image (QuotientAddGroup.mk' (addStab (sumFinset A))))) =
      ⊥ ∧
    (∀ (k : ℕ) (hk : k ≤ h), 1 ≤ k →
      addStab (sumFinset (fun i : Fin k =>
        (A (Fin.castLE hk i)).image (QuotientAddGroup.mk' (addStab (sumFinset A))))) = ⊥ ∧
      ∑ i : Fin k, ((A (Fin.castLE hk i)).image (QuotientAddGroup.mk' (addStab (sumFinset A)))).card
        ≤ (sumFinset (fun i : Fin k => (A (Fin.castLE hk i)).image
            (QuotientAddGroup.mk' (addStab (sumFinset A))))).card + (k - 1)) ∧
    (∀ g, g ∉ sumFinset A →
      QuotientAddGroup.mk' (addStab (sumFinset A)) g ∉
        sumFinset (fun i => (A i).image (QuotientAddGroup.mk' (addStab (sumFinset A)))) ∧
      ∑ i, ((A i).image (QuotientAddGroup.mk' (addStab (sumFinset A)))).card + 2 ≤
        (addStab (sumFinset A)).index + h) ∧
    ∀ i, (A i).card * (addStab (sumFinset A)).index ≤
      ((A i).image (QuotientAddGroup.mk' (addStab (sumFinset A)))).card * Fintype.card G

/-- **Corollary in cyclic groups.** In `ZMod m` the stabilizer quotient is `ZMod e` for a
divisor `e` of `m`, reached by reduction of labels. The sum is the preimage of the sum of the
labels, which is aperiodic, and Kneser's bound holds there with trivial stabilizer. Each slot
has at most `|labels| · m / e` elements. A target missed by the sum is missed by the labels, and
then the rank sum is at most `e + h - 2`. -/
def KneserZModQuotient : Prop :=
  ∀ (m h : ℕ) [NeZero m] (A : Fin h → Finset (ZMod m)), 1 ≤ h → (∀ i, (A i).Nonempty) →
    ∃ e : ℕ, e ∣ m ∧ 0 < e ∧
      (∀ x : ZMod m, x ∈ sumFinset A ↔
        (x.cast : ZMod e) ∈ sumFinset (fun i => (A i).image (ZMod.cast : ZMod m → ZMod e))) ∧
      Aperiodic (sumFinset (fun i => (A i).image (ZMod.cast : ZMod m → ZMod e))) ∧
      (∀ (k : ℕ) (hk : k ≤ h), 1 ≤ k →
        Aperiodic (sumFinset (fun i : Fin k =>
          (A (Fin.castLE hk i)).image (ZMod.cast : ZMod m → ZMod e))) ∧
        ∑ i : Fin k, ((A (Fin.castLE hk i)).image (ZMod.cast : ZMod m → ZMod e)).card ≤
          (sumFinset (fun i : Fin k =>
            (A (Fin.castLE hk i)).image (ZMod.cast : ZMod m → ZMod e))).card + (k - 1)) ∧
      (∀ x : ZMod m, x ∉ sumFinset A →
        ∑ i, ((A i).image (ZMod.cast : ZMod m → ZMod e)).card + 2 ≤ e + h) ∧
      ∀ i, (A i).card * e ≤ ((A i).image (ZMod.cast : ZMod m → ZMod e)).card * m

/-- **Half-word refinement.** If `b ∉ C + C` then `C` and `b - C` are disjoint and both avoid
the solutions of `2c = b`. -/
def HalfWord : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (C : Finset G) (b : G), b ∉ C + C →
    2 * C.card + (Finset.univ.filter (fun c : G => c + c = b)).card ≤ Fintype.card G

/-- **Half-word bound in `ZMod e`.** If `n ∉ C + C` modulo `e`, then `2|C| + 1 ≤ e` for odd `e`,
and `2|C| + 2 ≤ e` for even `e` and even `n`. -/
def HalfWordZMod : Prop :=
  ∀ (e n : ℕ) [NeZero e] (C : Finset (ZMod e)), (n : ZMod e) ∉ C + C →
    (Odd e → 2 * C.card + 1 ≤ e) ∧ (Even e → Even n → 2 * C.card + 2 ≤ e)

/-! ## Cauchy–Davenport -/

/-- **Cauchy–Davenport, `k` sets.** -/
def CauchyDavenportMulti : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime] (A : Fin k → Finset (ZMod p)), 1 ≤ k → (∀ i, (A i).Nonempty) →
    min p (∑ i, (A i).card - (k - 1)) ≤ (sumFinset A).card

/-! ## Lev's theorem and the limiting block -/

/-- **Lev's growth inequality.** See `Erdos361.Reciprocal.lev_growth`. -/
def LevGrowth : Prop :=
  ∀ (B : Finset ℕ) (L j : ℕ), 0 ∈ B → L ∈ B → B ⊆ Finset.Icc 0 L → B.gcd id = 1 →
    3 ≤ B.card →
    (Reciprocal.repeatedSumset B j).card + min L ((j + 1) * (B.card - 2) + 1) ≤
      (Reciprocal.repeatedSumset B (j + 1)).card

/-- **Lev's inclusive interval.** For `h ≥ 2κ`, `[γ, hL - γ] ⊆ hB`. See `Erdos361.lev_thm2`. -/
def LevInterval : Prop :=
  ∀ (B : Finset ℕ) (L h t : ℕ), 0 ∈ B → L ∈ B → B ⊆ Finset.Icc 0 L → B.gcd id = 1 →
    3 ≤ B.card → 2 * levParameter L B.card ≤ h → levEndpoint L B.card ≤ t →
    t + levEndpoint L B.card ≤ h * L → t ∈ h • B

/-- **The limiting block.** Let `X n` have least element `lo n`, greatest element `hi n`,
`|X n| / n → P > 0`, `lo n / n → f` and `(hi n - lo n) / n → w`. Along an ultrafilter the
difference step `d`, the Lev parameter `j ≥ 1` and the residue `ρ` of `lo n` modulo `d` are
eventually constant, with `d, j ≤ w / P`; (i) `d j P ≤ w ≤ d (j + 1) P`; (ii) for `h ≥ 2j`,
`h • X n` contains every integer of class `h ρ` between `h lo + d γ` and `h hi - d γ`; (iii)
these endpoints are `A_h n + o(n)` and `Z_h n + o(n)`. -/
def LevLimitingBlock : Prop :=
  ∀ (U : Ultrafilter ℕ) (X : ℕ → Finset ℕ) (lo hi : ℕ → ℕ) (P f w : ℝ),
    (U : Filter ℕ) ≤ atTop →
    (∀ᶠ n in U, lo n ∈ X n ∧ hi n ∈ X n ∧ X n ⊆ Finset.Icc (lo n) (hi n)) →
    Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 P) → 0 < P →
    Tendsto (fun n => (lo n : ℝ) / n) U (𝓝 f) →
    Tendsto (fun n => ((hi n - lo n : ℕ) : ℝ) / n) U (𝓝 w) →
    ∃ (d j : ℕ) (ρ : ZMod d), 1 ≤ d ∧ 1 ≤ j ∧ (d : ℝ) ≤ w / P ∧ (j : ℝ) ≤ w / P ∧
      (∀ᶠ n in U, differenceStep (X n) (lo n) = d ∧
        levParameter ((hi n - lo n) / d) (X n).card = j ∧ (lo n : ZMod d) = ρ) ∧
      d * j * P ≤ w ∧ w ≤ d * (j + 1) * P ∧
      (∀ h : ℕ, 2 * j ≤ h → ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ →
        h * lo n + d * levEndpoint ((hi n - lo n) / d) (X n).card ≤ z →
        z + d * levEndpoint ((hi n - lo n) / d) (X n).card ≤ h * hi n → z ∈ h • X n) ∧
      ∀ h : ℕ,
        Tendsto (fun n => ((h * lo n + d * levEndpoint ((hi n - lo n) / d) (X n).card : ℕ) : ℝ) / n)
          U (𝓝 (h * f + 2 * j * w - j * (j + 1) * d * P)) ∧
        Tendsto (fun n => ((h * hi n : ℕ) : ℝ) / n -
            ((d * levEndpoint ((hi n - lo n) / d) (X n).card : ℕ) : ℝ) / n)
          U (𝓝 (h * f + (h - 2 * j) * w + j * (j + 1) * d * P))

/-! ## Sumset growth and Freiman's theorem -/

/-- **Growth.** `|A₁ + ⋯ + A_h| ≥ ∑ |A i| - (h - 1)` in the integers. -/
def SumsetGrowth : Prop :=
  ∀ (h : ℕ) (A : Fin h → Finset ℕ), 1 ≤ h → (∀ i, (A i).Nonempty) →
    ∑ i, (A i).card ≤ (sumFinset A).card + (h - 1)

/-- **Freiman's `3k - 4` theorem** in the form `|2A| ≥ min(3k - 3, k + L)`, the case `j = 1` of
`LevGrowth`. -/
def Freiman3k4 : Prop :=
  ∀ (A : Finset ℕ) (L : ℕ), 0 ∈ A → L ∈ A → A ⊆ Finset.Icc 0 L → A.gcd id = 1 → 3 ≤ A.card →
    min (3 * A.card - 3) (A.card + L) ≤ (A + A).card

/-- **Limiting Freiman.** With the data of `LevLimitingBlock` and its eventual difference step
`d`, every limit of `|2 X n| / n` is at least `min(3P, P + w/d)`. -/
def LimitingFreiman : Prop :=
  ∀ (U : Ultrafilter ℕ) (X : ℕ → Finset ℕ) (d : ℕ) (P w c : ℝ) (lo hi : ℕ → ℕ),
    (∀ᶠ n in U, lo n ∈ X n ∧ hi n ∈ X n ∧ X n ⊆ Finset.Icc (lo n) (hi n) ∧
      differenceStep (X n) (lo n) = d) →
    1 ≤ d → (U : Filter ℕ) ≤ atTop →
    Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 P) → 0 < P →
    Tendsto (fun n => ((hi n - lo n : ℕ) : ℝ) / n) U (𝓝 w) →
    Tendsto (fun n => ((X n + X n).card : ℝ) / n) U (𝓝 c) → min (3 * P) (P + w / d) ≤ c

/-! ## Primes in short intervals, prime projection and reciprocal strips -/

/-- For every `η > 0`, every large `X` has a prime in `(X, (1 + η) X]`. -/
def ShortIntervalPrimes : Prop :=
  ∀ η : ℝ, 0 < η → ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) ≤ (1 + η) * X

/-- **Prime projection.** Nonempty sets `X i n` in `[lo i n - θ n, hi i n + θ n]` with
`θ n = o(n)`, whose sum misses `τ n ~ τ₀ n`, have total size at most `(R + o(1)) n`, where
`R = max(∑ hi - τ₀, τ₀ - ∑ lo)`, provided each diameter `hi i - lo i` is at most `R`. -/
def PrimeProjection : Prop :=
  ∀ (l : Filter ℕ) (k : ℕ) (X : Fin k → ℕ → Finset ℕ) (lo hi : Fin k → ℝ) (θ : ℕ → ℝ)
    (τ : ℕ → ℕ) (τ₀ : ℝ), l ≤ atTop → 1 ≤ k → (∀ i, lo i ≤ hi i) →
    Tendsto (fun n => θ n / n) l (𝓝 0) →
    (∀ i, ∀ᶠ n in l, (X i n).Nonempty ∧
      ∀ x ∈ X i n, lo i * n - θ n ≤ x ∧ (x : ℝ) ≤ hi i * n + θ n) →
    Tendsto (fun n => (τ n : ℝ) / n) l (𝓝 τ₀) → (∀ᶠ n in l, τ n ∉ sumFinset (fun i => X i n)) →
    (∀ i, hi i - lo i ≤ max (∑ j, hi j - τ₀) (τ₀ - ∑ j, lo j)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l,
      (∑ i, ((X i n).card : ℝ)) / n ≤ max (∑ j, hi j - τ₀) (τ₀ - ∑ j, lo j) + ε

/-- **Reciprocal strips.** For centers `c i` summing to `1` and radii `R i ≥ 0` with
`2 R i ≤ ∑ R`, if every strip `[c i - R i, c i + R i]` holds the limiting scale of some members,
then `∑ (P (c i + R i) - P (c i - R i)) ≤ ∑ R i`. -/
def ReciprocalStrips : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (k : ℕ) (c R : Fin k → ℝ),
    StandingProfile U S P a → 2 ≤ k → ∑ i, c i = 1 → (∀ i, 0 ≤ R i) →
    (∀ i, 2 * R i ≤ ∑ j, R j) →
    (∀ i, ∃ (z : ℕ → ℕ) (ζ : ℝ), (∀ᶠ n in U, z n ∈ S n) ∧
      Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ) ∧ c i - R i ≤ ζ ∧ ζ ≤ c i + R i) →
    ∑ i, (P (c i + R i) - P (c i - R i)) ≤ ∑ i, R i

/-! ## Budgeted triples -/

/-- **Pure triple.** On multiples of `420`, an actual period of scale `Y` and a cutoff `t` with
`Y ≤ t`, `3t ≤ 1 + Y` and `6(1 - 4t + 3Y) ≥ Y` give `Z_Y(t) ≤ Y/3`. -/
def PureTriple : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (y : ℕ → ℕ) (Y t : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → IsActualPeriod U S y Y →
    Y ≤ t → 3 * t ≤ 1 + Y → Y ≤ 6 * (1 - 4 * t + 3 * Y) → windowMass P Y t ≤ Y / 3

/-- **Saturated triples.** On multiples of `420`, take integer cutoffs `T i n / n → t i` with
budget `∑ T i n ≤ n + y n - 1`, nested like the `t i`, and suppose the window masses exceed `Y`
by `δ > 0`. Then there are an index `e ≤ Y / δ`, a target label `b`, supports `A i ⊆ ZMod e` and
an error `θ = o(n)` such that, eventually, `e ∣ y n`, `n ≡ b`, the labels of `R(T i n)` are
`A i`, and the projected sum contains exactly the phases of label other than `b`. Moreover (a)
`b ≠ 0` and `e ≥ 8`; (b) `0 ∈ A i`, `∑ |A i| = e + 1`, `A₁ + A₂ + A₃ = ZMod e ∖ {b}`, and the
supports are nested; (c) the fibers have `(Y/e - δ) n + o(n)` holes in all, and
`Z_Y(t i) ≤ |A i| Y / e`; (d) every label other than `b` is filled from
`(∑ t - 2Y - eδ) n + θ n`; (e) every member of `S n` up to `n` with nonzero label exceeds
`(1 - ∑ t + 2Y + eδ) n - θ n`. -/
def SaturatedTriple : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (y : ℕ → ℕ) (Y δ : ℝ)
    (t : Fin 3 → ℝ) (T : Fin 3 → ℕ → ℕ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → IsActualPeriod U S y Y →
    (∀ i, Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (t i))) →
    (∀ᶠ n in U, ∑ i, T i n + 1 ≤ n + y n) → (∀ i j, t i ≤ t j → ∀ᶠ n in U, T i n ≤ T j n) →
    ∑ i, windowMass P Y (t i) = Y + δ → 0 < δ →
    ∃ (e : ℕ) (b : ZMod e) (A : Fin 3 → Finset (ZMod e)) (θ : ℕ → ℝ),
      0 < e ∧ (e : ℝ) ≤ Y / δ ∧ Tendsto (fun n => θ n / n) U (𝓝 0) ∧
      (∀ᶠ n in U, e ∣ y n ∧ (n : ZMod e) = b ∧
        (∀ i, (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e) =
          A i) ∧
        ∀ x : ZMod (y n), x ∈ sumFinset (fun i => rowResidues (S n) (y n) (T i n)) ↔
          (x.cast : ZMod e) ≠ b) ∧
      (b ≠ 0 ∧ 8 ≤ e) ∧
      ((∀ i, (0 : ZMod e) ∈ A i) ∧ ∑ i, (A i).card = e + 1 ∧
        (∀ x, x ∈ sumFinset A ↔ x ≠ b) ∧ ∀ i j, t i ≤ t j → A i ⊆ A j) ∧
      (Tendsto (fun n => (∑ i, ∑ α ∈ A i, (windowHoles (S n) (y n) e (T i n) α : ℝ)) / n) U
          (𝓝 (Y / e - δ)) ∧
        ∀ i, windowMass P Y (t i) ≤ (A i).card * Y / e) ∧
      (∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ≠ b →
        (∑ i, t i - 2 * Y - e * δ) * n + θ n ≤ z → z ∈ S n) ∧
      ∀ᶠ n in U, ∀ z ∈ S n, z ≤ n → (z : ZMod e) ≠ 0 →
        (1 - ∑ i, t i + 2 * Y + e * δ) * n - θ n < z

/-- **Repeated-slot triples.** For `j ∈ {1, 2}` copies of a cutoff `t ∈ [a, 1]` and `3 - j`
copies of `T ≥ 0` within budget, with `H = 1 - jt - (3-j)T + 2Y` and `W = min(Y, t - a)`,
`(3-j) Z_Y(T) + j Z_Y(t) ≤ Y + ((1 - 2j)Y + jW + j(t - H))₊ / (8 (j + 1))`. -/
def RepeatedSlotTriple : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (y : ℕ → ℕ) (Y t T : ℝ)
    (j : ℕ), StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → IsActualPeriod U S y Y →
    (j = 1 ∨ j = 2) → a ≤ t → t ≤ 1 → 0 ≤ T → j * t + (3 - j) * T ≤ 1 + Y →
    (j = 2 → 2 * T ≤ 1 + Y) →
    (3 - j) * windowMass P Y T + j * windowMass P Y t ≤
      Y + max 0 (((1 - 2 * j) * Y + j * min Y (t - a) +
        j * (t - (1 - j * t - (3 - j) * T + 2 * Y))) / (j + 1)) / 8

/-! ## The receiver inequality -/

/-- **Finite form.** Let `τ ∉ S`, labels `r 0, …, r (h-1)` modulo `e` summing to `τ`, each
present in `S ∩ [1, E]`, and suppose every integer of label `r 0` in `(K, τ)` is in `S`, where
`K ≥ E`. With `x` the least member of label `r 0` in `[1, E]`,
`e ∑ N_{r i} ≤ K - x + ((h-1)E - τ + x)₊ + (h-1)e`. -/
def ReceiverFinite : Prop :=
  ∀ (S : AddSubmonoid ℕ) (τ E e K h : ℕ) (r : Fin h → ZMod e) (hh : 2 ≤ h), τ ∉ S → 1 ≤ E →
    1 ≤ e → ∑ i, r i = (τ : ZMod e) → (∀ i, (labelMembers S E e (r i)).Nonempty) → E ≤ K →
    (∀ z : ℕ, K < z → z < τ → (z : ZMod e) = r ⟨0, by omega⟩ → z ∈ S) →
    ∀ x ∈ labelMembers S E e (r ⟨0, by omega⟩), (∀ x' ∈ labelMembers S E e (r ⟨0, by omega⟩),
      x ≤ x') →
    (e : ℤ) * ∑ i, ((labelMembers S E e (r i)).card : ℤ) ≤
      K - x + max 0 (((h : ℤ) - 1) * E - τ + x) + (h - 1) * e

/-- **Limiting form.** Along an ultrafilter, with `τ n ∉ S n`, `τ n / n → τ₀`, fixed labels
summing to `τ n`, cutoffs `E n / n → σ > 0`, label masses `e N_r / n → μ r` positive on the
word, and a full tail of the receiver label `r 0` from height `C`:
`∑ μ (r i) ≤ hσ - τ₀ + (C - σ)₊ + (τ₀ - (h-1)σ - a)₊`. -/
def ReceiverLimit : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (τ : ℕ → ℕ) (τ₀ : ℝ)
    (e h : ℕ) (r : Fin h → ZMod e) (hh : 2 ≤ h) (E : ℕ → ℕ) (σ C : ℝ) (μ : ZMod e → ℝ)
    (θ : ℕ → ℝ), StandingProfile U S P a → (∀ᶠ n in U, τ n ∉ S n) →
    Tendsto (fun n => (τ n : ℝ) / n) U (𝓝 τ₀) → 1 ≤ e → (∀ᶠ n in U, ∑ i, r i = (τ n : ZMod e)) →
    Tendsto (fun n => (E n : ℝ) / n) U (𝓝 σ) → 0 < σ →
    (∀ r', Tendsto (fun n => (e * (labelMembers (S n) (E n) e r').card : ℝ) / n) U (𝓝 (μ r'))) →
    (∀ i, 0 < μ (r i)) → Tendsto (fun n => θ n / n) U (𝓝 0) →
    (∀ᶠ n in U, ∀ z : ℕ, C * n + θ n < z → z < τ n → (z : ZMod e) = r ⟨0, by omega⟩ →
      z ∈ S n) →
    ∑ i, μ (r i) ≤ h * σ - τ₀ + max 0 (C - σ) + max 0 (τ₀ - (h - 1) * σ - a)

/-! ## The pair cap -/

/-- **Saturation and tails.** On even targets, if `2(u + v) ≤ 1 + Y` and
`Z_Y(u) + Z_Y(v) = Y/2 + δ` with `δ > 0`, there are an odd index `e ≤ Y/(2δ)`, a nonzero target
label `b ∈ ZMod e`, and a set `C` of labels with `0 ∈ C`, `|C| = (e - 1)/2` and `b ∉ C + C`,
such that every label of `C` has a full tail from height `(1/2 - Y) n + o(n)`. -/
def PairSaturation : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (y : ℕ → ℕ) (Y u v δ : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 2 ∣ n) → IsActualPeriod U S y Y → 0 ≤ u → 0 ≤ v →
    2 * (u + v) ≤ 1 + Y → windowMass P Y u + windowMass P Y v = Y / 2 + δ → 0 < δ →
    ∃ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)) (θ : ℕ → ℝ),
      Odd e ∧ (e : ℝ) ≤ Y / (2 * δ) ∧ b ≠ 0 ∧ (0 : ZMod e) ∈ C ∧ 2 * C.card + 1 = e ∧
      b ∉ C + C ∧ Tendsto (fun n => θ n / n) U (𝓝 0) ∧ (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → (1 / 2 - Y) * n + θ n ≤ z → z ∈ S n

/-- **Empty labels and rows at cutoff `s`.** For `0 < s < 1 - C₀` and scale `a ≤ s`, suppose the
labels in `C ∋ 0` have full tails from height `C₀ n + o(n)` with `C₀ ≥ 0`. Then the label masses
`μ r = lim e |S n ∩ [1, s n] ∩ (r + eℤ)| / n` satisfy: the labels `b - C` are empty; (P)
packing; (ii) tail rows; (iii) zero-class rows; (iv) receiver rows. Words run over nonzero
labels of positive mass. -/
def PairCapRows : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s C₀ : ℝ) (e : ℕ) (b : ZMod e)
    (C : Finset (ZMod e)) (θ : ℕ → ℝ) (μ : ZMod e → ℝ),
    StandingProfile U S P a → 1 ≤ e → 0 < s → s < 1 - C₀ → 0 ≤ C₀ → a ≤ s →
    (0 : ZMod e) ∈ C →
    Tendsto (fun n => θ n / n) U (𝓝 0) → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
    (∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → C₀ * n + θ n ≤ z → z ∈ S n) →
    (∀ r, Tendsto (fun n => (e * (labelMembers (S n) ⌊s * n⌋₊ e r).card : ℝ) / n) U (𝓝 (μ r))) →
    (∀ c ∈ C, μ (b - c) = 0) ∧
    (∀ r, μ r ≤ s - a) ∧
    (∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) →
      b - ∑ i, w i ∈ C → ∑ i, μ (w i) ≤ k * s - 1 + C₀) ∧
    (∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) → ∑ i, w i = b →
      μ 0 + ∑ i, μ (w i) ≤ s + max 0 (k * s - 1) + max 0 (C₀ - s)) ∧
    ∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → (∀ i, w i ≠ 0 ∧ 0 < μ (w i)) → ∑ i, w i = b →
      (∃ i, w i ∈ C) →
      ∑ i, μ (w i) ≤ k * s - 1 + max 0 (C₀ - s) + max 0 (1 - (k - 1) * s - a)

/-- **The rank inequality.** Let `λ r` be the limit of the least member of label `r` in
`[1, s n]`, divided by `n`, for nonzero labels `r` of positive mass, distinct and ordered as
`r₁, …, r_ν` with nondecreasing `λ`. If ranks `j₁, …, j_k` satisfy `∑ ⌊j_i d / e⌋ ≥ H_d` for
every divisor `d > 1` of `e` that eventually does not divide `n` (`H_e = (e+1)/2`,
`H_d = (d-1)/2` otherwise), then `∑ λ (r_{j_i}) ≥ 1/2 + a`. -/
def PairCapRank : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ) (e : ℕ) (b : ZMod e)
    (C : Finset (ZMod e)) (θ : ℕ → ℝ) (ν : ℕ) (r : ℕ → ZMod e) (lam : ℕ → ℝ),
    StandingProfile U S P a → Odd e → 0 < s → (0 : ZMod e) ∈ C → 2 * C.card + 1 = e →
    Tendsto (fun n => θ n / n) U (𝓝 0) → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
    (∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → (1 / 2 - a) * n + θ n ≤ z → z ∈ S n) →
    (∀ j, 1 ≤ j → j ≤ ν → r j ≠ 0 ∧
      ∃ m : ℕ → ℕ, (∀ᶠ n in U, m n ∈ labelMembers (S n) ⌊s * n⌋₊ e (r j)) ∧
        Tendsto (fun n => (m n : ℝ) / n) U (𝓝 (lam j))) →
    (∀ j j', 1 ≤ j → j < j' → j' ≤ ν → r j ≠ r j' ∧ lam j ≤ lam j') →
    ∀ (k : ℕ) (js : Fin k → ℕ), (∀ i, 1 ≤ js i ∧ js i ≤ ν) →
      (∀ d : ℕ, 1 < d → d ∣ e → (∀ᶠ n in U, ¬ d ∣ n) →
        (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ ∑ i, js i * d / e) →
      1 / 2 + a ≤ ∑ i, lam (js i)

/-- **Pair cap.** On multiples of `420` with `P(11/26) > 37/364`, `a ≥ 1/24` and any actual
period of scale `Y`: (a) `Z_Y(u) + Z_Y(v) ≤ Y/2` when `u, v ≥ 0` and `2(u + v) ≤ 1 + Y`; (b)
`Z_Y(u) + Z_Y(v) ≤ Y/2 + (u + v - (1 + Y)/2)₊` for all nonnegative cutoffs. -/
def PairCap : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (y : ℕ → ℕ) (Y : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 37 / 364 < P (11 / 26) → 1 / 24 ≤ a →
    IsActualPeriod U S y Y →
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + Y →
      windowMass P Y u + windowMass P Y v ≤ Y / 2) ∧
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      windowMass P Y u + windowMass P Y v ≤ Y / 2 + max 0 (u + v - (1 + Y) / 2)

/-! ## Consequences for the donor -/

/-- **Transfer to the join.** `P(11/26) ≥ 37/364 + ε` gives `P(59/140) ≥ 1/10 + ε`. -/
def JoinTransfer : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot] (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (ε : ℝ), IsProfile l S P →
    37 / 364 + ε ≤ P (11 / 26) → 1 / 10 + ε ≤ P (59 / 140)

/-- **Donor entry.** On multiples of `420` with `P(11/26) > 37/364` and `1/9 ≤ a ≤ 7/52`, put
`t = (1 + 2a)/3`, `q = (1 - 4a)/3` and `L = (s - t) - P(s) + P(t)`. Then `P(t) - P(q) ≤ 2a/3`,
`0 ≤ L`, and `P(q) > 1/84 + L`. -/
def DonorEntry : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 37 / 364 < P (11 / 26) → 1 / 9 ≤ a →
    a ≤ 7 / 52 →
    P ((1 + 2 * a) / 3) - P ((1 - 4 * a) / 3) ≤ 2 * a / 3 ∧
      0 ≤ (11 / 26 - (1 + 2 * a) / 3) - P (11 / 26) + P ((1 + 2 * a) / 3) ∧
      1 / 84 + ((11 / 26 - (1 + 2 * a) / 3) - P (11 / 26) + P ((1 + 2 * a) / 3)) <
        P ((1 - 4 * a) / 3)

/-- **Join form.** If moreover `a ≤ 37/280`, then `P(q) > 1/84 + L_J` with
`L_J = (u_J - t) - P(u_J) + P(t) ≥ 0` at the join `u_J = 59/140`. -/
def DonorEntryJoin : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 37 / 364 < P (11 / 26) → 1 / 9 ≤ a →
    a ≤ 37 / 280 →
    0 ≤ (59 / 140 - (1 + 2 * a) / 3) - P (59 / 140) + P ((1 + 2 * a) / 3) ∧
      1 / 84 + ((59 / 140 - (1 + 2 * a) / 3) - P (59 / 140) + P ((1 + 2 * a) / 3)) <
        P ((1 - 4 * a) / 3)

/-- **Shell double and shell gap.** For integer cutoffs `T n / n → t'` and `E n / n → s'` with
`t' < s'` and limiting vacancy `L'` of `(T n, E n]`, every `h n / n → η` with
`2t' + 2L' < η < 2s' - 2L'` is eventually in `S n`; hence no members have limiting scale in
`(1 - 2s' + 2L', 1 - 2t' - 2L')`. -/
def ShellGap : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (T E : ℕ → ℕ) (t' s' : ℝ),
    StandingProfile U S P a → Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t') →
    Tendsto (fun n => (E n : ℝ) / n) U (𝓝 s') → t' < s' →
    (∀ (h : ℕ → ℕ) (η : ℝ), Tendsto (fun n => (h n : ℝ) / n) U (𝓝 η) →
      2 * t' + 2 * ((s' - t') - P s' + P t') < η → η < 2 * s' - 2 * ((s' - t') - P s' + P t') →
      ∀ᶠ n in U, h n ∈ S n) ∧
    ∀ (z : ℕ → ℕ) (ζ : ℝ), (∀ᶠ n in U, z n ∈ S n) → Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ) →
      ¬ (1 - 2 * s' + 2 * ((s' - t') - P s' + P t') < ζ ∧
        ζ < 1 - 2 * t' - 2 * ((s' - t') - P s' + P t'))

/-- **Packing of donor types.** On multiples of `420` with `P(11/26) > 37/364` and
`1/9 ≤ a ≤ 7/52`, a donor of eventual difference step `d` and Lev parameter `j`, with
`max D_n / n → β`, satisfies `d j P(q) ≤ β - a ≤ (1 - 7a)/3`, so `d j ≤ 6`, and `d j ≤ 3` for
`a ≥ 6/49`. -/
def DonorPacking : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) (d j : ℕ) (β : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 37 / 364 < P (11 / 26) → 1 / 9 ≤ a →
    a ≤ 7 / 52 →
    (∀ᶠ n in U, differenceStep (donor (S n) n) (leastPositive (S n)) = d ∧
      levParameter (((donor (S n) n).sup id - leastPositive (S n)) / d) (donor (S n) n).card =
        j) →
    Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β) →
    d * j * P ((1 - 4 * a) / 3) ≤ β - a ∧ β - a ≤ (1 - 7 * a) / 3 ∧ d * j ≤ 6 ∧
      (6 / 49 ≤ a → d * j ≤ 3)

/-- **Step-two donor without an anchor.** On multiples of `420` with `P(11/26) > 37/364` and
`1/9 ≤ a ≤ 7/52`, the donor is not eventually of difference step `2` and Lev parameter `1`. -/
def StepTwoDonorExcluded : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) → 37 / 364 < P (11 / 26) → 1 / 9 ≤ a →
    a ≤ 7 / 52 →
    ¬ ∀ᶠ n in U, differenceStep (donor (S n) n) (leastPositive (S n)) = 2 ∧
      levParameter (((donor (S n) n).sup id - leastPositive (S n)) / 2) (donor (S n) n).card = 1

/-! ## Certificates -/

/-- **Bounded indices 9, 11, 13.** For `e ∈ {9, 11, 13}`, the target label `b = 3` (`e = 9`) or
`b = e - 1`, and every branch `(C, Π)` with `0 ∈ C`, `|C| = (e-1)/2`, `C ∩ (b - C) = ∅` and `Π`
avoiding `b - C` and `0`, every nonnegative `μ` satisfying the rows (P), (ii), (iii), (iv) for
words of length at most `8` in `Π`, at `s = 11/26`, `a₀ = 1/24` and `C₀ = 11/24`, has
`(μ 0 + ∑_{r ∈ Π} μ r)/e ≤ 37/364`. The checker certifies a subset of these rows, which implies
this statement. -/
def CertificateA : Prop :=
  ∀ e ∈ ({9, 11, 13} : Finset ℕ), ∀ (C Q : Finset (ZMod e)) (μ : ZMod e → ℚ),
    (0 : ZMod e) ∈ C → 2 * C.card + 1 = e →
    Disjoint C (C.image (fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c)) →
    Disjoint Q (C.image (fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c)) →
    (0 : ZMod e) ∉ Q → (∀ r, 0 ≤ μ r) → (∀ r ∈ insert 0 Q, μ r ≤ 11 / 26 - 1 / 24) →
    (∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - ∑ i, w i ∈ C →
      ∑ i, μ (w i) ≤ k * (11 / 26) - 1 + 11 / 24) →
    (∀ (k : ℕ) (w : Fin k → ZMod e), 1 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) →
      μ 0 + ∑ i, μ (w i) ≤ 11 / 26 + max 0 ((k : ℚ) * (11 / 26) - 1) + max 0 (11 / 24 - 11 / 26)) →
    (∀ (k : ℕ) (w : Fin k → ZMod e), 2 ≤ k → k ≤ 8 → (∀ i, w i ∈ Q) →
      ∑ i, w i = (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) → (∃ i, w i ∈ C) →
      ∑ i, μ (w i) ≤ k * (11 / 26) - 1 + max 0 (11 / 24 - 11 / 26) +
        max 0 (1 - ((k : ℚ) - 1) * (11 / 26) - 1 / 24)) →
    (μ 0 + ∑ r ∈ Q, μ r) / e ≤ 37 / 364

/-- **Indices `e ≥ 17`.** For odd `e ≥ 17` with `e ∉ {21, 35, 105}`, every `ν ≤ (e-1)/2` and
every nondecreasing assignment `λ ≥ a₀` of least-element scales to the ranks `1, …, ν` that
satisfies the rank inequality (every admissible word of ranks has scale sum at least
`ℓ₀ = 13/24`) gives `(s - a₀ + ∑_{j ≤ ν} (s - λ j))/e ≤ 37/364`. The checker proves the stronger
bounds `23419/238680` for `e ≤ 199` and `45345893/469085760` beyond. -/
def CertificateB : Prop :=
  ∀ (e : ℕ), Odd e → 17 ≤ e → e ∉ ({21, 35, 105} : Finset ℕ) → ∀ (ν : ℕ) (lam : ℕ → ℚ),
    2 * ν + 1 ≤ e → (∀ j, 1 ≤ j → j ≤ ν → 1 / 24 ≤ lam j) →
    (∀ j j', 1 ≤ j → j ≤ j' → j' ≤ ν → lam j ≤ lam j') →
    (∀ (k : ℕ) (js : Fin k → ℕ), (∀ i, 1 ≤ js i ∧ js i ≤ ν) →
      (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 105 →
        (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ ∑ i, js i * d / e) →
      13 / 24 ≤ ∑ i, lam (js i)) →
    (11 / 26 - 1 / 24 + ∑ j ∈ Finset.Icc 1 ν, (11 / 26 - lam j)) / e ≤ 37 / 364

/-- **Affine bounds for the step-two donor.** The affine gates `g₁, …, g₈` and the side
conditions are nonnegative on the three step-two donor intervals, and the intervals cover
`[1/9, 7/52]`. Here `s = 11/26`, `B = 37/364`, `c₀ = 1/84`, `t = (1 + 2a)/3`, `ℓ = s - t`,
`W = (1 - 7a)/3` and `Y₀ = 3(s - a - B)/2`. -/
def CertificateC : Prop :=
  let s : ℚ := 11 / 26
  let B : ℚ := 37 / 364
  let c₀ : ℚ := 1 / 84
  let t : ℚ → ℚ := fun a => (1 + 2 * a) / 3
  let ℓ : ℚ → ℚ := fun a => s - t a
  let W : ℚ → ℚ := fun a => (1 - 7 * a) / 3
  let Y₀ : ℚ → ℚ := fun a => 3 * (s - a - B) / 2
  let g₁ : ℚ → ℚ := fun a => 8 * a + 16 * c₀ - 1
  let g₂ : ℚ → ℚ := fun a => 1 - (6 * a + 2 * W a - 4 * c₀)
  let g₃ : ℚ → ℚ := fun a => t a - 4 * a + 8 * c₀
  let g₄ : ℚ → ℚ := fun a => 1 / 2 - a + 6 * c₀ - s
  let g₅ : ℚ → ℚ := fun a => c₀ + ℓ a / 2 - (10 * a - 1) / 12
  let g₆ : ℚ → ℚ := fun a => 3 * B - (2 * a + 2 * W a - 4 * c₀)
  let g₇ : ℚ → ℚ := fun a => 2 * a + 4 * c₀ + 2 * ℓ a - Y₀ a
  let g₈ : ℚ → ℚ := fun a => 2 * a + 4 * c₀ - Y₀ a
  (∀ a : ℚ, 1 / 9 ≤ a → a ≤ 153 / 1274 →
    0 ≤ s - t a ∧ 0 ≤ g₁ a ∧ 0 ≤ g₂ a ∧ 0 ≤ g₃ a ∧ 0 ≤ g₄ a ∧ 0 ≤ g₅ a) ∧
  (∀ a : ℚ, 43 / 364 ≤ a → a ≤ 9 / 70 →
    0 ≤ s - t a ∧ 0 ≤ 3 * B - Y₀ a ∧ 0 ≤ Y₀ a - 7 / 26 ∧ 0 ≤ s - 3 * B ∧ 0 ≤ g₁ a ∧
      0 ≤ g₂ a ∧ 0 ≤ g₃ a ∧ 0 ≤ g₄ a ∧ 0 ≤ g₆ a ∧ 0 ≤ g₇ a) ∧
  (∀ a : ℚ, 73 / 588 ≤ a → a ≤ 7 / 52 →
    0 ≤ s - t a ∧ 0 ≤ 3 * B - Y₀ a ∧ 0 ≤ Y₀ a - 7 / 26 ∧ 0 ≤ s - 3 * B ∧ 0 ≤ g₆ a ∧
      0 ≤ g₈ a) ∧
  ∀ a : ℚ, 1 / 9 ≤ a → a ≤ 7 / 52 →
    a ≤ 153 / 1274 ∨ (43 / 364 ≤ a ∧ a ≤ 9 / 70) ∨ 73 / 588 ≤ a

end Erdos361.Shared
