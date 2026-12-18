module

public import Erdos361.UpperBound.SemigroupReduction
public import Erdos361.UpperBound.MiddleThreshold
public import Erdos361.UpperBound.Outer.Rows
public import OpenMathAgents.Kneser
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Profiles of submonoids omitting their targets

For each large target `n`, take an additive submonoid `S n` of the natural numbers with
`n ∉ S n`. A profile records limits of normalized prefix counts along a filter `l` on the
targets finer than `atTop`. Along an ultrafilter every bounded real sequence converges and every
bounded natural sequence is eventually constant. A bounded index can thus be fixed while
retaining the same limits.

The projected prefix `R(T)` consists of the residues modulo `y` of the members of `S` in
`[0, T]`. It is `rowResidues S y T` in `Erdos361.UpperBound.Outer.Rows`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

/-- The normalized prefix count `|S ∩ [1, z n]| / n`, written `F_n(z)`. It vanishes for `z ≤ 0`. -/
noncomputable def prefixDensity (S : AddSubmonoid ℕ) (n : ℕ) (z : ℝ) : ℝ :=
  semigroupPrefixCard S ⌊z * n⌋₊ / n

/-- `P` is the profile of the submonoids `S n` along `l`: the targets tend to infinity along
`l`, and the normalized prefix counts converge to `P` at every cutoff. -/
structure IsProfile (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) : Prop where
  le_atTop : l ≤ atTop
  tendsto : ∀ z : ℝ, Tendsto (fun n => prefixDensity (S n) n z) l (𝓝 (P z))

/-- The least positive member of a submonoid, written `x_n`, and `0` when there is none. -/
noncomputable def leastPositive (S : AddSubmonoid ℕ) : ℕ :=
  sInf {x | 0 < x ∧ x ∈ S}

/-- A profile of submonoids that omit their targets, whose normalized least positive members
converge to the scale `a`. -/
structure StandingProfile (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ) : Prop
    extends IsProfile l S P where
  omits : ∀ᶠ n in l, n ∉ S n
  scale : Tendsto (fun n => (leastPositive (S n) : ℝ) / n) l (𝓝 a)

/-- A prefix bound on multiples of `d` at the cutoff `s`, for submonoids whose least positive
member has scale in `[aLo, aHi]`: for each `ε > 0` there are a margin `δ > 0` and a threshold
`N` such that every submonoid omitting a target `n ≥ N` divisible by `d`, with least positive
member in `[(aLo - δ) n, (aHi + δ) n]`, has at most `(v + ε) n` members in `[1, s n]`. With
`aLo = 0` and `aHi = s` it is a row bound (`ScaledPrefixBound.middleThreshold`). -/
def ScaledPrefixBound (d : ℕ) (s v aLo aHi : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, d ∣ n → ∀ S : AddSubmonoid ℕ, n ∉ S →
    0 < leastPositive S → (aLo - δ) * n ≤ leastPositive S →
      (leastPositive S : ℝ) ≤ (aHi + δ) * n →
      (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ (v + ε) * n

/-- An actual period of scale `Y`: members `y n ∈ S n` with `y n / n → Y > 0`. -/
structure IsActualPeriod (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (y : ℕ → ℕ) (Y : ℝ) :
    Prop where
  mem : ∀ᶠ n in l, y n ∈ S n
  tendsto : Tendsto (fun n => (y n : ℝ) / n) l (𝓝 Y)
  pos : 0 < Y

/-- The window mass `Z_Y(t) = P(t) - P(t - Y)`. -/
def windowMass (P : ℝ → ℝ) (Y t : ℝ) : ℝ :=
  P t - P (t - Y)

/-- The natural numbers of the last window `W(T) = (T - y, T]`. -/
def lastWindow (y T : ℕ) : Finset ℕ :=
  (Finset.range (T + 1)).filter (fun z => T < z + y)

/-- The fiber of the label `α` modulo `e`: the members of `S` of that label in `W(T)`. -/
noncomputable def windowFiber (S : AddSubmonoid ℕ) (y e T : ℕ) (α : ZMod e) : Finset ℕ := by
  classical
  exact (lastWindow y T).filter (fun z => (z : ZMod e) = α ∧ z ∈ S)

/-- The holes of the label `α` in `W(T)`: of the `y / e` integers of that label in
`(T - y, T]`, those not in `S`. Negative integers are holes. -/
noncomputable def windowHoles (S : AddSubmonoid ℕ) (y e T : ℕ) (α : ZMod e) : ℕ :=
  y / e - (windowFiber S y e T α).card

/-- The members of `S` in `[1, E]` with label `r` modulo `e`. -/
noncomputable def labelMembers (S : AddSubmonoid ℕ) (E e : ℕ) (r : ZMod e) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 E).filter (fun z => z ∈ S ∧ (z : ZMod e) = r)

/-- A finite set is aperiodic when only `0` translates it to itself. -/
def Aperiodic {G : Type} [AddCommGroup G] [DecidableEq G] (X : Finset G) : Prop :=
  ∀ g : G, g +ᵥ X = X → g = 0

/-- The difference step `gcd {z - m : z ∈ X}` of a finite set with least element `m`. -/
def differenceStep (X : Finset ℕ) (m : ℕ) : ℕ :=
  X.gcd (· - m)

/-- Lev's parameter `κ = ⌊(L - 1) / (N - 2)⌋` for a normalized set of length `L` and size `N`. -/
def levParameter (L N : ℕ) : ℕ :=
  (L - 1) / (N - 2)

/-- Lev's endpoint `γ = κ (2L - 2 - (κ + 1)(N - 2))` for a normalized set of length `L` and
size `N`. -/
def levEndpoint (L N : ℕ) : ℕ :=
  levParameter L N * (2 * L - 2 - (levParameter L N + 1) * (N - 2))

/-- The integer cutoff `t_n = ⌊(n + 2x - 1) / 3⌋` of the donor at least element `x`. -/
def donorCutoff (n x : ℕ) : ℕ :=
  (n + 2 * x - 1) / 3

/-- The donor `D_n = S ∩ [x, t_n - 2x]`, where `x` is the least positive member. -/
noncomputable def donor (S : AddSubmonoid ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (leastPositive S)
    (donorCutoff n (leastPositive S) - 2 * leastPositive S)).filter (· ∈ S)

end Erdos361
