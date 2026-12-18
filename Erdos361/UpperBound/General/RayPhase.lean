module

public import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Phase rays modulo the least positive member

Phase rays modulo the least positive member `x_n` bound weighted bin masses by integrals over a
phase. A ray has an origin `num / den` of the target and moves up or down with the phase `u`.
Its sites are `num * (n / den) ± u + j * x_n` for the levels `j ∈ ℤ`. For each fixed ray, the
sites at the phases `0 ≤ u < x_n` run once over the integers, so every bin is counted once per
ray. Each ray meets the submonoid in a final segment, and a plus ray and a minus ray whose
origins sum to a unit fraction `1 / d` of the target cannot both hold sites whose levels sum to
at most zero.

The phase interval `[0, a]` is cut into strips. On each strip the statement takes the positions
of every ray, downward from its top position in the host, with their bins and the reason the
list ends: below the host, or at a forbidden scale. The positions are compared with the bin
edges at the two ends of the strip only, since each position moves monotonically with the phase.
A bound on the weighted value of every choice of final segments that respects the conflicts then
bounds the weighted bin masses by the sum of the strip bounds times the strip widths. This
finite sum computes the integral of the step bound over the phase interval. -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361

open Shared

/-- An open interval of scales that eventually holds no member: `S n` misses `[c n, c' n]`
for every closed subinterval `[c, c']` of `(L, U)`. -/
def ForbiddenInterval (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (L U : ℝ) : Prop :=
  ∀ c c' : ℝ, L < c → c' < U → ∀ᶠ n in l, ∀ z ∈ S n, ¬ (c * n ≤ (z : ℝ) ∧ (z : ℝ) ≤ c' * n)

/-- A ray of residues modulo the least positive member. Its origin is `num / den` of the
target, and its residues move up with the phase when `plus` holds and down otherwise. -/
structure PhaseRay where
  /-- The numerator of the origin. -/
  num : ℕ
  /-- The denominator of the origin, which divides the targets. -/
  den : ℕ
  /-- Whether the residues move up with the phase. -/
  plus : Bool

namespace PhaseRay

/-- The direction of the ray, `1` or `-1`. -/
def dir (ρ : PhaseRay) : ℤ := if ρ.plus then 1 else -1

/-- The integer origin `num * (n / den)` at the target `n`. -/
def start (ρ : PhaseRay) (n : ℕ) : ℤ := ρ.num * ((n / ρ.den : ℕ) : ℤ)

/-- The site of level `j` at phase `u`, for the target `n` and the period `x`. -/
def site (ρ : PhaseRay) (n x : ℕ) (u j : ℤ) : ℤ := ρ.start n + ρ.dir * u + j * x

/-- The phase of an integer: its offset from the origin, in the direction of the ray,
reduced modulo the period. -/
def phase (ρ : PhaseRay) (n x : ℕ) (z : ℤ) : ℤ := (ρ.dir * (z - ρ.start n)) % x

/-- The model position of level `j` at the scale `a` and the normalized phase `ξ`. -/
noncomputable def pos (ρ : PhaseRay) (a ξ : ℝ) (j : ℤ) : ℝ :=
  (ρ.num : ℝ) / ρ.den + (ρ.dir : ℝ) * ξ + j * a

/-- The least model position of level `j` over the phase strip `[c₀, c₁]`. -/
noncomputable def low (ρ : PhaseRay) (a c₀ c₁ : ℝ) (j : ℤ) : ℝ :=
  if ρ.plus then ρ.pos a c₀ j else ρ.pos a c₁ j

/-- The greatest model position of level `j` over the phase strip `[c₀, c₁]`. -/
noncomputable def high (ρ : PhaseRay) (a c₀ c₁ : ℝ) (j : ℤ) : ℝ :=
  if ρ.plus then ρ.pos a c₁ j else ρ.pos a c₀ j

/-- The direction squares to one. -/
theorem dir_mul_self (ρ : PhaseRay) : ρ.dir * ρ.dir = 1 := by
  unfold dir
  split <;> norm_num

/-- A site has the phase it was built from. -/
theorem phase_site (ρ : PhaseRay) {n x : ℕ} {u : ℤ} (hu₀ : 0 ≤ u)
    (hu : u < x) (j : ℤ) : ρ.phase n x (ρ.site n x u j) = u := by
  unfold phase site
  have h : ρ.dir * (ρ.start n + ρ.dir * u + j * x - ρ.start n) = u + (ρ.dir * j) * x := by
    rw [show ρ.start n + ρ.dir * u + j * x - ρ.start n = ρ.dir * u + j * x by ring, mul_add,
      ← mul_assoc, dir_mul_self, one_mul, mul_assoc]
  rw [h, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hu₀ hu]

/-- Every integer of a given phase is a site of that phase. -/
theorem exists_site_of_phase (ρ : PhaseRay) {n x : ℕ} {z u : ℤ}
    (hz : ρ.phase n x z = u) : ∃ j : ℤ, z = ρ.site n x u j := by
  refine ⟨ρ.dir * ((ρ.dir * (z - ρ.start n)) / x), ?_⟩
  have hdiv := Int.emod_add_mul_ediv (ρ.dir * (z - ρ.start n)) x
  unfold phase at hz
  rw [hz] at hdiv
  unfold site
  have hz' : z - ρ.start n = ρ.dir * (u + x * ((ρ.dir * (z - ρ.start n)) / x)) := by
    rw [hdiv, ← mul_assoc, dir_mul_self, one_mul]
  linear_combination hz'

/-- Sites of one phase grow with the level by the period. -/
theorem site_add (ρ : PhaseRay) (n x : ℕ) (u j : ℤ) (t : ℤ) :
    ρ.site n x u (j + t) = ρ.site n x u j + t * x := by
  unfold site
  ring

/-- The cast of the integer origin when its denominator divides the target. -/
theorem start_cast (ρ : PhaseRay) {n : ℕ} (hd : ρ.den ∣ n) (hpos : 0 < ρ.den) :
    (ρ.start n : ℝ) = n * ((ρ.num : ℝ) / ρ.den) := by
  unfold start
  obtain ⟨q, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left q hpos]
  have hd' : (ρ.den : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  field_simp

/-- A normalized site differs from its model position by the level times the period error. -/
theorem site_cast (ρ : PhaseRay) {n x : ℕ} (hn : 0 < n) (hd : ρ.den ∣ n) (hpos : 0 < ρ.den)
    (a : ℝ) (u j : ℤ) :
    (ρ.site n x u j : ℝ) = n * ρ.pos a ((u : ℝ) / n) j + j * ((x : ℝ) - a * n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold site pos
  push_cast
  rw [start_cast ρ hd hpos]
  field_simp
  ring

/-- Inside a strip, at distance `η` from its ends, every position lies at least `η` inside
its least and greatest values over the strip. -/
theorem low_high_margin (ρ : PhaseRay) {a c₀ c₁ ξ η : ℝ} (h₀ : c₀ + η ≤ ξ) (h₁ : ξ ≤ c₁ - η)
    (j : ℤ) : ρ.low a c₀ c₁ j + η ≤ ρ.pos a ξ j ∧ ρ.pos a ξ j ≤ ρ.high a c₀ c₁ j - η := by
  unfold low high pos dir
  split <;> push_cast <;> constructor <;> linarith

end PhaseRay

/-- The positions of one ray on one phase strip, listed downward from its top position in
the host: their bins, and how the list ends. With `stop = none` the next position lies below
the host; with `stop = some f` it lies in the forbidden interval `f`. -/
structure RayStrip where
  /-- The level of the top position in the host. -/
  top : ℤ
  /-- The bins of the listed positions, from the top. -/
  bins : List ℕ
  /-- The forbidden interval holding the position below the list, if any. -/
  stop : Option ℕ

/-- The conditions on the positions of a ray strip, given the least and greatest values
`lo j`, `hi j` of each level's position over the strip. The edges `E 0 ≥ ⋯ ≥ E K` bound the
bins `(E (r + 1), E r]`, and `G f` is the forbidden interval `f`. -/
structure RayStrip.Holds (r : RayStrip) (K : ℕ) (E : ℕ → ℝ) (F : ℕ) (G : ℕ → ℝ × ℝ)
    (lo hi : ℤ → ℝ) : Prop where
  /-- The position above the list lies above the host. -/
  above : E 0 ≤ lo (r.top + 1)
  /-- Each listed position lies in its bin. -/
  bin : ∀ i < r.bins.length, r.bins.getD i 0 < K ∧ E (r.bins.getD i 0 + 1) ≤ lo (r.top - i) ∧
    hi (r.top - i) ≤ E (r.bins.getD i 0)
  /-- Without a stop, the position below the list lies below the host. -/
  below : r.stop = none → hi (r.top - r.bins.length) ≤ E K
  /-- With a stop, the position below the list lies in its forbidden interval. -/
  forbidden : ∀ f, r.stop = some f →
    f < F ∧ (G f).1 ≤ lo (r.top - r.bins.length) ∧ hi (r.top - r.bins.length) ≤ (G f).2

/-- The weighted value of a choice of the top `m ρ` listed positions of each ray. -/
def stripValue (R : ℕ) (w : ℕ → ℕ → ℝ) (strip : ℕ → RayStrip) (m : ℕ → ℕ) : ℝ :=
  ∑ ρ ∈ Finset.range R, ∑ i ∈ Finset.range (m ρ), w ρ ((strip ρ).bins.getD i 0)

/-- A choice of top segments within the lists that respects every conflict: two nonempty
segments of conflicting rays have least levels summing to at least one. -/
def StripFeasible (C : List (ℕ × ℕ)) (strip : ℕ → RayStrip) (m : ℕ → ℕ) : Prop :=
  (∀ ρ, m ρ ≤ (strip ρ).bins.length) ∧ ∀ e ∈ C, 0 < m e.1 → 0 < m e.2 →
    1 ≤ ((strip e.1).top - m e.1 + 1) + ((strip e.2).top - m e.2 + 1)

/-- A plus ray and a minus ray whose origins sum to `1 / d` of the target, for a divisor
`d` of the targets. Their sites at a common phase sum to `n / d` plus a multiple of the
period. -/
def PhaseConflict (l : Filter ℕ) (ρ ρ' : PhaseRay) : Prop :=
  ρ.plus = true ∧ ρ'.plus = false ∧ ∃ d : ℕ, 0 < d ∧ (∀ᶠ n in l, d ∣ n) ∧
    (ρ.num * ρ'.den + ρ'.num * ρ.den) * d = ρ.den * ρ'.den

/-- The integer bin `(E (r + 1) n, E r n]`. -/
noncomputable def phaseBin (E : ℕ → ℝ) (n r : ℕ) : Finset ℤ :=
  Finset.Ioc ⌊E (r + 1) * n⌋ ⌊E r * n⌋

/-- Membership in an integer bin. -/
theorem mem_phaseBin {E : ℕ → ℝ} {n r : ℕ} {z : ℤ} :
    z ∈ phaseBin E n r ↔ E (r + 1) * n < z ∧ (z : ℝ) ≤ E r * n := by
  rw [phaseBin, Finset.mem_Ioc, Int.floor_lt, Int.le_floor]

open Classical in
/-- The members in an integer bin with nonnegative ends are the members counted by the
prefix counts. -/
theorem card_phaseBin_memInt (S₀ : AddSubmonoid ℕ) {E : ℕ → ℝ} {n r : ℕ}
    (h₀ : 0 ≤ E (r + 1)) (h₁ : E (r + 1) ≤ E r) :
    ((phaseBin E n r).filter (MemInt S₀)).card =
      semigroupPrefixCard S₀ ⌊E r * n⌋₊ - semigroupPrefixCard S₀ ⌊E (r + 1) * n⌋₊ := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hle : ⌊E (r + 1) * n⌋₊ ≤ ⌊E r * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right h₁ hn)
  rw [semigroupPrefixCard_eq_add S₀ hle, Nat.add_sub_cancel_left]
  have hA : (⌊E (r + 1) * n⌋₊ : ℤ) = ⌊E (r + 1) * n⌋ :=
    Int.natCast_floor_eq_floor (mul_nonneg h₀ hn)
  have hB : (⌊E r * n⌋₊ : ℤ) = ⌊E r * n⌋ :=
    Int.natCast_floor_eq_floor (mul_nonneg (h₀.trans h₁) hn)
  apply Finset.card_nbij' Int.toNat (fun m : ℕ => (m : ℤ))
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_filter, phaseBin, Finset.mem_Ioc, ← hA, ← hB] at hz
    obtain ⟨⟨hlo, hhi⟩, m, hm, rfl⟩ := hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Int.toNat_natCast]
    exact ⟨⟨by omega, by omega⟩, hm⟩
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm
    rw [Finset.mem_coe, Finset.mem_filter, phaseBin, Finset.mem_Ioc, ← hA, ← hB]
    dsimp only
    exact ⟨⟨by omega, by omega⟩, m, hm.2, rfl⟩
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_filter, phaseBin, Finset.mem_Ioc, ← hA] at hz
    simp only
    omega
  · intro m _
    simp

open Classical in
/-- The normalized member count of a bin tends to its mass. -/
theorem tendsto_card_phaseBin {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) {E : ℕ → ℝ} {r : ℕ} (h₀ : 0 ≤ E (r + 1)) (h₁ : E (r + 1) ≤ E r) :
    Tendsto (fun n => (((phaseBin E n r).filter (MemInt (S n))).card : ℝ) / n) l
      (𝓝 (P (E r) - P (E (r + 1)))) := by
  refine ((hP.tendsto (E r)).sub (hP.tendsto (E (r + 1)))).congr fun n => ?_
  rw [card_phaseBin_memInt (S n) h₀ h₁, prefixDensity, prefixDensity, ← sub_div,
    mul_comm (E r), mul_comm (E (r + 1))]
  congr 1
  rw [Nat.cast_sub (semigroupPrefixCard_mono _ (Nat.floor_le_floor
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))))]

/-! ## The finite count at one phase -/

/-- The finite form of `RayStrip.Holds` at one target and phase, for the sites `site j` of
the ray: the site above the list is above the host, each listed site lies in its bin, and the
site below the list lies below the host or is omitted. -/
structure RayStrip.SiteHolds (r : RayStrip) (S₀ : AddSubmonoid ℕ) (K : ℕ) (E : ℕ → ℝ)
    (n : ℕ) (site : ℤ → ℤ) : Prop where
  /-- The site above the list lies above the host. -/
  above : E 0 * n < site (r.top + 1)
  /-- Each listed site lies in its bin. -/
  bin : ∀ i < r.bins.length, r.bins.getD i 0 < K ∧ E (r.bins.getD i 0 + 1) * n < site (r.top - i) ∧
    (site (r.top - i) : ℝ) ≤ E (r.bins.getD i 0) * n
  /-- Without a stop, the site below the list lies below the host. -/
  below : r.stop = none → (site (r.top - r.bins.length) : ℝ) ≤ E K * n
  /-- With a stop, the site below the list is omitted. -/
  forbidden : r.stop ≠ none → ¬ MemInt S₀ (site (r.top - r.bins.length))

open Classical in
/-- The weighted count of the members of each bin with a given phase on each ray. -/
noncomputable def phaseValue (S₀ : AddSubmonoid ℕ) (E : ℕ → ℝ) (K R : ℕ) (ray : ℕ → PhaseRay)
    (w : ℕ → ℕ → ℝ) (n x : ℕ) (u : ℤ) : ℝ :=
  ∑ ρ ∈ Finset.range R, ∑ r ∈ Finset.range K,
    w ρ r * ((((phaseBin E n r).filter (MemInt S₀)).filter
      (fun z => (ray ρ).phase n x z = u)).card : ℝ)

open Classical in
/-- Each ray counts every member of every bin once over the phases `0 ≤ u < x`. -/
theorem sum_phaseValue (S₀ : AddSubmonoid ℕ) (E : ℕ → ℝ) (K R : ℕ) (ray : ℕ → PhaseRay)
    (w : ℕ → ℕ → ℝ) (n : ℕ) {x : ℕ} (hx : 0 < x) :
    ∑ u ∈ Finset.Ico (0 : ℤ) x, phaseValue S₀ E K R ray w n x u =
      ∑ r ∈ Finset.range K, (∑ ρ ∈ Finset.range R, w ρ r) *
        (((phaseBin E n r).filter (MemInt S₀)).card : ℝ) := by
  have hx' : (0 : ℤ) < x := by exact_mod_cast hx
  calc
    _ = ∑ ρ ∈ Finset.range R, ∑ r ∈ Finset.range K,
        w ρ r * (((phaseBin E n r).filter (MemInt S₀)).card : ℝ) := by
      unfold phaseValue
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.card_eq_sum_card_fiberwise (f := fun z => (ray ρ).phase n x z)
        (t := Finset.Ico (0 : ℤ) x) (s := (phaseBin E n r).filter (MemInt S₀))]
      · push_cast
        rfl
      · intro z _
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨Int.emod_nonneg _ hx'.ne', Int.emod_lt_of_pos _ hx'⟩
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]

/-- A predicate on `[0, len)` that is closed downward holds exactly below its count. -/
private theorem filter_range_eq_range_card {len : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ i j, i ≤ j → j < len → p j → p i) :
    (Finset.range len).filter p = Finset.range ((Finset.range len).filter p).card := by
  induction len with
  | zero => simp
  | succ len ih =>
    have ih' := ih fun i j hij hj => hp i j hij (by omega)
    by_cases hlen : p len
    · have hall : (Finset.range (len + 1)).filter p = Finset.range (len + 1) := by
        rw [Finset.filter_eq_self]
        intro i hi
        exact hp i len (by simp at hi; omega) (by omega) hlen
      rw [hall, Finset.card_range]
    · have hsame : (Finset.range (len + 1)).filter p = (Finset.range len).filter p := by
        rw [Finset.range_add_one, Finset.filter_insert]
        simp only [hlen, ↓reduceIte]
      rw [hsame]
      exact ih'

/-- The starts of a conflicting pair of rays sum to `n / d`. -/
private theorem start_add_start {ρ ρ' : PhaseRay} {n d : ℕ} (hρ : 0 < ρ.den) (hρ' : 0 < ρ'.den)
    (hdn : ρ.den ∣ n) (hdn' : ρ'.den ∣ n) (hd : d ∣ n)
    (heq : (ρ.num * ρ'.den + ρ'.num * ρ.den) * d = ρ.den * ρ'.den) :
    ρ.start n + ρ'.start n = ((n / d : ℕ) : ℤ) := by
  unfold PhaseRay.start
  have hp := Nat.mul_div_cancel' hdn
  have hp' := Nat.mul_div_cancel' hdn'
  have hq := Nat.mul_div_cancel' hd
  have hpos : (0 : ℤ) < ρ.den * ρ'.den := by positivity
  apply Int.eq_of_mul_eq_mul_left hpos.ne'
  have hpz : (ρ.den : ℤ) * ((n / ρ.den : ℕ) : ℤ) = n := by exact_mod_cast hp
  have hpz' : (ρ'.den : ℤ) * ((n / ρ'.den : ℕ) : ℤ) = n := by exact_mod_cast hp'
  have hqz : (d : ℤ) * ((n / d : ℕ) : ℤ) = n := by exact_mod_cast hq
  have heqz : ((ρ.num : ℤ) * ρ'.den + ρ'.num * ρ.den) * d = ρ.den * ρ'.den := by
    exact_mod_cast heq
  linear_combination ((ρ.num : ℤ) * ρ'.den) * hpz + ((ρ'.num : ℤ) * ρ.den) * hpz' -
    ((ρ.num : ℤ) * ρ'.den + ρ'.num * ρ.den) * hqz + ((n / d : ℕ) : ℤ) * heqz

open Classical in
/-- The members of a bin with a given phase on a ray are its occupied listed sites in that
bin. -/
private theorem phaseFiber_eq {S₀ : AddSubmonoid ℕ} {E : ℕ → ℝ} {K n x : ℕ} {u : ℤ}
    (ρ : PhaseRay) (st : RayStrip) {m : ℕ} (hx : 0 < x) (hxS : x ∈ S₀)
    (hu₀ : 0 ≤ u) (hu : u < x) (hE : ∀ i j, i ≤ j → j ≤ K → E j ≤ E i)
    (H : st.SiteHolds S₀ K E n (ρ.site n x u)) (hm : m ≤ st.bins.length)
    (hocc : ∀ i < st.bins.length, MemInt S₀ (ρ.site n x u (st.top - i)) ↔ i < m)
    (r : ℕ) (hr : r < K) :
    (((phaseBin E n r).filter (MemInt S₀)).filter (fun z => ρ.phase n x z = u)) =
      ((Finset.range m).filter (fun i => st.bins.getD i 0 = r)).image
        (fun i : ℕ => ρ.site n x u (st.top - i)) := by
  have hxz : (0 : ℤ) < x := by exact_mod_cast hx
  have hsite_mono {j j' : ℤ} (h : j ≤ j') : ρ.site n x u j ≤ ρ.site n x u j' := by
    have := ρ.site_add n x u j (j' - j)
    rw [show j + (j' - j) = j' by ring] at this
    rw [this]
    nlinarith
  have hn := Nat.cast_nonneg (α := ℝ) n
  ext z
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hzbin, hzS⟩, hzphase⟩
    obtain ⟨j, rfl⟩ := ρ.exists_site_of_phase hzphase
    rw [mem_phaseBin] at hzbin
    -- the level is at most the top
    have hjtop : j ≤ st.top := by
      by_contra hj
      have h1 : (ρ.site n x u (st.top + 1) : ℝ) ≤ ρ.site n x u j := by
        exact_mod_cast hsite_mono (show st.top + 1 ≤ j by omega)
      have h3 : E r * n ≤ E 0 * n :=
        mul_le_mul_of_nonneg_right (hE 0 r (Nat.zero_le _) hr.le) hn
      linarith [hzbin.2, H.above]
    -- the level is above the end of the list
    have hjlen : st.top - st.bins.length < j := by
      by_contra hj
      have hle : (ρ.site n x u j : ℝ) ≤ ρ.site n x u (st.top - st.bins.length) := by
        exact_mod_cast hsite_mono (show j ≤ st.top - st.bins.length by omega)
      cases hstop : st.stop with
      | none =>
        have h3 : E K * n ≤ E (r + 1) * n :=
          mul_le_mul_of_nonneg_right (hE (r + 1) K (by omega) le_rfl) hn
        linarith [hzbin.1, H.below hstop]
      | some f =>
        apply H.forbidden (by simp [hstop])
        obtain ⟨z', hz', hz'eq⟩ := hzS
        refine ⟨z' + ((st.top - st.bins.length - j).toNat) * x,
          S₀.add_mem hz' (S₀.nsmul_mem hxS _), ?_⟩
        have := ρ.site_add n x u j (st.top - st.bins.length - j)
        rw [show j + (st.top - st.bins.length - j) = st.top - st.bins.length by ring] at this
        rw [this, ← hz'eq]
        push_cast
        rw [Int.toNat_of_nonneg (by omega)]
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < st.bins.length ∧ j = st.top - i :=
      ⟨(st.top - j).toNat, by omega, by omega⟩
    refine ⟨i, ⟨(hocc i hi).mp hzS, ?_⟩, rfl⟩
    -- the listed bin is the bin of the member
    obtain ⟨hbK, hb₁, hb₂⟩ := H.bin i hi
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h3 : E r * n ≤ E (st.bins.getD i 0 + 1) * n :=
        mul_le_mul_of_nonneg_right (hE _ r (by omega) hr.le) hn
      linarith [hzbin.2]
    · have h3 : E (st.bins.getD i 0) * n ≤ E (r + 1) * n :=
        mul_le_mul_of_nonneg_right (hE _ _ (by omega) hbK.le) hn
      linarith [hzbin.1]
  · rintro ⟨i, ⟨him, hbin⟩, rfl⟩
    have hi : i < st.bins.length := lt_of_lt_of_le him hm
    obtain ⟨_, hb₁, hb₂⟩ := H.bin i hi
    rw [hbin] at hb₁ hb₂
    exact ⟨⟨mem_phaseBin.mpr ⟨hb₁, hb₂⟩, (hocc i hi).mpr him⟩, ρ.phase_site hu₀ hu _⟩

open Classical in
/-- **The finite phase count.** At a phase whose sites satisfy the strip data, the weighted
phase count is the value of a feasible choice, so it is at most any bound for those
values. -/
theorem phaseValue_le_of_siteHolds {S₀ : AddSubmonoid ℕ} {E : ℕ → ℝ} {K R : ℕ}
    {ray : ℕ → PhaseRay} {w : ℕ → ℕ → ℝ} {n x : ℕ} {u : ℤ} {C : List (ℕ × ℕ)}
    {strip : ℕ → RayStrip} {g : ℝ} (hx : 0 < x) (hxS : x ∈ S₀) (hn : n ∉ S₀)
    (hu₀ : 0 ≤ u) (hu : u < x) (hE : ∀ i j, i ≤ j → j ≤ K → E j ≤ E i)
    (hden : ∀ ρ < R, 0 < (ray ρ).den ∧ (ray ρ).den ∣ n)
    (hC : ∀ e ∈ C, e.1 < R → e.2 < R → (ray e.1).plus = true ∧ (ray e.2).plus = false ∧
      ∃ d : ℕ, 0 < d ∧ d ∣ n ∧
        ((ray e.1).num * (ray e.2).den + (ray e.2).num * (ray e.1).den) * d =
          (ray e.1).den * (ray e.2).den)
    (hholds : ∀ ρ < R, (strip ρ).SiteHolds S₀ K E n ((ray ρ).site n x u))
    (hbound : ∀ m, StripFeasible C strip m → stripValue R w strip m ≤ g) :
    phaseValue S₀ E K R ray w n x u ≤ g := by
  -- The occupied listed positions of each ray form a top segment of length `m ρ`.
  let occ (ρ : ℕ) (i : ℕ) : Prop := MemInt S₀ ((ray ρ).site n x u ((strip ρ).top - i))
  let m (ρ : ℕ) : ℕ := if ρ < R then
    ((Finset.range (strip ρ).bins.length).filter (occ ρ)).card else 0
  have hocc_down (ρ : ℕ) (i j : ℕ) (hij : i ≤ j) (hj : occ ρ j) : occ ρ i := by
    obtain ⟨z, hz, hzeq⟩ := hj
    refine ⟨z + (j - i) * x, S₀.add_mem hz (S₀.nsmul_mem hxS _), ?_⟩
    have := (ray ρ).site_add n x u ((strip ρ).top - j) (j - i : ℕ)
    rw [show (strip ρ).top - (j : ℤ) + ((j - i : ℕ) : ℤ) = (strip ρ).top - i by
      push_cast [Nat.cast_sub hij]; ring] at this
    rw [this, ← hzeq]
    push_cast
    ring
  have hrange (ρ : ℕ) (hρ : ρ < R) :
      (Finset.range (strip ρ).bins.length).filter (occ ρ) = Finset.range (m ρ) := by
    simp only [m, hρ, ↓reduceIte]
    exact filter_range_eq_range_card _ fun i j hij _ hj => hocc_down ρ i j hij hj
  have hm_le (ρ : ℕ) : m ρ ≤ (strip ρ).bins.length := by
    by_cases hρ : ρ < R
    · simp only [m, hρ, ↓reduceIte]
      exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    · simp only [m, hρ, ↓reduceIte]
      exact Nat.zero_le _
  have hocc_iff (ρ : ℕ) (hρ : ρ < R) (i : ℕ) (hi : i < (strip ρ).bins.length) :
      occ ρ i ↔ i < m ρ := by
    have := congrArg (i ∈ ·) (hrange ρ hρ)
    simp only [Finset.mem_filter, Finset.mem_range, eq_iff_iff] at this
    exact ⟨fun h => this.mp ⟨hi, h⟩, fun h => (this.mpr h).2⟩
  -- The members of a bin with phase `u` on ray `ρ` are the occupied listed sites in it.
  have hfiber (ρ : ℕ) (hρ : ρ < R) (r : ℕ) (hr : r < K) :=
    phaseFiber_eq (ray ρ) (strip ρ) hx hxS hu₀ hu hE (hholds ρ hρ) (hm_le ρ)
      (hocc_iff ρ hρ) r hr
  -- The phase count is the value of the occupied choice.
  have hvalue : phaseValue S₀ E K R ray w n x u = stripValue R w strip m := by
    unfold phaseValue stripValue
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρ' := Finset.mem_range.mp hρ
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (m ρ)) (t := Finset.range K)
      (g := fun i => (strip ρ).bins.getD i 0)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [hfiber ρ hρ' r (Finset.mem_range.mp hr), Finset.card_image_of_injOn]
      · rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
          nsmul_eq_mul, mul_comm]
      · intro i _ i' _ h
        have hxz : (0 : ℤ) < x := by exact_mod_cast hx
        have := (ray ρ).site_add n x u ((strip ρ).top - i) 0
        simp only [PhaseRay.site] at h
        have : ((strip ρ).top - (i : ℤ)) * x = ((strip ρ).top - (i' : ℤ)) * x := by linarith
        have := mul_right_cancel₀ hxz.ne' this
        omega
    · intro i hi
      exact Finset.mem_range.mpr ((hholds ρ hρ').bin i
        (lt_of_lt_of_le (Finset.mem_range.mp hi) (hm_le ρ))).1
  rw [hvalue]
  refine hbound m ⟨hm_le, fun e he h₁ h₂ => ?_⟩
  -- Conflicting occupied sites force their least levels to sum to at least one.
  have hR₁ : e.1 < R := by by_contra h; simp [m, h] at h₁
  have hR₂ : e.2 < R := by by_contra h; simp [m, h] at h₂
  obtain ⟨hplus, hminus, d, hd, hdn, heq⟩ := hC e he hR₁ hR₂
  have ho₁ := (hocc_iff e.1 hR₁ (m e.1 - 1) (by have := hm_le e.1; omega)).mpr (by omega)
  have ho₂ := (hocc_iff e.2 hR₂ (m e.2 - 1) (by have := hm_le e.2; omega)).mpr (by omega)
  obtain ⟨z₁, hz₁, hz₁eq⟩ := ho₁
  obtain ⟨z₂, hz₂, hz₂eq⟩ := ho₂
  by_contra hlt
  have hstart := start_add_start (hden e.1 hR₁).1 (hden e.2 hR₂).1 (hden e.1 hR₁).2
    (hden e.2 hR₂).2 hdn heq
  apply hn
  have hsum : ((n / d : ℕ) : ℤ) = z₁ + z₂ +
      (-(((strip e.1).top - ((m e.1 - 1 : ℕ) : ℤ)) + ((strip e.2).top - ((m e.2 - 1 : ℕ) : ℤ))))
        * x := by
    rw [← hstart, hz₁eq, hz₂eq]
    simp only [PhaseRay.site, PhaseRay.dir, hplus, hminus]
    norm_num
    ring
  have hnd : n / d ∈ S₀ := by
    have hk : 0 ≤ -(((strip e.1).top - ((m e.1 - 1 : ℕ) : ℤ)) +
        ((strip e.2).top - ((m e.2 - 1 : ℕ) : ℤ))) := by
      push_cast [Nat.cast_sub (show 1 ≤ m e.1 by omega), Nat.cast_sub (show 1 ≤ m e.2 by omega)]
      omega
    have hmem := S₀.add_mem (S₀.add_mem hz₁ hz₂) (S₀.nsmul_mem hxS (-(((strip e.1).top -
      ((m e.1 - 1 : ℕ) : ℤ)) + ((strip e.2).top - ((m e.2 - 1 : ℕ) : ℤ)))).toNat)
    convert hmem using 1
    apply @Nat.cast_injective ℤ
    rw [hsum, smul_eq_mul]
    push_cast
    rw [Int.toNat_of_nonneg hk]
  have := S₀.nsmul_mem hnd d
  rwa [smul_eq_mul, Nat.mul_div_cancel' hdn] at this

/-! ## The ray phase bound -/

/-- The integers of a finite set inside a real interval number at most its length plus one. -/
private theorem card_le_of_forall_mem_Icc {s : Finset ℤ} {A B : ℝ}
    (h : ∀ u ∈ s, A ≤ u ∧ (u : ℝ) ≤ B) : (s.card : ℝ) ≤ max (B - A + 1) 0 := by
  have hsub : s ⊆ Finset.Icc ⌈A⌉ ⌊B⌋ := fun u hu => by
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    exact h u hu
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have hcast : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℝ) = max ((⌊B⌋ + 1 - ⌈A⌉ : ℤ) : ℝ) 0 := by
    rw [← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max, Int.cast_zero]
  calc (s.card : ℝ) ≤ (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = max ((⌊B⌋ + 1 - ⌈A⌉ : ℤ) : ℝ) 0 := hcast
    _ ≤ max (B - A + 1) 0 := by
      refine max_le_max ?_ le_rfl
      push_cast
      linarith [Int.floor_le B, Int.le_ceil A]

open Classical in
/-- The integers of one phase on a ray inside a real interval number at most its length over
the period plus one. -/
private theorem card_phase_filter_le (ρ : PhaseRay) {n x : ℕ} (hx : 0 < x) (u : ℤ)
    {s : Finset ℤ} {A B : ℝ} (h : ∀ z ∈ s, A ≤ z ∧ (z : ℝ) ≤ B) :
    ((s.filter (fun z => ρ.phase n x z = u)).card : ℝ) ≤ max ((B - A) / x + 1) 0 := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hlev (z : ℤ) (hz : ρ.phase n x z = u) :
      z = ρ.site n x u 0 + ((z - ρ.site n x u 0) / x) * x := by
    obtain ⟨j, rfl⟩ := ρ.exists_site_of_phase hz
    have hj := ρ.site_add n x u 0 j
    rw [zero_add] at hj
    rw [hj, add_sub_cancel_left, Int.mul_ediv_cancel _ (by exact_mod_cast hx.ne')]
  rw [← Finset.card_image_of_injOn (f := fun z => (z - ρ.site n x u 0) / (x : ℤ))
    fun z hz z' hz' heq => by
      rw [hlev z (Finset.mem_filter.mp hz).2, hlev z' (Finset.mem_filter.mp hz').2]
      simp only at heq
      rw [heq]]
  refine (card_le_of_forall_mem_Icc (A := (A - ρ.site n x u 0) / x)
    (B := (B - ρ.site n x u 0) / x) fun j hj => ?_).trans (le_of_eq ?_)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_filter.mp hz
    obtain ⟨hA, hB⟩ := h z hz₁
    have hz' := hlev z hz₂
    generalize (z - ρ.site n x u 0) / (x : ℤ) = q at hz' ⊢
    have hcast : (z : ℝ) = (ρ.site n x u 0 : ℝ) + q * x := by exact_mod_cast hz'
    constructor
    · rw [div_le_iff₀ hx']
      linarith
    · rw [le_div_iff₀ hx']
      linarith
  · congr 1
    ring

open Classical in
/-- At any phase the weighted phase count is at most the total absolute weight times the
number of sites a ray can have in the host, once the period is at least half its scale. -/
private theorem phaseValue_le_crude {S₀ : AddSubmonoid ℕ} {E : ℕ → ℝ} {K R : ℕ}
    {ray : ℕ → PhaseRay} {w : ℕ → ℕ → ℝ} {n x : ℕ} {a : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hxa : a * n / 2 ≤ x) (hE : ∀ i j, i ≤ j → j ≤ K → E j ≤ E i) (hEK : 0 ≤ E K) (u : ℤ) :
    phaseValue S₀ E K R ray w n x u ≤
      (∑ ρ ∈ Finset.range R, ∑ r ∈ Finset.range K, |w ρ r|) * (2 * E 0 / a + 1) := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hE0 : 0 ≤ E 0 := hEK.trans (hE 0 K (Nat.zero_le _) le_rfl)
  have hb : max ((E 0 * n - E K * n) / x + 1) 0 ≤ 2 * E 0 / a + 1 := by
    refine max_le ?_ (by positivity)
    have hEn : 0 ≤ E K * n := mul_nonneg hEK hn
    have h2 : 2 * E 0 / a * (a * n / 2) = E 0 * n := by
      field_simp
    have h3 : 2 * E 0 / a * (a * n / 2) ≤ 2 * E 0 / a * x :=
      mul_le_mul_of_nonneg_left hxa (by positivity)
    have h4 : (E 0 * n - E K * n) / x ≤ 2 * E 0 / a := by
      rw [div_le_iff₀ hx']
      linarith
    linarith
  unfold phaseValue
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ρ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr' := Finset.mem_range.mp hr
  have hcard := card_phase_filter_le (ray ρ) hx u (n := n)
    (s := (phaseBin E n r).filter (MemInt S₀)) (A := E K * n) (B := E 0 * n) fun z hz => by
      obtain ⟨h1, h2⟩ := mem_phaseBin.mp (Finset.mem_filter.mp hz).1
      have e1 : E K * n ≤ E (r + 1) * n :=
        mul_le_mul_of_nonneg_right (hE _ _ (by omega) le_rfl) hn
      have e2 : E r * n ≤ E 0 * n :=
        mul_le_mul_of_nonneg_right (hE _ _ (Nat.zero_le _) hr'.le) hn
      exact ⟨by linarith, by linarith⟩
  calc w ρ r * ((((phaseBin E n r).filter (MemInt S₀)).filter
        (fun z => (ray ρ).phase n x z = u)).card : ℝ)
      ≤ |w ρ r| * ((((phaseBin E n r).filter (MemInt S₀)).filter
        (fun z => (ray ρ).phase n x z = u)).card : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
    _ ≤ |w ρ r| * (2 * E 0 / a + 1) :=
        mul_le_mul_of_nonneg_left (hcard.trans hb) (abs_nonneg _)

/-- A sum over phases splits into strips of good phases, each bounded by its strip bound, and
the remaining phases, each bounded by a crude bound. -/
private theorem sum_le_of_strips {U : Finset ℤ} {f : ℤ → ℝ} {N : ℕ} {good : ℕ → ℤ → Prop}
    [∀ k, DecidablePred (good k)] [DecidablePred fun u => ∀ k < N, ¬ good k u] {g : ℕ → ℝ}
    {Λ : ℝ} (hg : ∀ k < N, 0 ≤ g k)
    (hgood : ∀ u ∈ U, ∀ k < N, good k u → f u ≤ g k) (hcrude : ∀ u ∈ U, f u ≤ Λ) :
    ∑ u ∈ U, f u ≤ ∑ k ∈ Finset.range N, g k * ((U.filter (good k)).card : ℝ) +
      Λ * ((U.filter fun u : ℤ => ∀ k < N, ¬ good k u).card : ℝ) := by
  have hpt (u : ℤ) (hu : u ∈ U) : f u ≤ ∑ k ∈ Finset.range N, (if good k u then g k else 0) +
      (if ∀ k < N, ¬ good k u then Λ else 0) := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range N, (if good k u then g k else 0) :=
      Finset.sum_nonneg fun k hk => by
        split_ifs
        · exact hg k (Finset.mem_range.mp hk)
        · exact le_rfl
    by_cases hb : ∀ k < N, ¬ good k u
    · rw [ite_eq_left hb]
      linarith [hcrude u hu]
    · rw [ite_eq_right hb, add_zero]
      obtain ⟨k, hk, hgk⟩ : ∃ k < N, good k u := by
        by_contra h
        exact hb fun k hk hgk => h ⟨k, hk, hgk⟩
      calc f u ≤ g k := hgood u hu k hk hgk
        _ = if good k u then g k else 0 := (ite_eq_left hgk).symm
        _ ≤ _ := Finset.single_le_sum (f := fun k => if good k u then g k else 0)
            (fun k hk => by
              split_ifs
              · exact hg k (Finset.mem_range.mp hk)
              · exact le_rfl) (Finset.mem_range.mpr hk)
  calc ∑ u ∈ U, f u ≤ ∑ u ∈ U, (∑ k ∈ Finset.range N, (if good k u then g k else 0) +
        (if ∀ k < N, ¬ good k u then Λ else 0)) := Finset.sum_le_sum hpt
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

open Classical in
/-- **The ray phase bound.** Let `x n` be an actual period of a profile at the scale `a > 0`
along targets the submonoids omit. Cut the phase band `[0, a]` into strips `c 0 = 0 ≤ ⋯ ≤
c N = a`. Suppose that on each strip the listed positions of every ray satisfy the strip data
at the strip ends, against the bin edges `E 0 ≥ ⋯ ≥ E K ≥ 0` and the forbidden intervals `G`,
and that `g k` bounds the weighted value of every choice of top segments on strip `k` that
respects the conflicts. Then the weighted bin masses are at most the sum of the strip bounds
times the strip widths. -/
theorem rayPhase_le {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile l S P) {x : ℕ → ℕ} {a : ℝ} (hxS : ∀ᶠ n in l, x n ∈ S n)
    (hxa : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a)) (ha : 0 < a)
    (homits : ∀ᶠ n in l, n ∉ S n) {K : ℕ} {E : ℕ → ℝ}
    (hE : ∀ i j, i ≤ j → j ≤ K → E j ≤ E i) (hEK : 0 ≤ E K) {R : ℕ} {ray : ℕ → PhaseRay}
    (hden : ∀ ρ < R, 0 < (ray ρ).den ∧ ∀ᶠ n in l, (ray ρ).den ∣ n) {C : List (ℕ × ℕ)}
    (hC : ∀ e ∈ C, e.1 < R → e.2 < R → PhaseConflict l (ray e.1) (ray e.2)) {F : ℕ}
    {G : ℕ → ℝ × ℝ} (hG : ∀ f < F, ForbiddenInterval l S (G f).1 (G f).2) {N : ℕ}
    {c : ℕ → ℝ} (hc : ∀ k < N, c k ≤ c (k + 1)) (hc₀ : c 0 = 0) (hcN : c N = a)
    {strip : ℕ → ℕ → RayStrip} {w : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hholds : ∀ k < N, ∀ ρ < R, (strip k ρ).Holds K E F G
      ((ray ρ).low a (c k) (c (k + 1))) ((ray ρ).high a (c k) (c (k + 1))))
    (hbound : ∀ k < N, ∀ m, StripFeasible C (strip k) m → stripValue R w (strip k) m ≤ g k) :
    ∑ r ∈ Finset.range K, (∑ ρ ∈ Finset.range R, w ρ r) * (P (E r) - P (E (r + 1))) ≤
      ∑ k ∈ Finset.range N, g k * (c (k + 1) - c k) := by
  -- Each strip bound is nonnegative, by the empty choice.
  have hg (k : ℕ) (hk : k < N) : 0 ≤ g k := by
    have := hbound k hk (fun _ => 0) ⟨fun _ => Nat.zero_le _, fun _ _ h => absurd h (lt_irrefl 0)⟩
    simpa [stripValue] using this
  have hE0 : 0 ≤ E 0 := hEK.trans (hE 0 K (Nat.zero_le _) le_rfl)
  set Λ := (∑ ρ ∈ Finset.range R, ∑ r ∈ Finset.range K, |w ρ r|) * (2 * E 0 / a + 1)
  have hΛ : 0 ≤ Λ := mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    abs_nonneg _) (by positivity)
  have hG0 : 0 ≤ ∑ k ∈ Finset.range N, g k :=
    Finset.sum_nonneg fun k hk => hg k (Finset.mem_range.mp hk)
  -- A bound on the levels of all listed positions.
  obtain ⟨Jn, hJn⟩ : ∃ Jn : ℕ, ∀ k < N, ∀ ρ < R,
      (strip k ρ).top.natAbs + (strip k ρ).bins.length + 1 ≤ Jn :=
    ⟨∑ k ∈ Finset.range N, ∑ ρ ∈ Finset.range R,
      ((strip k ρ).top.natAbs + (strip k ρ).bins.length + 1), fun k hk ρ hρ =>
      (Finset.single_le_sum (f := fun ρ => (strip k ρ).top.natAbs + (strip k ρ).bins.length + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hρ)).trans
      (Finset.single_le_sum (f := fun k => ∑ ρ ∈ Finset.range R,
        ((strip k ρ).top.natAbs + (strip k ρ).bins.length + 1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk))⟩
  have hJ {k : ℕ} (hk : k < N) {ρ : ℕ} (hρ : ρ < R) {j : ℤ}
      (hj : |j| ≤ |(strip k ρ).top| + (strip k ρ).bins.length + 1) : |(j : ℝ)| ≤ Jn := by
    have h2 : |j| ≤ (Jn : ℤ) := by
      calc |j| ≤ |(strip k ρ).top| + (strip k ρ).bins.length + 1 := hj
        _ = (((strip k ρ).top.natAbs + (strip k ρ).bins.length + 1 : ℕ) : ℤ) := by
          push_cast [Int.natCast_natAbs]
          ring
        _ ≤ Jn := by exact_mod_cast hJn k hk ρ hρ
    rw [← Int.cast_abs]
    exact_mod_cast h2
  -- It suffices to prove the bound up to `η` times a fixed constant, for every `η > 0`.
  suffices key : ∀ η > 0, ∑ r ∈ Finset.range K, (∑ ρ ∈ Finset.range R, w ρ r) *
      (P (E r) - P (E (r + 1))) ≤ ∑ k ∈ Finset.range N, g k * (c (k + 1) - c k) +
        η * (∑ k ∈ Finset.range N, g k + 3 * Λ * (N + 1)) by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hM : 0 ≤ ∑ k ∈ Finset.range N, g k + 3 * Λ * (N + 1) := by positivity
    have h1 := key (ε / (∑ k ∈ Finset.range N, g k + 3 * Λ * (N + 1) + 1)) (by positivity)
    have h2 : ε / (∑ k ∈ Finset.range N, g k + 3 * Λ * (N + 1) + 1) *
        (∑ k ∈ Finset.range N, g k + 3 * Λ * (N + 1)) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  intro η hη
  -- The period error allowed at the levels in use.
  obtain ⟨δ, hδ, hJδ, hδη, hδa⟩ : ∃ δ : ℝ, 0 < δ ∧ (Jn : ℝ) * δ < η / 2 ∧ δ ≤ η / 2 ∧
      δ ≤ a / 2 := by
    refine ⟨min (a / 2) (η / (2 * (Jn + 1))), by positivity, ?_, ?_, min_le_left _ _⟩
    · calc (Jn : ℝ) * min (a / 2) (η / (2 * (Jn + 1))) ≤ Jn * (η / (2 * (Jn + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
        _ < η / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    · refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Nat.cast_nonneg (α := ℝ) Jn]
  -- The eventual facts used at each target.
  have hforb : ∀ᶠ n in l, ∀ k < N, ∀ ρ < R, ∀ f, (strip k ρ).stop = some f → ∀ z ∈ S n,
      ¬ (((ray ρ).low a (c k) (c (k + 1))
          ((strip k ρ).top - (strip k ρ).bins.length) + η / 2) * n ≤ (z : ℝ) ∧
        (z : ℝ) ≤ ((ray ρ).high a (c k) (c (k + 1))
          ((strip k ρ).top - (strip k ρ).bins.length) - η / 2) * n) := by
    have hall : ∀ k ∈ Finset.range N, ∀ ρ ∈ Finset.range R, ∀ᶠ n in l, ∀ f,
        (strip k ρ).stop = some f → ∀ z ∈ S n,
        ¬ (((ray ρ).low a (c k) (c (k + 1))
            ((strip k ρ).top - (strip k ρ).bins.length) + η / 2) * n ≤ (z : ℝ) ∧
          (z : ℝ) ≤ ((ray ρ).high a (c k) (c (k + 1))
            ((strip k ρ).top - (strip k ρ).bins.length) - η / 2) * n) := by
      intro k hk ρ hρ
      have H := hholds k (Finset.mem_range.mp hk) ρ (Finset.mem_range.mp hρ)
      cases hs : (strip k ρ).stop with
      | none => exact Eventually.of_forall fun _ f hf => nomatch hf
      | some f₀ =>
        obtain ⟨hf, hL, hU⟩ := H.forbidden f₀ hs
        filter_upwards [hG f₀ hf ((ray ρ).low a (c k) (c (k + 1))
          ((strip k ρ).top - (strip k ρ).bins.length) + η / 2) ((ray ρ).high a (c k) (c (k + 1))
          ((strip k ρ).top - (strip k ρ).bins.length) - η / 2) (by linarith) (by linarith)]
          with n hn f hf' z hz
        obtain rfl := Option.some.inj hf'
        exact hn z hz
    filter_upwards [(Filter.eventually_all_finset _).mpr fun k hk =>
      (Filter.eventually_all_finset _).mpr (hall k hk)] with n hn k hk ρ hρ
    exact hn k (Finset.mem_range.mpr hk) ρ (Finset.mem_range.mpr hρ)
  have hdenev : ∀ᶠ n in l, ∀ ρ < R, (ray ρ).den ∣ n := by
    filter_upwards [(Filter.eventually_all_finset (Finset.range R)).mpr fun ρ hρ =>
      (hden ρ (Finset.mem_range.mp hρ)).2] with n hn ρ hρ
    exact hn ρ (Finset.mem_range.mpr hρ)
  have hconfev : ∀ᶠ n in l, ∀ e ∈ C, e.1 < R → e.2 < R → (ray e.1).plus = true ∧
      (ray e.2).plus = false ∧ ∃ d : ℕ, 0 < d ∧ d ∣ n ∧
        ((ray e.1).num * (ray e.2).den + (ray e.2).num * (ray e.1).den) * d =
          (ray e.1).den * (ray e.2).den := by
    have hall : ∀ e ∈ C.toFinset, ∀ᶠ n in l, e.1 < R → e.2 < R → (ray e.1).plus = true ∧
        (ray e.2).plus = false ∧ ∃ d : ℕ, 0 < d ∧ d ∣ n ∧
          ((ray e.1).num * (ray e.2).den + (ray e.2).num * (ray e.1).den) * d =
            (ray e.1).den * (ray e.2).den := by
      intro e he
      by_cases h : e.1 < R ∧ e.2 < R
      · obtain ⟨hp, hm, d, hd, hdn, heq⟩ := hC e (List.mem_toFinset.mp he) h.1 h.2
        filter_upwards [hdn] with n hn _ _ using ⟨hp, hm, d, hd, hn, heq⟩
      · exact Eventually.of_forall fun _ h₁ h₂ => absurd ⟨h₁, h₂⟩ h
    filter_upwards [(Filter.eventually_all_finset _).mpr hall] with n hn e he
    exact hn e (List.mem_toFinset.mpr he)
  have hscale : ∀ᶠ n in l, |(x n : ℝ) / n - a| < δ := by
    filter_upwards [Metric.tendsto_nhds.mp hxa δ hδ] with n hn
    rwa [Real.dist_eq] at hn
  have hlarge : ∀ᶠ n : ℕ in l, 0 < n ∧ (1 : ℝ) ≤ η * n := by
    filter_upwards [hP.le_atTop (eventually_ge_atTop (⌈1 / η⌉₊ + 1))] with n hn
    refine ⟨by omega, ?_⟩
    have h1 : 1 / η ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / η⌉₊ ≤ n))
    rw [div_le_iff₀ hη] at h1
    linarith
  -- The normalized weighted bin counts tend to the weighted bin masses.
  have hlim : Tendsto (fun n => ∑ r ∈ Finset.range K, (∑ ρ ∈ Finset.range R, w ρ r) *
      ((((phaseBin E n r).filter (MemInt (S n))).card : ℝ) / n)) l
      (𝓝 (∑ r ∈ Finset.range K, (∑ ρ ∈ Finset.range R, w ρ r) * (P (E r) - P (E (r + 1))))) := by
    refine tendsto_finsetSum _ fun r hr => (tendsto_card_phaseBin hP ?_ ?_).const_mul _
    · exact hEK.trans (hE _ _ (by have := Finset.mem_range.mp hr; omega) le_rfl)
    · exact hE _ _ (Nat.le_succ r) (Finset.mem_range.mp hr)
  refine le_of_tendsto hlim ?_
  filter_upwards [hxS, homits, hforb, hdenev, hconfev, hscale, hlarge] with n hxSn hnS hforbn
    hdenn hconfn hscalen ⟨hnpos, hηn⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hxn : (x n : ℝ) = n * ((x n : ℝ) / n) := by field_simp
  have hscale' := abs_lt.mp hscalen
  have hxlow : a * n / 2 ≤ x n := by nlinarith
  have hxhigh : (x n : ℝ) < (a + η / 2) * n := by nlinarith
  have hxpos : 0 < x n := by
    have : (0 : ℝ) < x n := by nlinarith
    exact_mod_cast this
  -- The site errors at the levels in use.
  have herror {j : ℤ} (hj : |(j : ℝ)| ≤ Jn) :
      |(j : ℝ) * ((x n : ℝ) - a * n)| < n * (η / 2) := by
    have e2 : |(x n : ℝ) - a * n| = n * |(x n : ℝ) / n - a| := by
      rw [← abs_of_pos hn', ← abs_mul, abs_of_pos hn', mul_sub, ← hxn]
      ring_nf
    rw [abs_mul, e2]
    calc |(j : ℝ)| * (n * |(x n : ℝ) / n - a|) ≤ Jn * (n * δ) :=
          mul_le_mul hj (mul_le_mul_of_nonneg_left hscalen.le hn'.le) (by positivity)
            (Nat.cast_nonneg _)
      _ = n * (Jn * δ) := by ring
      _ < n * (η / 2) := mul_lt_mul_of_pos_left hJδ hn'
  -- At a good phase of a strip, every ray satisfies the strip data at its sites.
  have hsiteHolds (k : ℕ) (hk : k < N) (u : ℤ)
      (hgu : (c k + η) * n ≤ (u : ℝ) ∧ (u : ℝ) ≤ (c (k + 1) - η) * n) (ρ : ℕ) (hρ : ρ < R) :
      (strip k ρ).SiteHolds (S n) K E n ((ray ρ).site n (x n) u) := by
    have H := hholds k hk ρ hρ
    have hξ₀ : c k + η ≤ (u : ℝ) / n := by
      rw [le_div_iff₀ hn']
      exact hgu.1
    have hξ₁ : (u : ℝ) / n ≤ c (k + 1) - η := by
      rw [div_le_iff₀ hn']
      exact hgu.2
    have hsite (j : ℤ) (hj : |j| ≤ |(strip k ρ).top| + (strip k ρ).bins.length + 1) :
        n * (ray ρ).low a (c k) (c (k + 1)) j + n * (η / 2) < (ray ρ).site n (x n) u j ∧
          ((ray ρ).site n (x n) u j : ℝ) <
            n * (ray ρ).high a (c k) (c (k + 1)) j - n * (η / 2) := by
      have hm := (ray ρ).low_high_margin (a := a) hξ₀ hξ₁ j
      rw [(ray ρ).site_cast hnpos (hdenn ρ hρ) (hden ρ hρ).1 a u j]
      have herr := abs_lt.mp (herror (hJ hk hρ hj))
      have h1 := mul_le_mul_of_nonneg_left hm.1 hn'.le
      have h2 := mul_le_mul_of_nonneg_left hm.2 hn'.le
      constructor <;> linarith
    have hlevel (i : ℤ) (h₀ : -1 ≤ i) (h₁ : i ≤ (strip k ρ).bins.length) :
        |(strip k ρ).top - i| ≤ |(strip k ρ).top| + (strip k ρ).bins.length + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le (strip k ρ).top],
        by linarith [le_abs_self (strip k ρ).top]⟩
    refine ⟨?_, fun i hi => ?_, fun hs => ?_, fun hs => ?_⟩
    · have := hsite ((strip k ρ).top - (-1)) (hlevel (-1) le_rfl (by omega))
      rw [sub_neg_eq_add] at this
      have h := mul_le_mul_of_nonneg_left H.above hn'.le
      linarith [this.1]
    · obtain ⟨hbK, hb₁, hb₂⟩ := H.bin i hi
      have := hsite ((strip k ρ).top - i) (hlevel i (by omega) (by exact_mod_cast hi.le))
      refine ⟨hbK, ?_, ?_⟩
      · have h := mul_le_mul_of_nonneg_left hb₁ hn'.le
        linarith [this.1]
      · have h := mul_le_mul_of_nonneg_left hb₂ hn'.le
        linarith [this.2]
    · have := hsite ((strip k ρ).top - (strip k ρ).bins.length)
        (hlevel _ (by omega) le_rfl)
      have h := mul_le_mul_of_nonneg_left (H.below hs) hn'.le
      linarith [this.2]
    · obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hs
      rintro ⟨z, hz, hzeq⟩
      have := hsite ((strip k ρ).top - (strip k ρ).bins.length)
        (hlevel _ (by omega) le_rfl)
      have hzr : (z : ℝ) = ((ray ρ).site n (x n) u
          ((strip k ρ).top - (strip k ρ).bins.length) : ℝ) := by
        exact_mod_cast congrArg (Int.cast (R := ℝ)) hzeq
      refine hforbn k hk ρ hρ f hf z hz ⟨?_, ?_⟩
      · linarith [this.1]
      · linarith [this.2]
  -- Sum the phase bounds over the phases.
  have hstrips := sum_le_of_strips (U := Finset.Ico (0 : ℤ) (x n))
    (f := phaseValue (S n) E K R ray w n (x n))
    (good := fun k (u : ℤ) => (c k + η) * n ≤ (u : ℝ) ∧ (u : ℝ) ≤ (c (k + 1) - η) * n) hg
    (fun u hu k hk hgu => by
      obtain ⟨hu₀, hu₁⟩ := Finset.mem_Ico.mp hu
      exact phaseValue_le_of_siteHolds hxpos hxSn hnS hu₀ hu₁ hE
        (fun ρ hρ => ⟨(hden ρ hρ).1, hdenn ρ hρ⟩) hconfn
        (fun ρ hρ => hsiteHolds k hk u hgu ρ hρ) (hbound k hk))
    (fun u _ => phaseValue_le_crude ha hxpos hxlow hE hEK u)
  rw [sum_phaseValue (S n) E K R ray w n hxpos] at hstrips
  -- Each strip has at most its width times the target plus one good phase.
  have hgood (k : ℕ) (hk : k < N) :
      (((Finset.Ico (0 : ℤ) (x n)).filter fun u : ℤ =>
        (c k + η) * n ≤ (u : ℝ) ∧ (u : ℝ) ≤ (c (k + 1) - η) * n).card : ℝ) ≤
        (c (k + 1) - c k) * n + 1 := by
    refine (card_le_of_forall_mem_Icc fun u hu => (Finset.mem_filter.mp hu).2).trans ?_
    have := mul_nonneg (sub_nonneg.mpr (hc k hk)) hn'.le
    refine max_le ?_ (by linarith)
    nlinarith
  -- The remaining phases lie within `η n` of a strip end.
  have hbad : (((Finset.Ico (0 : ℤ) (x n)).filter fun u : ℤ => ∀ k < N,
      ¬ ((c k + η) * n ≤ (u : ℝ) ∧ (u : ℝ) ≤ (c (k + 1) - η) * n)).card : ℝ) ≤
        (N + 1) * (2 * η * n + 1) := by
    have hsub : ((Finset.Ico (0 : ℤ) (x n)).filter fun u : ℤ => ∀ k < N,
        ¬ ((c k + η) * n ≤ (u : ℝ) ∧ (u : ℝ) ≤ (c (k + 1) - η) * n)) ⊆
        (Finset.range (N + 1)).biUnion fun k =>
          (Finset.Ico (0 : ℤ) (x n)).filter fun u : ℤ => |(u : ℝ) - c k * n| < η * n := by
      intro u hu
      obtain ⟨hu', hbadu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu₀, hu₁⟩ := Finset.mem_Ico.mp hu'
      have hu₀' : (0 : ℝ) ≤ u := by exact_mod_cast hu₀
      have hu₁' : (u : ℝ) < x n := by exact_mod_cast hu₁
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      obtain ⟨k₀, hk₀N, hspec, hnext⟩ : ∃ k₀ ≤ N, c k₀ * n ≤ (u : ℝ) ∧
          (k₀ < N → (u : ℝ) < c (k₀ + 1) * n) :=
        ⟨Nat.findGreatest (fun k => c k * n ≤ (u : ℝ)) N, Nat.findGreatest_le N,
          Nat.findGreatest_spec (P := fun k => c k * n ≤ (u : ℝ)) (Nat.zero_le N)
            (by simpa [hc₀] using hu₀'),
          fun hlt => not_le.mp (Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlt)⟩
      rcases hk₀N.lt_or_eq with hlt | heq
      · have hnext' := hnext hlt
        by_cases h : (c k₀ + η) * n ≤ u
        · refine ⟨k₀ + 1, by omega, hu', abs_lt.mpr ⟨?_, by linarith⟩⟩
          have := hbadu k₀ hlt
          simp only [h, true_and, not_le] at this
          linarith
        · have h' := not_le.mp h
          exact ⟨k₀, by omega, hu', abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      · rw [heq, hcN] at hspec
        refine ⟨N, by omega, hu', ?_⟩
        rw [hcN]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ (((Finset.range (N + 1)).biUnion fun k =>
          (Finset.Ico (0 : ℤ) (x n)).filter fun u : ℤ =>
            |(u : ℝ) - c k * n| < η * n).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range (N + 1), (((Finset.Ico (0 : ℤ) (x n)).filter fun u : ℤ =>
            |(u : ℝ) - c k * n| < η * n).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range (N + 1), (2 * η * n + 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (card_le_of_forall_mem_Icc (A := c k * n - η * n) (B := c k * n + η * n)
            fun u hu => ?_).trans (max_le (by linarith) (by positivity))
          obtain ⟨h₁, h₂⟩ := abs_lt.mp (Finset.mem_filter.mp hu).2
          exact ⟨by linarith, by linarith⟩
      _ = (N + 1) * (2 * η * n + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  -- Combine.
  have hsplit : ∑ k ∈ Finset.range N, g k * (((Finset.Ico (0 : ℤ) (x n)).filter fun u : ℤ =>
      (c k + η) * n ≤ (u : ℝ) ∧ (u : ℝ) ≤ (c (k + 1) - η) * n).card : ℝ) ≤
      n * ∑ k ∈ Finset.range N, g k * (c (k + 1) - c k) + ∑ k ∈ Finset.range N, g k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have := mul_le_mul_of_nonneg_left (hgood k (Finset.mem_range.mp hk))
      (hg k (Finset.mem_range.mp hk))
    linarith
  have hb2 := mul_le_mul_of_nonneg_left hbad hΛ
  have h1 : ∑ k ∈ Finset.range N, g k ≤ η * n * ∑ k ∈ Finset.range N, g k := by nlinarith
  have h2 : Λ * ((N + 1) * (2 * η * n + 1)) ≤ Λ * ((N + 1) * (3 * η * n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hΛ
  have hsum_div : ∑ r ∈ Finset.range K, (∑ ρ ∈ Finset.range R, w ρ r) *
      ((((phaseBin E n r).filter (MemInt (S n))).card : ℝ) / n) =
      (∑ r ∈ Finset.range K, (∑ ρ ∈ Finset.range R, w ρ r) *
        (((phaseBin E n r).filter (MemInt (S n))).card : ℝ)) / n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hsum_div, div_le_iff₀ hn']
  nlinarith

end Erdos361
