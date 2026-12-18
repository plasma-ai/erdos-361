module

public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.Anchors.A5.UnitOne
import Erdos361.UpperBound.General.ConsecutiveTriple
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Rows.Row6.W33Donor
import Erdos361.UpperBound.Rows.Row6.W33Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Row 6 on `[1/8, 17/133]`

The sixfold donor has four possible steps at `s = 37/84` with target `3/28`. Write
`t₂ = s - 2a`, `p = P(t₂) > p₀ = 1/7 - a` (`W33Windows`), and `p' = P(q)` for the donor of
`W33Donor` with span `w` and step `d`.

* `d = 1`: the sixfold block reflected through the target empties the tail `(q, t₂]`, so
  `p' = p > p₀`, and the sevenfold block straddles the target.
* `d = 2`: the sixfold block ends below the target. The fourfold block with a doubled tail
  member empties the tail, and the twofold block leaves a hole in the last window of `s`,
  symmetric about the target less the donor ends. Word omission on `(s, s, y_n)` then gives
  `2 Z_a(s) ≤ a + w - 4 p'`, and the three windows give `P(s) ≤ 3a/4 + w/4 ≤ 3/28`.
* `d = 3`: the sixfold block straddles the target.
* `d = 4`: the reflected sixfold block removes one class modulo `4` from the tail, so
  `p ≤ w/4 + 3 (t₂ - q)/4 ≤ p₀`.

The donor cutoff is `q = (1 + a)/6` on `[1/8, 23/182]` and `q = t₂` on `[23/182, 17/133]`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **A reflected hole in the last window.** Let `x, y ∈ S` with `x > 0` miss the target `n`,
and let the word `(T, T, y)` fit the budget `n + x`. A run `[L, H]` of non-members inside the
last window `(T - x, T]` with `L + H = n - x - y` misses the residues `R(T)` and their
reflections `n - y - R(T)`, which miss `R(T)` by word omission. So
`2 |R(T)| + (H + 1 - L) ≤ x`. -/
theorem two_mul_card_add_le_of_hole {S : AddSubmonoid ℕ} {n x y T L H : ℕ} (hnS : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (hyS : y ∈ S) (hbud : 2 * T + y + 1 ≤ n + x)
    (hLT : T < L + x) (hHT : H ≤ T) (hsym : L + H + x + y = n)
    (hhole : ∀ z, L ≤ z → z ≤ H → z ∉ S) :
    2 * (rowResidues S x T).card + (H + 1 - L) ≤ x := by
  classical
  have : NeZero x := ⟨hx.ne'⟩
  set R := rowResidues S x T
  set ν : ZMod x := (n : ZMod x) - y with hν
  -- A residue of the run in `R` would make the run's point a member.
  have hRK : ∀ z, L ≤ z → z ≤ H → (z : ZMod x) ∉ R := by
    intro z hLz hzH hz
    obtain ⟨m, hm, hmz⟩ := Finset.mem_image.mp hz
    obtain ⟨hmT, hmS⟩ := Finset.mem_filter.mp hm
    obtain ⟨m', hm'W, hm'S, hm'z⟩ := exists_mem_lastWindow hxS hx hmS
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmT))
    have hzW : z ∈ lastWindow x T := mem_lastWindow.mpr ⟨by omega, by omega⟩
    have hm'eq := eq_of_mem_lastWindow hm'W hzW (hm'z.trans hmz)
    exact hhole z hLz hzH (hm'eq ▸ hm'S)
  -- Word omission on `(T, T, y)`.
  have hRR : ∀ r ∈ R, ν - r ∉ R := by
    intro r hr hr'
    have hy : (y : ZMod x) ∈ rowResidues S x y := natCast_mem_rowResidues hyS le_rfl
    have hmiss := wordOmission S n x 3 ![T, T, y] hnS hxS hx (by
      rw [Fin.sum_univ_three]
      exact (show T + T + y + 1 ≤ n + x by omega))
    rw [sumFinset_three] at hmiss
    apply hmiss
    have hn : (n : ZMod x) = r + (ν - r) + y := by
      rw [hν]
      ring
    rw [hn]
    exact Finset.add_mem_add (Finset.add_mem_add hr hr') hy
  -- The run is symmetric about `ν`.
  have hsymK : ∀ z, L ≤ z → z ≤ H → ((L + H - z : ℕ) : ZMod x) = ν - z := by
    intro z hLz hzH
    have h₁ : ((L + H - z + z + x + y : ℕ) : ZMod x) = n := congrArg _ (by omega)
    push_cast [Nat.cast_sub (show z ≤ L + H by omega), ZMod.natCast_self] at h₁ ⊢
    rw [hν]
    linear_combination h₁
  have hdisj₁ : Disjoint R (R.image (ν - ·)) := Finset.disjoint_left.mpr fun r hr hr' => by
    obtain ⟨r', hr'R, hr'eq⟩ := Finset.mem_image.mp hr'
    exact hRR r' hr'R (hr'eq ▸ hr)
  set K := (Finset.Icc L H).image (fun z : ℕ => (z : ZMod x))
  have hdisj₂ : Disjoint (R ∪ R.image (ν - ·)) K := Finset.disjoint_left.mpr fun k hk hkK => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hkK
    obtain ⟨hLz, hzH⟩ := Finset.mem_Icc.mp hz
    rcases Finset.mem_union.mp hk with hk | hk
    · exact hRK z hLz hzH hk
    · obtain ⟨r, hr, hrz⟩ := Finset.mem_image.mp hk
      apply hRK (L + H - z) (by omega) (by omega)
      rw [hsymK z hLz hzH, ← hrz, sub_sub_cancel]
      exact hr
  have hinj : Set.InjOn (fun z : ℕ => (z : ZMod x)) (Finset.Icc L H : Set ℕ) :=
    fun z hz z' hz' h => by
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hz)
      obtain ⟨hz₁', hz₂'⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hz')
      exact eq_of_mem_lastWindow (y := x) (T := T) (mem_lastWindow.mpr ⟨by omega, by omega⟩)
        (mem_lastWindow.mpr ⟨by omega, by omega⟩) h
  have hK : K.card = H + 1 - L := by rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
  have hcard := Finset.card_le_univ ((R ∪ R.image (ν - ·)) ∪ K)
  rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁,
    Finset.card_image_of_injective _ sub_right_injective, ZMod.card, hK] at hcard
  omega

/-- **An avoided class.** If eventually no member of the class `c` modulo `d` lies between
`A n` and `Z n`, with `A n / n → α < u ≤ v < ζ ← Z n / n` and `0 ≤ u`, then
`d (P(v) - P(u)) ≤ (d - 1)(v - u)`. -/
theorem mul_sub_le_of_avoid (hP : IsProfile U S P) {d : ℕ} (hd : 0 < d) {c : ZMod d}
    {A Z : ℕ → ℝ} {α ζ u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hA : Tendsto (fun n => A n / n) U (𝓝 α)) (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hαu : α < u) (hvζ : v < ζ)
    (havoid : ∀ᶠ n in U, ∀ z ∈ S n, (z : ZMod d) = c → A n ≤ z → (z : ℝ) ≤ Z n → False) :
    d * (P v - P u) ≤ (d - 1) * (v - u) := by
  classical
  have hl := hP.le_atTop
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hfloor (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun n : ℕ => (⌊r * n⌋₊ : ℝ) / n) U (𝓝 r) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hr))
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hl
  have hgap : Tendsto (fun n : ℕ => ((⌊v * n⌋₊ : ℝ) - ⌊u * n⌋₊) / n) U (𝓝 (v - u)) :=
    ((hfloor v (hu.trans huv)).sub (hfloor u hu)).congr fun n => (sub_div _ _ _).symm
  have hup := ((hP.tendsto u).add (hgap.const_mul (1 - 1 / (d : ℝ)))).add hzero
  rw [add_zero] at hup
  have hle : P v ≤ P u + (1 - 1 / (d : ℝ)) * (v - u) := by
    refine le_of_tendsto_of_tendsto (hP.tendsto v) hup ?_
    filter_upwards [havoid, hA.eventually (gt_mem_nhds hαu), hZ.eventually (lt_mem_nhds hvζ),
      hl (eventually_gt_atTop 0)] with n hav hAn hZn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn'] at hAn
    rw [lt_div_iff₀ hn'] at hZn
    have huv' : ⌊u * n⌋₊ ≤ ⌊v * n⌋₊ := Nat.floor_le_floor (by nlinarith)
    have hsplit := semigroupPrefixCard_eq_add (S n) huv'
    set I := Finset.Ioc ⌊u * n⌋₊ ⌊v * n⌋₊
    -- In `I` the members avoid the class `c`.
    have hdisj : Disjoint (I.filter (· ∈ S n)) (I.filter fun z : ℕ => (z : ZMod d) = c) :=
      Finset.disjoint_filter.mpr fun z hz hzS hzc => by
        obtain ⟨hz₁, hz₂⟩ := Finset.mem_Ioc.mp hz
        refine hav z hzS hzc ?_ ?_
        · have h₁ := Nat.lt_floor_add_one (u * n)
          have h₂ : (⌊u * n⌋₊ : ℝ) + 1 ≤ z := by exact_mod_cast hz₁
          linarith
        · have h₁ := Nat.floor_le (mul_nonneg (hu.trans huv) hn'.le)
          have h₂ : (z : ℝ) ≤ ⌊v * n⌋₊ := by exact_mod_cast hz₂
          linarith
    have hcard := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (· ∈ S n) I)
      (Finset.filter_subset (fun z : ℕ => (z : ZMod d) = c) I))
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ioc] at hcard
    have hclass := A5.le_card_class hd c ⌊u * n⌋₊ ⌊v * n⌋₊
    have hcard' : ((I.filter (· ∈ S n)).card : ℝ) +
        (I.filter fun z : ℕ => (z : ZMod d) = c).card ≤ (⌊v * n⌋₊ : ℝ) - ⌊u * n⌋₊ := by
      rw [← Nat.cast_sub huv']
      exact_mod_cast hcard
    have hsplit' : (semigroupPrefixCard (S n) ⌊v * n⌋₊ : ℝ) =
        semigroupPrefixCard (S n) ⌊u * n⌋₊ + (I.filter (· ∈ S n)).card := by
      exact_mod_cast hsplit
    have hkey : (semigroupPrefixCard (S n) ⌊v * n⌋₊ : ℝ) ≤ semigroupPrefixCard (S n) ⌊u * n⌋₊ +
        (1 - 1 / (d : ℝ)) * ((⌊v * n⌋₊ : ℝ) - ⌊u * n⌋₊) + 1 := by
      have hdiv : ((⌊v * n⌋₊ : ℝ) - ⌊u * n⌋₊) / d =
          1 / (d : ℝ) * ((⌊v * n⌋₊ : ℝ) - ⌊u * n⌋₊) := by ring
      linarith
    rw [prefixDensity]
    have h := div_le_div_of_nonneg_right hkey hn'.le
    convert h using 1
    rw [prefixDensity]
    ring
  have h := mul_le_mul_of_nonneg_left (show P v - P u ≤ (1 - 1 / (d : ℝ)) * (v - u) by linarith)
    hd'.le
  calc (d : ℝ) * (P v - P u) ≤ d * ((1 - 1 / (d : ℝ)) * (v - u)) := h
    _ = (d - 1) * (v - u) := by
      have hd1 : (d : ℝ) * (1 - 1 / d) = d - 1 := by
        rw [mul_sub, mul_one, mul_one_div_cancel hd'.ne']
      rw [← mul_assoc, hd1]

/-- Scaled sequences whose limits are strictly ordered are eventually ordered. -/
theorem eventually_lt_of_scaled (hl : (U : Filter ℕ) ≤ atTop) {f g : ℕ → ℝ} {c c' : ℝ}
    (hf : Tendsto (fun n => f n / n) U (𝓝 c)) (hg : Tendsto (fun n => g n / n) U (𝓝 c'))
    (h : c < c') : ∀ᶠ n in U, f n < g n := by
  filter_upwards [hf.eventually_lt hg h, hl (eventually_gt_atTop 0)] with n h hn
  exact (div_lt_div_iff_of_pos_right (by exact_mod_cast hn)).mp h

set_option maxHeartbeats 1000000 in
/-- **Row 6 under the donor gates**. On multiples of 420 with `a ∈ [1/8, 17/133]`, a donor
cutoff `q ∈ (a, t₂]` with `6 q ≤ 1 + a` and `2 q ≤ 3 a` that meets the donor inequalities
below gives `P(37/84) ≤ 3/28`. Here `t₂ = 37/84 - 2a`, `p₀ = 1/7 - a` and
`p_m = p₀ - (t₂ - q)`. -/
theorem profile_le_of_donorGates (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 1 / 8 ≤ a) (ha' : a ≤ 17 / 133) {q pm : ℝ}
    (hpm : pm = 1 / 7 - a - (37 / 84 - 2 * a - q)) (hqa : a < q) (hqt : q ≤ 37 / 84 - 2 * a)
    (h6 : 6 * q ≤ 1 + a) (h2q : 2 * q ≤ 3 * a) (_g₁ : 2 * (q - a) ≤ 9 * pm)
    (_g₂ : a ≤ 9 * pm) (_g₃ : q - a ≤ 5 * pm)
    (_g₄ : 6 * a + a / 3 - pm + (37 / 84 - 2 * a) ≤ 1) (_g₄' : 1 ≤ 6 * a + 6 * pm + q)
    (_g₅ : 6 * a + q < 1) (_g₇ : 3 * a + q + 2 * (37 / 84 - 2 * a) < 1)
    (_g₇' : 1 / 2 - 2 * a - q ≤ 4 * (1 / 7 - a) - 3 * (37 / 84 - 2 * a - q))
    (_g₉ : 1 ≤ 6 * a + 18 * pm)
    (_g₁₀ : (q - a) / 4 + 3 * (37 / 84 - 2 * a - q) / 4 ≤ 1 / 7 - a)
    (_g₁₀' : 6 * a + 2 * (q - a) - 8 * pm + (37 / 84 - 2 * a) ≤ 1)
    (_g₁₀'' : 1 ≤ 6 * a + 24 * pm + q) :
    P (37 / 84) ≤ 3 / 28 := by
  classical
  by_contra! hex
  have hl := hP.le_atTop
  have ha0 : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha0
  have hone := tendsto_natCast_div_self hl
  -- The three windows.
  have hV := twoTop_le hP h420 ha ha'
  have hU := topMid_le hP h420 ha ha' hex
  have hm : P (37 / 84) = windowMass P a (37 / 84) + windowMass P a (37 / 84 - a) +
      P (37 / 84 - 2 * a) := by
    simp only [windowMass]
    rw [show (37 / 84 : ℝ) - a - a = 37 / 84 - 2 * a by ring]
    ring
  have hp0 : 1 / 7 - a < P (37 / 84 - 2 * a) := by linarith
  have hLip := profile_sub_le hP.toIsProfile hqt
  have hpm' : pm < P q := by
    rw [hpm]
    linarith
  -- The donor.
  obtain ⟨y, γ, b, d, ρ, hd1, hd4, hab, hbq, hdp, hdw, hbLim, hγ, hmem, hfill⟩ :=
    sixfoldDonor hP h420 ha0 hqa h6 h2q (by linarith) (by linarith) (by linarith)
  have hblock (h : ℕ) (hh : 2 ≤ h) :
      Tendsto (fun n => ((h * leastPositive (S n) + d * γ n : ℕ) : ℝ) / n) U
        (𝓝 (h * a + (2 * (b - a) - 2 * d * P q))) ∧
      Tendsto (fun n => (((h * y n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ)) / n) U
        (𝓝 (h * b - (2 * (b - a) - 2 * d * P q))) ∧
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ →
        ((h * leastPositive (S n) + d * γ n : ℕ) : ℝ) ≤ z →
        (z : ℝ) ≤ ((h * y n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ) → z ∈ S n := by
    refine ⟨((hP.scale.const_mul (h : ℝ)).add hγ).congr fun n => ?_,
      ((hbLim.const_mul (h : ℝ)).sub hγ).congr fun n => ?_, ?_⟩
    · push_cast
      ring
    · push_cast
      ring
    · filter_upwards [hfill h hh] with n hn z hz hA hZ
      refine hn z hz (by exact_mod_cast hA) ?_
      have : ((z + d * γ n : ℕ) : ℝ) ≤ ((h * y n : ℕ) : ℝ) := by
        push_cast at hZ ⊢
        linarith
      exact_mod_cast this
  have hhit (h : ℕ) (hh : 2 ≤ h) (hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = h * ρ)
      (hlo : h * a + (2 * (b - a) - 2 * d * P q) < 1)
      (hhi : 1 < h * b - (2 * (b - a) - 2 * d * P q)) : False := by
    obtain ⟨hA, hZ, hf⟩ := hblock h hh
    rcases one_le_or_le_one_of_block hP hres hA hZ hf with h' | h' <;> linarith
  -- A tail member `z` with `n - z` in the block would put the target in `S`.
  have havoid (h : ℕ) (hh : 2 ≤ h) (c : ZMod d)
      (hc : ∀ᶠ n : ℕ in U, (n : ZMod d) - c = h * ρ) :
      ∀ᶠ n in U, ∀ z ∈ S n, (z : ZMod d) = c →
        (n : ℝ) - (((h * y n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ)) ≤ z →
        (z : ℝ) ≤ n - ((h * leastPositive (S n) + d * γ n : ℕ) : ℝ) → False := by
    filter_upwards [(hblock h hh).2.2, hc, hP.omits] with n hn hcn hnS z hz hzc hlo hhi
    have hzn : z ≤ n := by
      have h₀ := Nat.cast_nonneg (α := ℝ) (h * leastPositive (S n) + d * γ n)
      have : (z : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hmem := hn (n - z) (by rw [Nat.cast_sub hzn, hzc]; exact hcn)
      (by rw [Nat.cast_sub hzn]; linarith) (by rw [Nat.cast_sub hzn]; linarith)
    have hsum := (S n).add_mem hz hmem
    rw [Nat.add_sub_of_le hzn] at hsum
    exact hnS hsum
  have hrefl (h : ℕ) (hh : 2 ≤ h) :
      Tendsto (fun n : ℕ => ((n : ℝ) - (((h * y n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ))) / n) U
        (𝓝 (1 - (h * b - (2 * (b - a) - 2 * d * P q)))) ∧
      Tendsto (fun n : ℕ => ((n : ℝ) - ((h * leastPositive (S n) + d * γ n : ℕ) : ℝ)) / n) U
        (𝓝 (1 - (h * a + (2 * (b - a) - 2 * d * P q)))) :=
    ⟨(hone.sub (hblock h hh).2.1).congr fun n => (sub_div _ _ _).symm,
      (hone.sub (hblock h hh).1).congr fun n => (sub_div _ _ _).symm⟩
  have hzero (k : ℕ) (hk : k ∣ 420) : ∀ᶠ n : ℕ in U, (n : ZMod k) = 0 :=
    h420.mono fun n hn => (ZMod.natCast_eq_zero_iff n k).mpr (hk.trans hn)
  have hPmono := profile_monotone hP.toIsProfile
  interval_cases d
  · -- Type `(1, 1)`: the tail is empty and the sevenfold block straddles the target.
    push_cast at hdp hdw
    have hres (c : ZMod 1) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = c :=
      Eventually.of_forall fun _ => Subsingleton.elim _ _
    have htail := mul_sub_le_of_avoid hP.toIsProfile (d := 1) one_pos (c := 0)
      (u := q) (v := 37 / 84 - 2 * a) (by linarith) hqt (hrefl 6 (by norm_num)).1
      (hrefl 6 (by norm_num)).2 (by push_cast; linarith) (by push_cast; linarith)
      (havoid 6 (by norm_num) 0 (Eventually.of_forall fun _ => Subsingleton.elim _ _))
    push_cast at htail
    exact hhit 7 (by norm_num) (hres _) (by push_cast; linarith) (by push_cast; linarith)
  · -- Type `(2, 1)`.
    push_cast at hdp hdw
    have hn2 := hzero 2 (by norm_num)
    have h2ρ (k : ℕ) (hk : 2 ∣ k) : (k : ZMod 2) * ρ = 0 := by
      rw [(ZMod.natCast_eq_zero_iff k 2).mpr hk, zero_mul]
    -- The sixfold block ends below the target.
    have hU6 : 6 * a + 4 * (b - a) + 4 * P q ≤ 1 := by
      obtain ⟨hA, hZ, hf⟩ := hblock 6 (by norm_num)
      rcases one_le_or_le_one_of_block hP (c := ((6 : ℕ) : ZMod 2) * ρ)
        (hn2.mono fun n hn => by rw [hn, h2ρ 6 (by norm_num)]) hA hZ hf with h | h <;>
        push_cast at h <;> linarith
    -- The fourfold block with a doubled tail member empties the tail.
    obtain ⟨hA4, hZ4, hf4⟩ := hblock 4 (by norm_num)
    have hav : ∀ᶠ n in U, ∀ z ∈ S n, (z : ZMod 1) = 0 →
        ((n : ℝ) - (((4 * y n : ℕ) : ℝ) - ((2 * γ n : ℕ) : ℝ))) / 2 ≤ z →
        (z : ℝ) ≤ ((n : ℝ) - ((4 * leastPositive (S n) + 2 * γ n : ℕ) : ℝ)) / 2 → False := by
      filter_upwards [hf4, hn2, hP.omits] with n hn hn2' hnS z hz _ hlo hhi
      push_cast at hlo hhi
      have hzn : 2 * z ≤ n := by
        have h₀ := Nat.cast_nonneg (α := ℝ) (leastPositive (S n))
        have h₁ := Nat.cast_nonneg (α := ℝ) (γ n)
        have : ((2 * z : ℕ) : ℝ) ≤ n := by
          push_cast
          linarith
        exact_mod_cast this
      have hmem := hn (n - 2 * z) (by
          rw [Nat.cast_sub hzn, hn2', h2ρ 4 (by norm_num),
            (ZMod.natCast_eq_zero_iff (2 * z) 2).mpr (dvd_mul_right 2 z), sub_zero])
        (by rw [Nat.cast_sub hzn]; push_cast; linarith)
        (by rw [Nat.cast_sub hzn]; push_cast; linarith)
      have hsum := (S n).add_mem ((S n).add_mem hz hz) hmem
      rw [show z + z + (n - 2 * z) = n by omega] at hsum
      exact hnS hsum
    obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, lo = (1 - (4 * b - (2 * (b - a) - 2 * 2 * P q))) / 2 := ⟨_, rfl⟩
    obtain ⟨hi, hhi⟩ : ∃ hi : ℝ, hi = (1 - (4 * a + (2 * (b - a) - 2 * 2 * P q))) / 2 := ⟨_, rfl⟩
    have hA' : Tendsto (fun n : ℕ => (((n : ℝ) - (((4 * y n : ℕ) : ℝ) - ((2 * γ n : ℕ) : ℝ))) / 2) /
        n) U (𝓝 lo) := by
      have h4 := ((hrefl 4 (by norm_num)).1.div_const 2).congr
        (f₂ := fun n : ℕ => (((n : ℝ) - (((4 * y n : ℕ) : ℝ) - ((2 * γ n : ℕ) : ℝ))) / 2) / n)
        fun n => by ring
      convert h4 using 2
    have hZ' : Tendsto (fun n : ℕ => (((n : ℝ) - ((4 * leastPositive (S n) + 2 * γ n : ℕ) : ℝ)) /
        2) / n) U (𝓝 hi) := by
      have h4 := ((hrefl 4 (by norm_num)).2.div_const 2).congr
        (f₂ := fun n : ℕ => (((n : ℝ) - ((4 * leastPositive (S n) + 2 * γ n : ℕ) : ℝ)) / 2) / n)
        fun n => by ring
      convert h4 using 2
    have hlo0 : 0 ≤ lo := by linarith
    have hlohi : lo < hi := by linarith
    have ht₂ : 37 / 84 - 2 * a < hi := by linarith
    have hflat : ∀ z w : ℝ, lo < z → z < hi → lo < w → w < hi → P z = P w := by
      intro z w hz₁ hz₂ hw₁ hw₂
      rcases le_total z w with hzw | hzw
      · have h := mul_sub_le_of_avoid hP.toIsProfile one_pos (c := (0 : ZMod 1)) (u := z)
          (v := w) (by linarith) hzw hA' hZ' hz₁ hw₂ hav
        simp only [Nat.cast_one, one_mul, sub_self, zero_mul] at h
        linarith [hPmono hzw]
      · have h := mul_sub_le_of_avoid hP.toIsProfile one_pos (c := (0 : ZMod 1)) (u := w)
          (v := z) (by linarith) hzw hA' hZ' hw₁ hz₂ hav
        simp only [Nat.cast_one, one_mul, sub_self, zero_mul] at h
        linarith [hPmono hzw]
    have hPt₂ : P (37 / 84 - 2 * a) ≤ P lo := by
      rcases le_total lo (37 / 84 - 2 * a) with h | h
      · have h' := A5.profile_le_of_flat hP.toIsProfile hlohi hflat h
        rw [max_eq_left (by linarith)] at h'
        linarith
      · exact hPmono h
    have hτ : P (37 / 84 - 2 * a) ≤ P q := by
      rcases le_total lo q with h | h
      · linarith [hPmono h]
      · linarith [profile_sub_le hP.toIsProfile h]
    -- The twofold block leaves a hole in the last window of `s`.
    push_cast at hγ
    have hf2 := hfill 2 (by norm_num)
    have hzero' : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hl
    have hF : Tendsto (fun n : ℕ => (⌊(37 / 84 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (37 / 84)) :=
      tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
    have hR := projectedPrefixLimit U S P _ a hP.toIsProfile hx
      (fun n => ⌊(37 / 84 : ℝ) * n⌋₊) (37 / 84) hF
    have e₁ := eventually_lt_of_scaled hl hP.scale hF (by linarith)
    have e₂ := eventually_lt_of_scaled hl
      (f := fun n => 2 * (⌊(37 / 84 : ℝ) * n⌋₊ : ℝ) + 2 * y n)
      (g := fun n => (n : ℝ) + 2 * γ n + 2 * leastPositive (S n))
      (((hF.const_mul 2).add (hbLim.const_mul 2)).congr fun n => by ring)
      (((hone.add hγ).add (hP.scale.const_mul 2)).congr fun n => by ring) (by linarith)
    have e₃ := eventually_lt_of_scaled hl
      (f := fun n => 2 * (leastPositive (S n) : ℝ) + 2 * γ n) (g := fun n => (n : ℝ))
      (((hP.scale.const_mul 2).add hγ).congr fun n => by ring) hone (by linarith)
    have e₄ := eventually_lt_of_scaled hl (f := fun n => (n : ℝ))
      (g := fun n => 2 * (⌊(37 / 84 : ℝ) * n⌋₊ : ℝ) + 2 * leastPositive (S n) + 2 * γ n) hone
      ((((hF.const_mul 2).add (hP.scale.const_mul 2)).add hγ).congr fun n => by ring)
      (by linarith)
    have e₅ := eventually_lt_of_scaled hl
      (f := fun n => 2 * (⌊(37 / 84 : ℝ) * n⌋₊ : ℝ) + y n + 1)
      (g := fun n => (n : ℝ) + leastPositive (S n))
      ((((hF.const_mul 2).add hbLim).add hzero').congr fun n => by ring)
      ((hone.add hP.scale).congr fun n => by ring) (by linarith)
    have hhole : ∀ᶠ n in U, 2 * ((rowResidues (S n) (leastPositive (S n))
        ⌊(37 / 84 : ℝ) * n⌋₊).card : ℝ) + y n ≤ 2 * leastPositive (S n) + 2 * γ n := by
      filter_upwards [e₁, e₂, e₃, e₄, e₅, hf2, hmem, hx.mem, hP.omits, h420,
        hP.scale.eventually (lt_mem_nhds ha0)] with n h₁ h₂ h₃ h₄ h₅ hfn hmn hxS hnS h4 hxn
      have h₁' : leastPositive (S n) < ⌊(37 / 84 : ℝ) * n⌋₊ := by exact_mod_cast h₁
      have h₂' : 2 * ⌊(37 / 84 : ℝ) * n⌋₊ + 2 * y n < n + 2 * γ n + 2 * leastPositive (S n) := by
        exact_mod_cast h₂
      have h₃' : 2 * leastPositive (S n) + 2 * γ n < n := by exact_mod_cast h₃
      have h₄' : n < 2 * ⌊(37 / 84 : ℝ) * n⌋₊ + 2 * leastPositive (S n) + 2 * γ n := by
        exact_mod_cast h₄
      have h₅' : 2 * ⌊(37 / 84 : ℝ) * n⌋₊ + y n + 1 < n + leastPositive (S n) := by
        exact_mod_cast h₅
      have hev : 2 ∣ n := (by norm_num : 2 ∣ 420).trans h4
      have hx0 : 0 < leastPositive (S n) := by
        rcases Nat.eq_zero_or_pos (leastPositive (S n)) with h | h
        · rw [h, Nat.cast_zero, zero_div] at hxn
          exact absurd hxn (lt_irrefl 0)
        · exact h
      have hgap : ∀ z, n / 2 + γ n - y n ≤ z → z ≤ n / 2 - leastPositive (S n) - γ n →
          z ∉ S n := by
        intro z hLz hzH hzS
        have h2z : 2 * z ≤ n := by omega
        have hmem2 := hfn (n - 2 * z) (by
            rw [Nat.cast_sub h2z, (ZMod.natCast_eq_zero_iff n 2).mpr hev, h2ρ 2 (by norm_num),
              (ZMod.natCast_eq_zero_iff (2 * z) 2).mpr (dvd_mul_right 2 z), sub_zero])
          (by omega) (by omega)
        have hsum := (S n).add_mem ((S n).add_mem hzS hzS) hmem2
        rw [show z + z + (n - 2 * z) = n by omega] at hsum
        exact hnS hsum
      have key := two_mul_card_add_le_of_hole (T := ⌊(37 / 84 : ℝ) * n⌋₊)
        (L := n / 2 + γ n - y n) (H := n / 2 - leastPositive (S n) - γ n) hnS hxS hx0 hmn.1
        (by omega) (by omega) (by omega) (by omega) hgap
      have : 2 * (rowResidues (S n) (leastPositive (S n)) ⌊(37 / 84 : ℝ) * n⌋₊).card + y n ≤
          2 * leastPositive (S n) + 2 * γ n := by omega
      exact_mod_cast this
    have hf : Tendsto (fun n => (2 * ((rowResidues (S n) (leastPositive (S n))
        ⌊(37 / 84 : ℝ) * n⌋₊).card : ℝ) + y n) / n) U
        (𝓝 (2 * windowMass P a (37 / 84) + b)) :=
      ((hR.const_mul 2).add hbLim).congr fun n => by ring
    have hg : Tendsto (fun n => (2 * (leastPositive (S n) : ℝ) + 2 * γ n) / n) U
        (𝓝 (2 * a + (2 * (b - a) - 2 * 2 * P q))) :=
      ((hP.scale.const_mul 2).add hγ).congr fun n => by ring
    have hz₀ := le_of_tendsto_of_tendsto hf hg
      (hhole.mono fun n hn => div_le_div_of_nonneg_right hn (Nat.cast_nonneg n))
    linarith
  · -- Type `(3, 1)`: the sixfold block straddles the target.
    push_cast at hdp hdw
    exact hhit 6 (by norm_num) ((hzero 3 (by norm_num)).mono fun n hn => by
      rw [hn, show ((6 : ℕ) : ZMod 3) = 0 by decide, zero_mul]) (by push_cast; linarith)
      (by push_cast; linarith)
  · -- Type `(4, 1)`: the tail misses one class modulo `4`.
    push_cast at hdp hdw
    have htail := mul_sub_le_of_avoid hP.toIsProfile (d := 4) (by norm_num)
      (c := -(((6 : ℕ) : ZMod 4) * ρ)) (u := q) (v := 37 / 84 - 2 * a) (by linarith) hqt
      (hrefl 6 (by norm_num)).1 (hrefl 6 (by norm_num)).2 (by push_cast; linarith)
      (by push_cast; linarith) (havoid 6 (by norm_num) _ ((hzero 4 (by norm_num)).mono
        fun n hn => by rw [hn, zero_sub, neg_neg]))
    push_cast at htail
    linarith

/-- **Row 6 on `[1/8, 23/182]`**, with the donor cutoff `q = (1 + a)/6`. -/
theorem profile_le_lowCell (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 1 / 8 ≤ a) (ha' : a ≤ 23 / 182) : P (37 / 84) ≤ 3 / 28 :=
  profile_le_of_donorGates hP h420 ha (by linarith) (q := (1 + a) / 6) rfl (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

/-- **Row 6 on `[23/182, 17/133]`**, with the donor cutoff `q = 37/84 - 2a`. -/
theorem profile_le_highCell (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 23 / 182 ≤ a) (ha' : a ≤ 17 / 133) : P (37 / 84) ≤ 3 / 28 :=
  profile_le_of_donorGates hP h420 (by linarith) ha' (q := 37 / 84 - 2 * a) rfl (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

/-- **Row 6 on `[1/8, 17/133]`.** On multiples of 420, `P(37/84) ≤ 3/28`. -/
theorem profile_le_w33 (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 1 / 8 ≤ a) (ha' : a ≤ 17 / 133) : P (37 / 84) ≤ 3 / 28 := by
  rcases le_total a (23 / 182) with h | h
  · exact profile_le_lowCell hP h420 ha h
  · exact profile_le_highCell hP h420 h ha'

/-- **Row 6 on `[1/8, 17/133]`** as a prefix bound on multiples of `4620`. -/
theorem range_w33 : ScaledPrefixBound 4620 (37 / 84) (3 / 28) (1 / 8) (17 / 133) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha ha' hex
  have h := profile_le_w33 hP (hS.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn.1) ha ha'
  linarith

end Erdos361.Row6
