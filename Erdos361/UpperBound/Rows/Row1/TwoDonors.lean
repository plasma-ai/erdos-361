module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.Row1TwoDonors.Cover
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row1.LargeMinima
import Erdos361.UpperBound.Rows.Row1.QuarterCap
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 1, range 9: two donors from `1/10` to `4/35`

Put `s = 79/280`,
`B = 1/20` and `g = 4 (s - a - B)/3`, and suppose `P(s) > B` at a scale `a ∈ [1/10, 4/35]` on
multiples of 420.

- **First donor.** The quarter cap of the period `x` (`prefix_le_of_quarter_excess`, with
  `(5/17)(s - 2a) + 2a/11 < B`) gives `Z_a(s) ≤ s - 1/4`, so the donor `S ∩ [1, (s - a) n]` has
  mass `μ > 1/56`. Its top has scale `b < g` (`period_lt`), and its span `v = b - a` is at most
  `s - 2a < 5/56`, so its Lev type `(d, k)` has `d k ≤ 4`.
- **One donor.** Types `(1, 2)`, `(2, 1)`, `(2, 2)`, `(3, 1)` and `(4, 1)` give a block of
  `7 + 1`, `6 + 2`, `4 + 4`, `2 + 7` and `3 + 5` summands (copies of the donor and of `x`)
  whose Lev interval straddles the target, and type `(1, 3)` gives `6 + 2` when
  `v + 3a ≤ 11/30`. Type `(1, 1)` gives seven copies whose Lev interval is longer than `x`,
  and padding by `x` reaches the target.
- **Second donor.** For types `(1, 3)` and `(1, 4)` with `v + 3a ≥ 11/30` the donor top is an
  actual period of scale `b ≥ 9/70`, whose quarter cap gives the donor `S ∩ [1, (s - b) n]` mass
  `μ' > B - b/4`. Its span `w ≤ s - 2a - v < 2 μ'`, so its Lev type is `(1, 1)`, and the
  generated cover `Row1TwoDonors.secondDonor_cover` gives a block of both donors, their tops
  and `x` whose Lev interval straddles the target.

Every gate is strict. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row1

open Shared

/-- **Row 1, range 9.** On multiples of 420, scales in `[1/10, 4/35]` give
`P(79/280) ≤ 1/20`. -/
theorem scaled_twoDonors : ScaledPrefixBound 420 (79 / 280) (1 / 20) (1 / 10) (4 / 35) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hex => ?_
  classical
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have hxpos : ∀ᶠ n in U, 0 < leastPositive (S n) := hS.mono fun _ h => h.2
  have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have ha0 : 0 < a := by linarith
  -- The quarter cap of the period `x` gives `Z_a(s) ≤ s - 1/4`.
  have hx₁ := leastPositive_actualPeriod hP ha0
  have hcap₁ : windowMass P a ((1 + a) / 4) ≤ a / 4 := by
    by_contra! hgt
    have h := (prefix_le_of_quarter_excess hP h420 hx₁ le_rfl (by linarith) (by linarith)
      (by linarith) hgt).2
    rw [max_eq_right (show (0 : ℝ) ≤ 79 / 280 - 2 * a by linarith)] at h
    linarith
  obtain ⟨-, hlip₁, -⟩ := windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile hx₁
  have htop₁ := hlip₁ _ _ (show (1 + a) / 4 ≤ 79 / 280 by linarith)
  unfold windowMass at htop₁ hcap₁
  -- The first donor and its top, of scale `b < g`.
  set c := 79 / 280 - a with hc
  have hμ : 1 / 56 < P c := by linarith
  obtain ⟨y, b, hab, hbc, -, hbLim, hwLim, hblock⟩ := exists_prefixTop hP (by linarith)
    (show 0 < P c by linarith)
  let E (n : ℕ) := ⌊c * n⌋₊
  let X (n : ℕ) := prefixMembers (S n) (E n)
  let x (n : ℕ) := leastPositive (S n)
  have hyS : ∀ᶠ n in U, y n ∈ S n := hblock.mono fun n h => (mem_prefixMembers.mp h.2.1).2
  have hy₁ : IsActualPeriod U S y b := ⟨hyS, hbLim, by linarith⟩
  have hg := period_lt hP h420 hex (by linarith) hy₁ (by linarith)
  -- The Lev block of the first donor has `d k ≤ 4`.
  obtain ⟨d, k, ρ, hd, hk, -, -, hev, hwLo, hwHi, hnsmul, hends⟩ :=
    levLimitingBlock U X x y (P c) a (b - a) hP.le_atTop hblock (hP.tendsto c) (by linarith)
      hP.scale hwLim
  have hdk : d * k ≤ 4 := by
    by_contra! h
    have h' : (5 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ P c by linarith)]
  have hd4 : d ≤ 4 := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk4 : k ≤ 4 := (Nat.le_mul_of_pos_left k hd).trans hdk
  -- `h` copies of the donor and `p` copies of `x` whose Lev interval straddles `1` hit the target.
  have hhit (h p : ℕ) (hh : 2 * k ≤ h) (hρ : ∀ᶠ n : ℕ in U, (n : ZMod d) = (h + p : ℕ) * ρ)
      (hlo : ((h + p : ℕ) : ℝ) * a + 2 * k * (b - a) - k * (k + 1) * d * P c < 1)
      (hhi : 1 < ((h + p : ℕ) : ℝ) * a + (h - 2 * k) * (b - a) + k * (k + 1) * d * P c) :
      False := by
    let Γ (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
    have hshift := hP.scale.const_mul (p : ℝ)
    have hLo := ((hends h).1.add hshift).eventually (gt_mem_nhds (show
      (h : ℝ) * a + 2 * k * (b - a) - k * (k + 1) * d * P c + p * a < 1 by
        push_cast at hlo; linarith))
    have hHi := ((hends h).2.add hshift).eventually (lt_mem_nhds (show
      1 < (h : ℝ) * a + (h - 2 * k) * (b - a) + k * (k + 1) * d * P c + p * a by
        push_cast at hhi; linarith))
    obtain ⟨n, ⟨⟨⟨⟨⟨⟨hn, hnS⟩, hnr⟩, hnx⟩, hnb⟩, hnlower⟩, hnupper⟩⟩ :=
      ((((((hpos.and hP.omits).and hρ).and hev).and (hnsmul h hh)).and hLo).and hHi).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : ((h * x n + Γ n : ℕ) : ℝ) / n + p * ((x n : ℝ) / n) < 1 := hnlower
    have hZ : 1 < ((h * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n + p * ((x n : ℝ) / n) := hnupper
    simp only [mul_div_assoc', ← add_div, div_sub_div_same] at hL hZ
    rw [div_lt_iff₀ hn', one_mul] at hL
    rw [lt_div_iff₀ hn', one_mul] at hZ
    have hL' : h * x n + Γ n + p * x n < n := by exact_mod_cast hL
    have hZ' : n + Γ n < h * y n + p * x n := by
      have : ((n + Γ n : ℕ) : ℝ) < ((h * y n + p * x n : ℕ) : ℝ) := by
        push_cast at hZ ⊢
        linarith
      exact_mod_cast this
    have hz := hnb (n - p * x n)
      (by rw [Nat.cast_sub (by omega), Nat.cast_mul, hnr, hnx.2.2]; push_cast; ring)
      (show h * x n + Γ n ≤ n - p * x n by omega) (show n - p * x n + Γ n ≤ h * y n by omega)
    have hpx : p * x n ∈ S n := by
      simpa only [smul_eq_mul] using (S n).nsmul_mem (leastPositive_mem (S n)) p
    have hsum := (S n).add_mem
      (Anchors.mem_of_mem_nsmul (fun w hw => (mem_prefixMembers.mp hw).2) hz) hpx
    rw [Nat.sub_add_cancel (by omega)] at hsum
    exact hnS hsum
  -- For `d = 1`, a Lev interval starting below the target and longer than `x` reaches it by
  -- padding with `x`.
  have hpad (h : ℕ) (hh : 2 * k ≤ h) (hd1 : d = 1)
      (hlo : (h : ℝ) * a + 2 * k * (b - a) - k * (k + 1) * d * P c < 1)
      (hlong : (h : ℝ) * a + 2 * k * (b - a) - k * (k + 1) * d * P c + a <
        h * a + (h - 2 * k) * (b - a) + k * (k + 1) * d * P c) :
      False := by
    subst hd1
    let Γ (n : ℕ) := 1 * levEndpoint ((y n - x n) / 1) (X n).card
    have hLo := (hends h).1.eventually (gt_mem_nhds hlo)
    have hlen := (((hends h).2.sub (hends h).1).sub hP.scale).eventually (lt_mem_nhds
      (show (0 : ℝ) < h * a + (h - 2 * k) * (b - a) + k * (k + 1) * (1 : ℕ) * P c -
        (h * a + 2 * k * (b - a) - k * (k + 1) * (1 : ℕ) * P c) - a by linarith))
    obtain ⟨n, ⟨⟨⟨⟨⟨hn, hnS⟩, hxn⟩, hnr⟩, hnlower⟩, hnlen⟩⟩ :=
      ((((hpos.and hP.omits).and hxpos).and (hnsmul h hh)).and hLo).and hlen |>.exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : ((h * x n + Γ n : ℕ) : ℝ) / n < 1 := hnlower
    have hW : 0 < ((h * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n - ((h * x n + Γ n : ℕ) : ℝ) / n -
        (x n : ℝ) / n := hnlen
    rw [div_lt_iff₀ hn', one_mul] at hL
    rw [← sub_div, ← sub_div, ← sub_div, lt_div_iff₀ hn', zero_mul] at hW
    have hL' : h * x n + Γ n ≤ n := by exact_mod_cast hL.le
    have hW' : h * x n + Γ n + x n + Γ n < h * y n := by
      have : ((h * x n + Γ n + x n + Γ n : ℕ) : ℝ) < ((h * y n : ℕ) : ℝ) := by
        push_cast at hW ⊢
        linarith
      exact_mod_cast this
    exact hnS (mem_of_long_run (x := x n) (lo := h * x n + Γ n) (hi := h * y n - Γ n)
      (leastPositive_mem (S n)) hxn
      (fun z hz₁ hz₂ => Anchors.mem_of_mem_nsmul (fun w hw => (mem_prefixMembers.mp hw).2)
        (hnr z (Subsingleton.elim _ _) hz₁ (show z + Γ n ≤ h * y n by omega))) hL'
      (by omega))
  -- The second donor, for spans with `v + 3a ≥ 11/30`.
  have hsecond (hcase : 11 / 30 ≤ b - a + 3 * a) (hv : 3 / 56 < b - a) : False := by
    -- The quarter cap of the period `y` gives `Z_b(s) ≤ b/4`.
    have hcap₂ : windowMass P b ((1 + b) / 4) ≤ b / 4 := by
      by_contra! hgt
      have h := (prefix_le_of_quarter_excess hP h420 hy₁ hab (by linarith) (by linarith)
        (by linarith) hgt).2
      rcases le_total (79 / 280 - 2 * b) 0 with h' | h'
      · rw [max_eq_left h'] at h
        linarith
      · rw [max_eq_right h'] at h
        linarith
    obtain ⟨hmono₂, -, -⟩ := windowMassBounds (U : Filter ℕ) S P y b hP.toIsProfile hy₁
    have htop₂ := hmono₂ (show 79 / 280 ≤ (1 + b) / 4 by linarith)
    unfold windowMass at htop₂ hcap₂
    set c' := 79 / 280 - b with hc'
    have hμ' : 1 / 20 - b / 4 < P c' := by linarith
    obtain ⟨y', b', hab', hbc', -, hbLim', hwLim', hblock'⟩ := exists_prefixTop hP (by linarith)
      (show 0 < P c' by linarith)
    let X' (n : ℕ) := prefixMembers (S n) ⌊c' * n⌋₊
    have hy'S : ∀ᶠ n in U, y' n ∈ S n := hblock'.mono fun n h => (mem_prefixMembers.mp h.2.1).2
    obtain ⟨d', k', ρ', hd', hk', -, -, -, hwLo', -, hnsmul', hends'⟩ :=
      levLimitingBlock U X' x y' (P c') a (b' - a) hP.le_atTop hblock' (hP.tendsto c')
        (by linarith) hP.scale hwLim'
    -- Its Lev type is `(1, 1)`.
    have hdk' : d' * k' = 1 := by
      by_contra! h
      have h2 : (2 : ℝ) ≤ (d' : ℝ) * k' := by
        have := Nat.mul_le_mul hd' hk'
        exact_mod_cast (show 2 ≤ d' * k' by omega)
      nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ P c' by linarith)]
    obtain rfl : d' = 1 := by
      have := Nat.le_mul_of_pos_right d' hk'
      omega
    obtain rfl : k' = 1 := by
      have := Nat.le_mul_of_pos_left k' hd'
      omega
    norm_num at hwLo'
    obtain ⟨h, p, f, j, hh, hlo, hhi⟩ := Erdos361.Certificates.Row1TwoDonors.secondDonor_cover
      (v := b - a) (w := b' - a) (m := P c') haLo haHi hv (by linarith) (by linarith) hcase
      (by linarith) hwLo' (by linarith)
    let Γ (n : ℕ) := 1 * levEndpoint ((y' n - x n) / 1) (X' n).card
    have hsh := ((hP.scale.const_mul (p : ℝ)).add (hbLim.const_mul (f : ℝ))).add
      (hbLim'.const_mul (j : ℝ))
    have hLo := ((hends' h).1.add hsh).eventually (gt_mem_nhds (show
      (h : ℝ) * a + 2 * ((1 : ℕ) : ℝ) * (b' - a) -
        ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * ((1 : ℕ) : ℝ) * P c' + (p * a + f * b + j * b') < 1
        by push_cast; linarith))
    have hHi := ((hends' h).2.add hsh).eventually (lt_mem_nhds (show
      1 < (h : ℝ) * a + (h - 2 * ((1 : ℕ) : ℝ)) * (b' - a) +
        ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1) * ((1 : ℕ) : ℝ) * P c' + (p * a + f * b + j * b')
        by push_cast; linarith))
    obtain ⟨n, ⟨⟨⟨⟨⟨⟨hn, hnS⟩, hny⟩, hny'⟩, hnb⟩, hnlower⟩, hnupper⟩⟩ :=
      ((((((hpos.and hP.omits).and hyS).and hy'S).and (hnsmul' h (by omega))).and hLo).and
        hHi).exists
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hL : ((h * x n + Γ n : ℕ) : ℝ) / n +
        (p * ((x n : ℝ) / n) + f * ((y n : ℝ) / n) + j * ((y' n : ℝ) / n)) < 1 := hnlower
    have hZ : 1 < ((h * y' n : ℕ) : ℝ) / n - (Γ n : ℝ) / n +
        (p * ((x n : ℝ) / n) + f * ((y n : ℝ) / n) + j * ((y' n : ℝ) / n)) := hnupper
    simp only [mul_div_assoc', ← add_div, div_sub_div_same] at hL hZ
    rw [div_lt_iff₀ hn', one_mul] at hL
    rw [lt_div_iff₀ hn', one_mul] at hZ
    have hL' : h * x n + Γ n + (p * x n + f * y n + j * y' n) < n := by exact_mod_cast hL
    have hZ' : n + Γ n < h * y' n + (p * x n + f * y n + j * y' n) := by
      have : ((n + Γ n : ℕ) : ℝ) < ((h * y' n + (p * x n + f * y n + j * y' n) : ℕ) : ℝ) := by
        push_cast at hZ ⊢
        linarith
      exact_mod_cast this
    have hz := hnb (n - (p * x n + f * y n + j * y' n)) (Subsingleton.elim _ _)
      (show h * x n + Γ n ≤ n - (p * x n + f * y n + j * y' n) by omega)
      (show n - (p * x n + f * y n + j * y' n) + Γ n ≤ h * y' n by omega)
    have hshS : p * x n + f * y n + j * y' n ∈ S n := (S n).add_mem ((S n).add_mem
      (by simpa only [smul_eq_mul] using (S n).nsmul_mem (leastPositive_mem (S n)) p)
      (by simpa only [smul_eq_mul] using (S n).nsmul_mem hny f))
      (by simpa only [smul_eq_mul] using (S n).nsmul_mem hny' j)
    have hsum := (S n).add_mem
      (Anchors.mem_of_mem_nsmul (fun w hw => (mem_prefixMembers.mp hw).2) hz) hshS
    rw [Nat.sub_add_cancel (by omega)] at hsum
    exact hnS hsum
  -- The residue of the target for a block of `t` summands with `d ∣ t`.
  have hρ (t : ℕ) (hdt : (t : ZMod d) = 0) (hd420 : d ∣ 420) :
      ∀ᶠ n : ℕ in U, (n : ZMod d) = (t : ZMod d) * ρ := by
    filter_upwards [h420] with n hn
    rw [hdt, zero_mul, ZMod.natCast_eq_zero_iff]
    exact hd420.trans hn
  interval_cases d <;> interval_cases k <;> norm_num at hwLo hwHi hdk
  · -- Type `(1, 1)`: seven copies, padded by `x`.
    exact hpad 7 (by norm_num) rfl (by norm_num; linarith) (by norm_num; linarith)
  · -- Type `(1, 2)`: seven copies and one `x`.
    exact hhit 7 1 (by norm_num) (hρ _ (Subsingleton.elim _ _) (one_dvd _))
      (by norm_num; linarith) (by norm_num; linarith)
  · -- Type `(1, 3)`: six copies and two `x`, or the second donor.
    rcases le_total (b - a + 3 * a) (11 / 30) with hA | hB
    · exact hhit 6 2 (by norm_num) (hρ _ (Subsingleton.elim _ _) (one_dvd _))
        (by norm_num; linarith) (by norm_num; linarith)
    · exact hsecond hB (by linarith)
  · -- Type `(1, 4)`: the second donor.
    exact hsecond (by linarith) (by linarith)
  · -- Type `(2, 1)`: six copies and two `x`.
    exact hhit 6 2 (by norm_num) (hρ _ (by decide) (by norm_num)) (by norm_num; linarith)
      (by norm_num; linarith)
  · -- Type `(2, 2)`: four copies and four `x`.
    exact hhit 4 4 (by norm_num) (hρ _ (by decide) (by norm_num)) (by norm_num; linarith)
      (by norm_num; linarith)
  · -- Type `(3, 1)`: two copies and seven `x`.
    exact hhit 2 7 (by norm_num) (hρ _ (by decide) (by norm_num)) (by norm_num; linarith)
      (by norm_num; linarith)
  · -- Type `(4, 1)`: three copies and five `x`.
    exact hhit 3 5 (by norm_num) (hρ _ (by decide) (by norm_num)) (by norm_num; linarith)
      (by norm_num; linarith)

end Erdos361.Row1
