module

public import Erdos361.Certificates.T4Generator.DonorData
public import Erdos361.UpperBound.Rows.Row19.Splits

public import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Rows.Row19.SplitWords
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The donor leaves of row 19

A donor leaf on `m` windows bounds the total through the short donor below `t = v - m a`. If
the windows from `m` carry more than the floor `p`, then `P(t) > p` and `shortDonor_levBlock`
gives a difference step `d`, a Lev parameter `j`, the residue `ρ` of the least member and the
span `w` of the donor, whose `h`-fold blocks of the class `h ρ` are filled. A block of the
target's class cannot straddle `1` (`one_le_or_le_one_of_block`). A member `z` of class `r`
whose `g` copies leave `n - g z` inside a block of the class `c - g r` would put the target in
`S_n`, so class `r` has a hole there (`classGap_of_fill`). The members of each class have
density at most `1/d` and none in a hole (`classProfile`), which caps the windows. These are
the facts `DonorFacts` of the kernel check `ledgerRuns_donorsOK`, so every donor leaf of the
ledger runs holds, and with it row 19. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row19

open Erdos361.Certificates Erdos361.Certificates.T4Generator Shared

/-- The members of `S` through `T` in the class `r` modulo `d`. -/
noncomputable def classMembers (S : AddSubmonoid ℕ) (d r T : ℕ) : Finset ℕ :=
  (prefixMembers S T).filter (· % d = r)

/-- The class profile: the limit along `U` of the members of class `r` through `y n`, over
`n`. -/
noncomputable def classProfile (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (d r : ℕ) (y : ℝ) :
    ℝ :=
  limUnder (U : Filter ℕ) fun n => ((classMembers (S n) d r ⌊y * n⌋₊).card : ℝ) / n

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The class members through `T` number at most `T`. -/
theorem card_classMembers_le (S : AddSubmonoid ℕ) (d r T : ℕ) :
    (classMembers S d r T).card ≤ T := by
  refine (Finset.card_filter_le _ _).trans ((Finset.card_le_card fun z hz =>
    Finset.mem_Icc.mpr (mem_prefixMembers.mp hz).1).trans ?_)
  simp

/-- The class members grow with the cutoff. -/
theorem classMembers_mono (S : AddSubmonoid ℕ) (d r : ℕ) {A B : ℕ} (hAB : A ≤ B) :
    classMembers S d r A ⊆ classMembers S d r B := by
  intro z hz
  simp only [classMembers, Finset.mem_filter, mem_prefixMembers] at hz ⊢
  exact ⟨⟨⟨hz.1.1.1, hz.1.1.2.trans hAB⟩, hz.1.2⟩, hz.2⟩

/-- The normalized class counts converge to the class profile. -/
theorem tendsto_classProfile (hP : StandingProfile U S P a) (d r : ℕ) (y : ℝ) :
    Tendsto (fun n => ((classMembers (S n) d r ⌊y * n⌋₊).card : ℝ) / n) U
      (𝓝 (classProfile U S d r y)) := by
  obtain ⟨L, -, -, hL⟩ := boundedTendsto U
    (fun n => ((classMembers (S n) d r ⌊y * n⌋₊).card : ℝ) / n) 0 (max y 0) (by
      filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn']
      have h₁ : ((classMembers (S n) d r ⌊y * n⌋₊).card : ℝ) ≤ ⌊y * n⌋₊ := by
        exact_mod_cast card_classMembers_le _ _ _ _
      have h₂ : (⌊y * n⌋₊ : ℝ) ≤ max y 0 * n :=
        (Nat.cast_le.mpr (Nat.floor_le_floor
          (mul_le_mul_of_nonneg_right (le_max_left y 0) hn'.le))).trans
          (Nat.floor_le (mul_nonneg (le_max_right y 0) hn'.le))
      linarith)
  exact tendsto_nhds_limUnder ⟨L, hL⟩

/-- The profile is the sum of the class profiles. -/
theorem sum_classProfile (hP : StandingProfile U S P a) {d : ℕ} (hd : 0 < d) (y : ℝ) :
    P y = ∑ r ∈ Finset.range d, classProfile U S d r y := by
  refine tendsto_nhds_unique (hP.tendsto y) ?_
  refine (tendsto_finsetSum (Finset.range d) fun r _ => tendsto_classProfile hP d r y).congr
    fun n => ?_
  rw [prefixDensity, ← card_prefixMembers, ← Finset.sum_div,
    Finset.card_eq_sum_card_fiberwise (f := (· % d)) (t := Finset.range d)
      (fun z _ => Finset.mem_range.mpr (Nat.mod_lt z hd))]
  push_cast
  rfl

/-- The class profile is monotone. -/
theorem classProfile_mono (hP : StandingProfile U S P a) (d r : ℕ) {α β : ℝ} (hαβ : α ≤ β) :
    classProfile U S d r α ≤ classProfile U S d r β := by
  refine le_of_tendsto_of_tendsto' (tendsto_classProfile hP d r α) (tendsto_classProfile hP d r β)
    fun n => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card (classMembers_mono _ d r
    (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg n))))

/-- A class meets an interval `(A, B]` of integers in at most `(B - A)/d + 2` of them. -/
theorem card_classMembers_sub_le (S : AddSubmonoid ℕ) {d : ℕ} (hd : 0 < d) (r : ℕ) {A B : ℕ}
    (hAB : A ≤ B) :
    ((classMembers S d r B).card : ℝ) ≤ (classMembers S d r A).card + ((B - A : ℝ) / d + 2) := by
  classical
  set T := (Finset.Ioc A B).filter (· % d = r)
  have hsub : classMembers S d r B ⊆ classMembers S d r A ∪ T := by
    intro z hz
    simp only [classMembers, Finset.mem_filter, mem_prefixMembers] at hz
    rcases le_or_gt z A with hzA | hzA
    · refine Finset.mem_union_left _ ?_
      simp only [classMembers, Finset.mem_filter, mem_prefixMembers]
      exact ⟨⟨⟨hz.1.1.1, hzA⟩, hz.1.2⟩, hz.2⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hzA, hz.1.1.2⟩, hz.2⟩)
  have hT : T.card ≤ (Finset.Icc (A / d) (B / d)).card := by
    refine Finset.card_le_card_of_injOn (· / d) (fun z hz => ?_) (fun z₁ hz₁ z₂ hz₂ h => ?_)
    · simp only [T, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ioc] at hz
      simp only [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨Nat.div_le_div_right hz.1.1.le, Nat.div_le_div_right hz.1.2⟩
    · simp only [T, Finset.coe_filter, Set.mem_ofPred_eq] at hz₁ hz₂
      have h₁ := Nat.div_add_mod z₁ d
      have h₂ := Nat.div_add_mod z₂ d
      simp only at h
      rw [h, hz₁.2] at h₁
      rw [hz₂.2] at h₂
      omega
  rw [Nat.card_Icc] at hT
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hBd : ((B / d : ℕ) : ℝ) ≤ B / d := Nat.cast_div_le
  have hAd : (A : ℝ) / d < (A / d : ℕ) + 1 := by
    rw [div_lt_iff₀ hd']
    have : A < (A / d + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.lt_div_mul_add hd
    exact_mod_cast this
  have hT' : (T.card : ℝ) ≤ (B / d : ℕ) + 1 - (A / d : ℕ) := by
    have : T.card ≤ B / d + 1 - A / d := hT
    have hle : A / d ≤ B / d + 1 := (Nat.div_le_div_right hAB).trans (Nat.le_succ _)
    calc (T.card : ℝ) ≤ ((B / d + 1 - A / d : ℕ) : ℝ) := by exact_mod_cast this
      _ = (B / d : ℕ) + 1 - (A / d : ℕ) := by push_cast [Nat.cast_sub hle]; ring
  have hcard' : ((classMembers S d r B).card : ℝ) ≤ (classMembers S d r A).card + T.card := by
    exact_mod_cast hcard
  rw [sub_div]
  linarith

/-- Each class has density at most `1/d`. -/
theorem classProfile_sub_le (hP : StandingProfile U S P a) {d : ℕ} (hd : 0 < d) (r : ℕ)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    classProfile U S d r β - classProfile U S d r α ≤ (β - α) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlim : Tendsto (fun n : ℕ => (β - α) / d + (1 / (d : ℝ) + 2) * (1 / (n : ℝ))) U
      (𝓝 ((β - α) / d)) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat.mono_left hP.le_atTop).const_mul
      (1 / (d : ℝ) + 2)
    simpa using this.const_add ((β - α) / d)
  refine le_of_tendsto_of_tendsto ((tendsto_classProfile hP d r β).sub
    (tendsto_classProfile hP d r α)) hlim ?_
  filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfl : ⌊α * n⌋₊ ≤ ⌊β * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right hαβ hn'.le)
  have hc := card_classMembers_sub_le (S n) hd r hfl
  have hβ := Nat.floor_le (mul_nonneg (hα.trans hαβ) hn'.le)
  have hα' := Nat.lt_floor_add_one (α * n)
  have hgap : ((⌊β * n⌋₊ - ⌊α * n⌋₊ : ℝ)) / d ≤ ((β - α) * n + 1) / d :=
    div_le_div_of_nonneg_right (by nlinarith) hd'.le
  rw [← sub_div, div_le_iff₀ hn']
  have hexp : ((β - α) / d + (1 / (d : ℝ) + 2) * (1 / (n : ℝ))) * n =
      ((β - α) * n + 1) / d + 2 := by
    field_simp
    ring
  rw [hexp]
  linarith

/-- **A class across a gap.** If no member of class `r` has scale strictly inside `(α, β)`,
with `0 ≤ α ≤ β`, the class profile is the same at both ends. -/
theorem classProfile_eq_of_gap (hP : StandingProfile U S P a) {d : ℕ} (hd : 0 < d) {r : ℕ}
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hgap : ∀ lo hi : ℝ, α < lo → hi < β →
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, z % d = r → lo * n ≤ z → (z : ℝ) ≤ hi * n → False) :
    classProfile U S d r β = classProfile U S d r α := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · rfl
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (classProfile_mono hP d r hαβ)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set η := min (ε / 2) ((β - α) / 4) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hηβ : η ≤ (β - α) / 4 := min_le_right _ _
  have heq : classProfile U S d r (β - η) = classProfile U S d r (α + η) := by
    refine tendsto_nhds_unique (tendsto_classProfile hP d r (β - η))
      ((tendsto_classProfile hP d r (α + η)).congr' ?_)
    filter_upwards [hgap (α + η) (β - η) (by linarith) (by linarith),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hfl : ⌊(α + η) * n⌋₊ ≤ ⌊(β - η) * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) hn')
    have hset : classMembers (S n) d r ⌊(α + η) * n⌋₊ = classMembers (S n) d r ⌊(β - η) * n⌋₊ := by
      refine Finset.Subset.antisymm (classMembers_mono _ d r hfl) fun z hz => ?_
      simp only [classMembers, Finset.mem_filter, mem_prefixMembers] at hz ⊢
      refine ⟨⟨⟨hz.1.1.1, ?_⟩, hz.1.2⟩, hz.2⟩
      by_contra hzA
      rw [not_le] at hzA
      refine hn z hz.1.2 hz.2 ((Nat.lt_floor_add_one _).le.trans ?_) ?_
      · exact_mod_cast (Nat.succ_le_of_lt hzA : ⌊(α + η) * n⌋₊ + 1 ≤ z)
      · exact (Nat.cast_le.mpr hz.1.1.2).trans (Nat.floor_le (mul_nonneg (by linarith) hn'))
    rw [hset]
  have h₁ := classProfile_sub_le hP hd r (show 0 ≤ β - η by linarith) (show β - η ≤ β by linarith)
  have h₂ := classProfile_sub_le hP hd r hα (show α ≤ α + η by linarith)
  have h₃ : η / d ≤ η := div_le_self hη0.le hd'
  rw [show β - (β - η) = η by ring] at h₁
  rw [show α + η - α = η by ring] at h₂
  linarith

/-- **A class hole below a filled block.** If the integers of class `ρ` between `A n` and
`Z n` are members, with limits `α` and `ζ`, and the target lies in the class `ρ + g r`, then no
member of class `r` has scale strictly inside `((1 - ζ)/g, (1 - α)/g)` and at most `1/g`. -/
theorem classGap_of_fill (hP : StandingProfile U S P a) {d g r : ℕ} (hg : 0 < g) {ρ : ZMod d}
    {A Z : ℕ → ℝ} {α ζ : ℝ} (hA : Tendsto (fun n => A n / n) U (𝓝 α))
    (hZ : Tendsto (fun n => Z n / n) U (𝓝 ζ))
    (hfill : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = ρ → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n)
    (hcls : ∀ᶠ n : ℕ in U, (n : ZMod d) = ρ + g * r) :
    ∀ lo hi : ℝ, (1 - ζ) / g < lo → hi < (1 - α) / g → g * hi ≤ 1 →
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, z % d = r → lo * n ≤ z → (z : ℝ) ≤ hi * n → False := by
  intro lo hi hlo hhi hghi
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hlo' : 1 - g * lo < ζ := by
    rw [div_lt_iff₀ hg'] at hlo
    linarith
  have hhi' : α < 1 - g * hi := by
    rw [lt_div_iff₀ hg'] at hhi
    linarith
  filter_upwards [hA.eventually (gt_mem_nhds hhi'), hZ.eventually (lt_mem_nhds hlo'), hfill, hcls,
    hP.omits, hP.le_atTop (eventually_gt_atTop 0)] with n hAn hZn hn hc hnS hn0
  intro z hz hzr hzlo hzhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_lt_iff₀ hn'] at hAn
  rw [lt_div_iff₀ hn'] at hZn
  have h₁ := mul_le_mul_of_nonneg_left hzhi hg'.le
  have h₂ := mul_le_mul_of_nonneg_left hzlo hg'.le
  have hgz : g * z ≤ n := by
    have : (g : ℝ) * z ≤ n := by nlinarith [mul_le_mul_of_nonneg_right hghi hn'.le]
    exact_mod_cast this
  have hmem := hn (n - g * z) (by
      rw [Nat.cast_sub hgz, hc]
      push_cast
      rw [← ZMod.natCast_mod z d, hzr]
      ring)
    (by rw [Nat.cast_sub hgz]; push_cast; nlinarith)
    (by rw [Nat.cast_sub hgz]; push_cast; nlinarith)
  apply hnS
  have := (S n).add_mem hmem ((S n).nsmul_mem hz g)
  rwa [smul_eq_mul, Nat.sub_add_cancel hgz] at this

/-- The windows from `start` to `stop` hold at most the profile's rise over the cell's range
of their scales. -/
theorem sum_Ico_generatorWindows_le (hP : StandingProfile U S P a) {V lo hi : NQ}
    (hla : (lo.val : ℝ) ≤ a) (hah : a ≤ hi.val) {start stop : ℕ} (hss : start < stop) :
    ∑ q ∈ Finset.Ico start stop, generatorWindows P a V.val q ≤
      P (capHigh V lo start).val - P (capLow V lo hi stop).val := by
  have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  have hmono := profile_monotone hP.toIsProfile
  have hlo0 : (0 : ℝ) ≤ lo.val := by exact_mod_cast NQ.val_nonneg _
  have hstop : stop = start + (stop - start) := by omega
  rw [hstop, sum_Ico_generatorWindows, windowMass]
  have harg : (V.val : ℝ) - start * a - ((stop - start : ℕ) : ℝ) * a = V.val - stop * a := by
    push_cast [Nat.cast_sub hss.le]
    ring
  rw [harg, ← hstop]
  have h₁ : P ((V.val : ℝ) - start * a) ≤ P (capHigh V lo start).val := by
    refine hmono ?_
    rw [capHigh, cast_tsub, cast_nsmul]
    exact le_max_of_le_left (by nlinarith [mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg start)])
  have h₂ : P (capLow V lo hi stop).val ≤ P ((V.val : ℝ) - stop * a) := by
    rw [capLow, cast_max, cast_tsub, cast_nsmul]
    rcases le_total ((V.val : ℝ) - stop * hi.val) 0 with hneg | hpos
    · rw [max_eq_right hneg, max_eq_left hlo0, hz _ hla]
      exact profile_nonneg hP.toIsProfile _
    · rw [max_eq_left hpos]
      rcases le_total (lo.val : ℝ) ((V.val : ℝ) - stop * hi.val) with hl | hl
      · rw [max_eq_right hl]
        exact hmono (by nlinarith [mul_le_mul_of_nonneg_left hah (Nat.cast_nonneg stop)])
      · rw [max_eq_left hl, hz _ hla]
        exact profile_nonneg hP.toIsProfile _
  linarith

/-- **The facts of a donor branch.** At a scale `a` in the cell, if the windows from `m` carry
more than the floor `p`, the short donor below `v - m a` supplies the facts of some branch. -/
theorem donorFacts (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {V lo hi : NQ}
    {size : ℕ} (hla : (lo.val : ℝ) ≤ a) (hah : a ≤ hi.val) (m : ℕ) (p : NQ)
    (hp : (p.val : ℝ) < ∑ q ∈ Finset.Ico m size, generatorWindows P a V.val q) :
    ∃ d k x c, Nonempty (DonorFacts V lo hi size m p (generatorWindows P a V.val) d k x c) := by
  have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  have hlo0 : (0 : ℝ) ≤ lo.val := by exact_mod_cast NQ.val_nonneg _
  have ha0 : 0 ≤ a := hlo0.trans hla
  have hp0 : (0 : ℝ) ≤ p.val := by exact_mod_cast NQ.val_nonneg _
  set t := (V.val : ℝ) - m * a with ht
  -- The windows from `m` hold at most the donor mass `P(t)`.
  have hmass : ∑ q ∈ Finset.Ico m size, generatorWindows P a V.val q ≤ P t := by
    rcases lt_or_ge m size with hm | hm
    · have hstop : size = m + (size - m) := by omega
      rw [hstop, sum_Ico_generatorWindows, windowMass]
      linarith [profile_nonneg hP.toIsProfile ((V.val : ℝ) - m * a - ((size - m : ℕ) : ℝ) * a)]
    · rw [Finset.Ico_eq_empty_of_le hm, Finset.sum_empty] at hp
      linarith
  have hpos : 0 < P t := by linarith
  have hta : a < t := by
    by_contra h
    rw [hz t (not_lt.mp h)] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨w, d, j, ρ, -, hwt, hd, hj, hlow, -, -, hfill⟩ :=
    shortDonor_levBlock hP (by linarith) hpos
  have : NeZero d := ⟨by omega⟩
  obtain ⟨cz, hcz⟩ := exists_eventually_eq_of_finite U fun n => (n : ZMod d)
  have hρ (h : ℕ) (hcls : h * ρ.val % d = cz.val) : ∀ᶠ n : ℕ in U, (n : ZMod d) = h * ρ := by
    filter_upwards [hcz] with n hn
    rw [hn, ← ZMod.natCast_zmod_val cz, ← hcls, ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hdk : (d : ℝ) * j * p.val ≤ w := by
    refine le_trans ?_ hlow
    exact mul_le_mul_of_nonneg_left (hp.trans_le hmass).le (by positivity)
  refine ⟨d, j, ρ.val, cz.val, ⟨{
    a := a
    b := a + w
    mass := P t
    P := P
    Q := classProfile U S d
    lo_le := hla
    le_hi := hah
    floor_lt := hp.trans_le hmass
    one_le_d := hd
    one_le_k := hj
    x_lt := ZMod.val_lt ρ
    c_lt := ZMod.val_lt cz
    c_mod := ?_
    lower := by linarith
    upper := by nlinarith [mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    straddle := ?_
    hole := ?_
    density := fun r α β _ hα hαβ => classProfile_sub_le hP (by omega) r hα hαβ
    sum := fun y _ => sum_classProfile hP (by omega) y
    window := fun start stop hss _ => sum_Ico_generatorWindows_le hP hla hah hss }⟩⟩
  · obtain ⟨n, hn, h420n⟩ := (hcz.and h420).exists
    have hval : cz.val = n % d := by rw [← hn, ZMod.val_natCast]
    rw [hval]
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff (Nat.gcd_dvd_right 420 d)).mpr
      ((Nat.gcd_dvd_left 420 d).trans h420n))
  · intro h hh hcls
    obtain ⟨A, Z, hA, hZ, hfl⟩ := hfill h hh
    have hblock := one_le_or_le_one_of_block hP (hρ h hcls) hA hZ hfl
    have hcast : ((h - 2 * j : ℕ) : ℝ) = h - 2 * j := by push_cast [Nat.cast_sub hh]; ring
    rw [hcast]
    rcases hblock with h₁ | h₁
    · left
      linarith
    · right
      linarith
  · intro r g h hr hg hh hcls α β hα hαlo hαβ hgβ hβhi
    obtain ⟨A, Z, hA, hZ, hfl⟩ := hfill h hh
    have hcast : ((h - 2 * j : ℕ) : ℝ) = h - 2 * j := by push_cast [Nat.cast_sub hh]; ring
    rw [hcast] at hαlo hβhi
    have hcls' : ∀ᶠ n : ℕ in U, (n : ZMod d) = h * ρ + g * r := by
      filter_upwards [hcz] with n hn
      rw [hn, ← ZMod.natCast_zmod_val cz, ← hcls, ZMod.natCast_mod]
      push_cast
      rw [ZMod.natCast_zmod_val]
    refine classProfile_eq_of_gap hP (by omega) hα hαβ fun lo' hi' hlo' hhi' => ?_
    have hg' : (0 : ℝ) < g := by exact_mod_cast hg
    refine classGap_of_fill hP hg hA hZ hfl hcls' lo' hi' ?_ ?_ ?_
    · refine lt_of_le_of_lt ?_ (hαlo.trans_lt hlo')
      exact div_le_div_of_nonneg_right (le_of_eq (by ring)) hg'.le
    · refine hhi'.trans_le (hβhi.trans ?_)
      exact div_le_div_of_nonneg_right (le_of_eq (by ring)) hg'.le
    · nlinarith [mul_lt_mul_of_pos_left hhi' hg']

/-- **The donor leaves of a ledger run.** -/
theorem receiverLeaves {r : Run} (hr : r ∈ ledgerRuns) : ReceiverLeaves r := by
  intro U S P a hP hS _ c hc hclo hchi
  obtain ⟨dss, hdss⟩ := ledgerRuns_donorsOK r hr
  obtain ⟨ds, hds⟩ := cellsDonorsOK_sound r.cells dss hdss c hc
  have hlo0 : (0 : ℝ) ≤ c.lo.val := by exact_mod_cast NQ.val_nonneg _
  have ha : 0 ≤ a := hlo0.trans hclo
  have hz (q : ℕ) : 0 ≤ generatorWindows P a r.cutoff.val q :=
    sub_nonneg.mpr (profile_monotone hP.toIsProfile (sub_le_self _ ha))
  exact Tree.receivers_of_donorsOK hz
    (fun m p hp => donorFacts hP (hS.mono fun n hn => hn.1) hclo hchi m p hp) c.rows c.tree ds hds

/-- The donor leaves of every ledger run. -/
theorem ledgerReceiverLeaves : LedgerReceiverLeaves := fun _ hr => receiverLeaves hr

/-- **Row 19.** The lower missing-eleven ramp on multiples of 420 holds on `[2/9, 19/80]`. -/
theorem holds : (⟨420, 2 / 9, 19 / 80, 3 / 11, -3 / 110⟩ : MiddleRow).Holds :=
  holds_of_receiverLeaves ledgerReceiverLeaves

end Erdos361.Row19
