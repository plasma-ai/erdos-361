module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.General.JoinClip
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Anchor A4 on the wedge: the donor type `(1,3)`

Work at `u = 59/140`, `B = 1/10` on multiples of 420 with excess, on the wedge
`7/60 ≤ a ≤ 23/196`.

- The sevenfold block: the finite lower end of `7 D_n` is at most `n - 7`, so
  `Z₇ = 6a + β + 12p ≤ 1`.
- The upper shoulder: a donor element `z` below `n - t_n - 4x_n` makes the shell integer
  `n - 4x_n - z` vacant, and on the wedge `n - 5x_n` lies below `u n`, so the donor loses at
  most the shell vacancy `L` below the shoulder `D'_n = D_n ∩ [n - t_n - 4x_n, n]`. The shoulder
  has mass `p' ≥ p - L`, minimum scale `f ≥ 1 - t - 4a` and maximum `β`, and its Lev blocks give
  the words `h D'_n`.
- Its type has `d' j' ≤ 3`, and one word straddles `n` for each type: `6 D'_n + x_n` for
  `(1,1)`, `7 D'_n` for `(1,2)` and `(1,3)`, `4 D'_n` shifted by an even shell member for
  `(2,1)`, and by a shell member of class `n - 4 min D'_n` modulo 3 for `(3,1)`.

These words exclude the upper shoulder for each of the five possible types. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A4

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The sevenfold block.** A donor of type `(1,3)` with positive mass has `Z₇ ≤ 1`, that is
`6a + β + 12p ≤ 1`: the finite lower end of `7 D_n` is at most `n - 7`, so `Z₇ > 1` would put
`n` in `7 D_n`. -/
theorem sevenfold_le (hP : StandingProfile U S P a) (ha₀ : 0 < a) (ha : a < 1 / 4)
    (hp : 0 < P ((1 - 4 * a) / 3)) (hType : DonorType U S 1 3) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    6 * a + β + 12 * P ((1 - 4 * a) / 3) ≤ 1 := by
  classical
  by_contra! hZ1
  obtain ⟨ρ, -, -, -, -, -, hfill, hlim⟩ := donorLevBlock hP ha₀ ha hp hType hβ
  have hZ := (hlim 7).2
  push_cast at hZ
  have hZ1' : 1 < 7 * a + (7 - 2 * 3) * (β - a) + 3 * (3 + 1) * 1 * P ((1 - 4 * a) / 3) := by
    linarith
  have hhit : ∀ᶠ n in U, n ∈ S n := by
    filter_upwards [hfill 7 (by norm_num), hType, hZ.eventually (lt_mem_nhds hZ1'),
      hP.le_atTop (eventually_gt_atTop 0)] with n hfn hTn hZn hn
    set lo := leastPositive (S n)
    set hi := (donor (S n) n).sup id
    set N := (donor (S n) n).card
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hκ : (hi - lo - 1) / (N - 2) = 3 := by simpa [levParameter] using hTn.2
    have hγ : levEndpoint (hi - lo) N = 3 * (2 * (hi - lo) - 2 - 4 * (N - 2)) := by
      unfold levEndpoint levParameter
      rw [hκ]
    have hN : 0 < N - 2 := by
      rcases Nat.eq_zero_or_pos (N - 2) with h0 | h0
      · rw [h0, Nat.div_zero] at hκ
        exact absurd hκ (by norm_num)
      · exact h0
    have h₁ : 3 * (N - 2) ≤ hi - lo - 1 := by
      have := Nat.div_mul_le_self (hi - lo - 1) (N - 2)
      rw [hκ] at this
      linarith
    have h₂ : hi - lo - 1 < 4 * (N - 2) := by
      have h4 : (hi - lo - 1) / (N - 2) < 4 := by rw [hκ]; norm_num
      rw [Nat.div_lt_iff_lt_mul hN] at h4
      linarith
    have hcut := donorSup_le_cutoff (S n) n
    unfold donorCutoff at hcut
    have hlow : 7 * lo + 1 * levEndpoint ((hi - lo) / 1) N ≤ n := by
      rw [Nat.div_one, hγ]
      omega
    have hhigh : n + 1 * levEndpoint ((hi - lo) / 1) N ≤ 7 * hi := by
      have : (n : ℝ) + ((1 * levEndpoint ((hi - lo) / 1) N : ℕ) : ℝ) < ((7 * hi : ℕ) : ℝ) := by
        rw [← sub_div, lt_div_iff₀ hn'] at hZn
        push_cast at hZn ⊢
        linarith
      exact_mod_cast this.le
    exact mem_of_mem_nsmul (fun x hx => (Finset.mem_filter.mp hx).2)
      (hfn n (Subsingleton.elim _ _) hlow hhigh)
  obtain ⟨n, hn, hn'⟩ := (hhit.and hP.omits).exists
  exact hn' hn

/-- **The upper shoulder.** On `7/60 ≤ a ≤ 23/196`, let the donor have mass `p` above the
vacancy `L` of the join shell `(t n, u n]` and a top `β` above `1 - t - 4a`. Then the shoulder
`D'_n = D_n ∩ [n - t_n - 4 x_n, n]` has a least element of scale `f ≥ 1 - t - 4a`, mass
`p' ≥ p - L`, a difference step `d'` and a Lev parameter `j'` with
`d' j' p' ≤ β - f ≤ d' (j' + 1) p'`, and for each arity `h ≥ 2 j'` the members contain every
integer of class `h ρ` between ends of scales `h f + 2 j' (β - f) - j' (j' + 1) d' p'` and
`h f + (h - 2 j') (β - f) + j' (j' + 1) d' p'`, where `ρ` is the class of the least element. -/
theorem exists_shoulder (hP : StandingProfile U S P a) (ha₁ : 7 / 60 ≤ a) (ha₂ : a ≤ 23 / 196)
    {β : ℝ} (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β))
    (hβu : 1 - (1 + 2 * a) / 3 - 4 * a < β)
    (hpL : (59 / 140 - (1 + 2 * a) / 3) - P (59 / 140) + P ((1 + 2 * a) / 3) <
      P ((1 - 4 * a) / 3)) :
    ∃ (lo : ℕ → ℕ) (f p' : ℝ) (d' j' : ℕ) (ρ : ZMod d'), 1 - (1 + 2 * a) / 3 - 4 * a ≤ f ∧
      P ((1 - 4 * a) / 3) - ((59 / 140 - (1 + 2 * a) / 3) - P (59 / 140) +
        P ((1 + 2 * a) / 3)) ≤ p' ∧ 1 ≤ d' ∧ 1 ≤ j' ∧ d' * j' * p' ≤ β - f ∧
      β - f ≤ d' * (j' + 1) * p' ∧ Tendsto (fun n => (lo n : ℝ) / n) U (𝓝 f) ∧
      (∀ᶠ n in U, (lo n : ZMod d') = ρ) ∧
      ∀ h : ℕ, 2 * j' ≤ h → ∃ A Z : ℕ → ℝ,
        Tendsto (fun n => A n / n) U (𝓝 (h * f + 2 * j' * (β - f) - j' * (j' + 1) * d' * p')) ∧
        Tendsto (fun n => Z n / n) U
          (𝓝 (h * f + (h - 2 * j') * (β - f) + j' * (j' + 1) * d' * p')) ∧
        ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d') = h * ρ → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n := by
  classical
  have hl := hP.le_atTop
  have ha₀ : 0 < a := by linarith
  set t := (1 + 2 * a) / 3 with htdef
  set p := P ((1 - 4 * a) / 3) with hpdef
  set L := (59 / 140 - t) - P (59 / 140) + P t with hLdef
  have hL0 : 0 ≤ L := by
    have := profile_sub_le hP.toIsProfile (show t ≤ 59 / 140 by linarith)
    linarith
  have hp₀ : 0 < p := by linarith
  set T : ℕ → ℕ := fun n => ⌊t * n⌋₊ with hTdef
  set E : ℕ → ℕ := fun n => ⌊(59 / 140 : ℝ) * n⌋₊ with hEdef
  set x : ℕ → ℕ := fun n => leastPositive (S n) with hxdef
  set D : ℕ → Finset ℕ := fun n => donor (S n) n with hDdef
  set c : ℕ → ℕ := fun n => n - T n - 4 * x n with hcdef
  set X : ℕ → Finset ℕ := fun n => (D n).filter (c n ≤ ·) with hXdef
  set hi : ℕ → ℕ := fun n => (D n).sup id with hhidef
  set lo : ℕ → ℕ := fun n => if h : (X n).Nonempty then (X n).min' h else 0 with hlodef
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 (59 / 140)) :=
    ((tendsto_nat_floor_mul_div_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hn0 : ∀ᶠ n : ℕ in U, 0 < n := hl (eventually_gt_atTop 0)
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have hcardD : Tendsto (fun n => ((D n).card : ℝ) / n) U (𝓝 p) := donorCard_tendsto hP ha₀
    (by linarith)
  have hext := donor_extrema hcardD hp₀
  -- The shell vacancies `V n` have limit `L`.
  have hTE : ∀ᶠ n in U, T n ≤ E n := by
    filter_upwards [hT.eventually_lt hE (by linarith), hn0] with n hlt hn
    exact_mod_cast ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hlt).le
  set V : ℕ → ℕ := fun n => E n - T n - ((Finset.Ioc (T n) (E n)).filter (· ∈ S n)).card
    with hVdef
  have hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 L) := by
    have hPT := profileAlongCutoffs U S P hP.toIsProfile T t hT
    have hPE := profileAlongCutoffs U S P hP.toIsProfile E (59 / 140) hE
    refine (((hE.sub hT).sub hPE).add hPT).congr' ?_
    filter_upwards [hTE] with n hn
    have hc : ((Finset.Ioc (T n) (E n)).filter (· ∈ S n)).card ≤ E n - T n := by
      rw [← Nat.card_Ioc]
      exact Finset.card_filter_le _ _
    dsimp only [V]
    rw [Nat.cast_sub hc, Nat.cast_sub hn, semigroupPrefixCard_eq_add (S n) hn, Nat.cast_add]
    ring
  -- On the wedge `n - 5 x_n ≤ u n`, and the donor's top lies in the shoulder.
  have h5 : ∀ᶠ n in U, n ≤ E n + 5 * x n := by
    filter_upwards [(hone.eventually_lt (hE.add (hP.scale.const_mul 5)) (by linarith)), hn0]
      with n hlt hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right hn'] at hlt
    exact_mod_cast hlt.le
  have hctop : ∀ᶠ n in U, n ≤ hi n + T n + 4 * x n := by
    filter_upwards [(hone.eventually_lt ((hβ.add hT).add (hP.scale.const_mul 4))
      (by linarith)), hn0] with n hlt hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← mul_div_assoc, ← add_div, ← add_div, div_lt_div_iff_of_pos_right hn'] at hlt
    exact_mod_cast hlt.le
  -- Below the shoulder the donor loses at most the shell vacancies: `z ↦ n - 4 x_n - z` maps
  -- its elements to vacant shell integers.
  have hcount : ∀ᶠ n in U, (D n).card ≤ (X n).card + V n := by
    filter_upwards [h5, hP.omits, hext, hTE] with n h5n hmiss hextn hTEn
    have hxS : x n ∈ S n := (Finset.mem_filter.mp hextn.1).2
    have h4x : 4 * x n ∈ S n := by simpa using (S n).nsmul_mem hxS 4
    have hsplit := Finset.card_filter_add_card_filter_not (s := D n) (c n ≤ ·)
    have hmid : ((D n).filter (fun z => ¬ c n ≤ z)).card ≤
        ((Finset.Ioc (T n) (E n)).filter (· ∉ S n)).card := by
      refine Finset.card_le_card_of_injOn (fun z => n - 4 * x n - z) (fun z hz => ?_)
        (fun z₁ hz₁ z₂ hz₂ heq => ?_)
      · obtain ⟨hzD, hzc⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hzD
        have hxz : x n ≤ z := (Finset.mem_Icc.mp hzI).1
        simp only [hcdef] at hzc
        dsimp only
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, fun hS => hmiss ?_⟩
        have hsum : n = (n - 4 * x n - z) + (4 * x n + z) := by omega
        have := (S n).add_mem hS ((S n).add_mem h4x hzS)
        rwa [← hsum] at this
      · have h₁ := (Finset.mem_filter.mp hz₁).2
        have h₂ := (Finset.mem_filter.mp hz₂).2
        simp only [hcdef] at h₁ h₂
        simp only at heq
        omega
    have hvac : ((Finset.Ioc (T n) (E n)).filter (· ∉ S n)).card = V n := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.Ioc (T n) (E n))
        (· ∈ S n)
      rw [Nat.card_Ioc] at this
      simp only [hVdef]
      omega
    simp only [hXdef]
    omega
  -- The limits of the shoulder's mass and least element.
  have hXD : ∀ n, (X n).card ≤ (D n).card := fun n => Finset.card_filter_le _ _
  obtain ⟨p', -, -, hcardX⟩ := boundedTendsto U (fun n => ((X n).card : ℝ) / n) 0 (p + 1) (by
    filter_upwards [hcardD.eventually (gt_mem_nhds (show p < p + 1 by linarith)), hn0]
      with n hlt hn
    refine ⟨by positivity, le_trans ?_ hlt.le⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast hXD n) (Nat.cast_nonneg n))
  have hpp' : p - L ≤ p' := by
    have := le_of_tendsto_of_tendsto hcardD (hcardX.add hV) (hcount.mono fun n hn => by
      dsimp only
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg n))
    linarith
  -- The shoulder's extremes: its least element and the donor's top.
  have hextX : ∀ᶠ n in U, lo n ∈ X n ∧ hi n ∈ X n ∧ X n ⊆ Finset.Icc (lo n) (hi n) := by
    filter_upwards [hext, hctop] with n hextn hctopn
    have hhiX : hi n ∈ X n := Finset.mem_filter.mpr ⟨hextn.2.1, by simp only [hcdef]; omega⟩
    have hne : (X n).Nonempty := ⟨_, hhiX⟩
    have hlo : lo n = (X n).min' hne := by simp only [hlodef, hne, dite_true]
    refine ⟨hlo ▸ Finset.min'_mem _ hne, hhiX, fun z hz => Finset.mem_Icc.mpr
      ⟨hlo ▸ Finset.min'_le _ _ hz, (Finset.mem_Icc.mp (hextn.2.2 (Finset.mem_filter.mp hz).1)).2⟩⟩
  obtain ⟨f, -, -, hloLim⟩ := boundedTendsto U (fun n => (lo n : ℝ) / n) 0 (β + 1) (by
    filter_upwards [hβ.eventually (gt_mem_nhds (show β < β + 1 by linarith)), hextX]
      with n hlt hn
    refine ⟨by positivity, le_trans ?_ hlt.le⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp (hn.2.2 hn.1)).2)
      (Nat.cast_nonneg n))
  have hf : 1 - t - 4 * a ≤ f := by
    have hlim := (hloLim.add hT).add (hP.scale.const_mul 4)
    have := le_of_tendsto_of_tendsto hone hlim (by
      filter_upwards [hextX] with n hn
      have hc : c n ≤ lo n := (Finset.mem_filter.mp hn.1).2
      simp only [hcdef] at hc
      have : (n : ℝ) ≤ lo n + T n + 4 * x n := by
        exact_mod_cast (by omega : n ≤ lo n + T n + 4 * x n)
      rw [← mul_div_assoc, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right this (Nat.cast_nonneg n))
    linarith
  have hw : Tendsto (fun n => ((hi n - lo n : ℕ) : ℝ) / n) U (𝓝 (β - f)) := by
    refine (hβ.sub hloLim).congr' ?_
    filter_upwards [hextX] with n hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hn.2.2 hn.1)).2, sub_div]
  have hp'pos : 0 < p' := by linarith
  obtain ⟨d', j', ρ, hd', hj', -, -, hType', hlow, hup, hfill, hlim⟩ :=
    levLimitingBlock U X lo hi p' f (β - f) hl hextX hcardX hp'pos hloLim hw
  refine ⟨lo, f, p', d', j', ρ, hf, hpp', hd', hj', hlow, hup, hloLim,
    hType'.mono fun _ h => h.2.2, fun h hh => ?_⟩
  set γ : ℕ → ℕ := fun n => levEndpoint ((hi n - lo n) / d') (X n).card
  refine ⟨fun n => ((h * lo n + d' * γ n : ℕ) : ℝ),
    fun n => ((h * hi n : ℕ) : ℝ) - ((d' * γ n : ℕ) : ℝ), (hlim h).1, ?_, ?_⟩
  · exact (hlim h).2.congr fun n => (sub_div _ _ _).symm
  · filter_upwards [hfill h hh] with n hn z hz hA hZ
    have hA' : h * lo n + d' * γ n ≤ z := by exact_mod_cast hA
    have hZ' : z + d' * γ n ≤ h * hi n := by
      have : ((z + d' * γ n : ℕ) : ℝ) ≤ ((h * hi n : ℕ) : ℝ) := by push_cast at hZ ⊢; linarith
      exact_mod_cast this
    exact mem_of_mem_nsmul (fun z hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2)
      (hn z hz hA' hZ')

/-- **Excluding type `(1,3)`.** At `σ = 59/140`, `B = 1/10` on eventual multiples of 420 with
excess and `7/60 ≤ a ≤ 23/196`, the donor is not of type `(1,3)`: the upper shoulder has a type
with `d' j' ≤ 3`, and a word of it straddles `n`. -/
theorem not_donorType_one_three_wedge (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 7 / 60 ≤ a)
    (ha₂ : a ≤ 23 / 196) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 1 3 := by
  classical
  intro hType
  have hl := hP.le_atTop
  have ha₀ : 0 < a := by linarith
  obtain ⟨-, hL0, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  unfold shellVacancy at hL0 hp
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hlo, hhi, hq⟩ := donorType_bounds hP ha₀ (by linarith) hp₀ hType hβ
  push_cast at hlo hhi
  have h7 := sevenfold_le hP ha₀ (by linarith) hp₀ hType hβ
  obtain ⟨lo, f, p', d', j', ρ, hf, hp', hd', hj', hlow, hup, hloLim, hρ, hblock⟩ :=
    exists_shoulder hP ha₁ ha₂ hβ (by linarith) (by linarith)
  -- The join shell's members: an even one, and one of class `n - 4 min D'_n` modulo 3.
  set t := (1 + 2 * a) / 3 with htdef
  have hT : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hE : Tendsto (fun n : ℕ => (⌊(59 / 140 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (59 / 140)) :=
    ((tendsto_nat_floor_mul_div_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hts : t < 59 / 140 := by linarith
  obtain ⟨y, ζ, hy, hyζ, hζt, hζu⟩ := exists_shell_residue (m := 2) hP hT hE hts
    (fun _ => 0) (by push_cast; linarith)
  obtain ⟨z, ξ, hz, hzξ, hξt, hξu⟩ := exists_shell_residue (m := 3) hP hT hE hts
    (fun n => (n : ZMod 3) - 4 * (lo n : ZMod 3)) (by push_cast; linarith)
  set p := P ((1 - 4 * a) / 3)
  -- The shoulder's type has `d' j' ≤ 3`.
  have hp'pos : 0 < p' := by linarith
  have hdj3 : d' * j' ≤ 3 := by
    by_contra hcon
    have h4 : (4 : ℝ) ≤ d' * j' := by exact_mod_cast (by omega : 4 ≤ d' * j')
    have := mul_le_mul_of_nonneg_right h4 hp'pos.le
    linarith
  have hd3 : d' ≤ 3 := le_trans (Nat.le_mul_of_pos_right d' hj') hdj3
  have hj3 : j' ≤ 3 := le_trans (Nat.le_mul_of_pos_left j' hd') hdj3
  have hn2 : ∀ᶠ n : ℕ in U, (n : ZMod 2) = 0 :=
    h420.mono fun n hn => (ZMod.natCast_eq_zero_iff n 2).mpr (dvd_trans (by norm_num) hn)
  have hx : ∀ᶠ n in U, leastPositive (S n) ∈ S n :=
    (donor_extrema (donorCard_tendsto hP ha₀ (by linarith)) hp₀).mono fun _ h =>
      (Finset.mem_filter.mp h.1).2
  have h0 : ∀ᶠ n in U, (fun _ => 0) n ∈ S n := Eventually.of_forall fun n => (S n).zero_mem
  have h0lim : Tendsto (fun n : ℕ => (((fun _ => 0) n : ℕ) : ℝ) / n) U (𝓝 0) := by
    simp
  -- The words: `h D'_n + g_n` on the class of `n`.
  have hword (h : ℕ) (hh : 2 * j' ≤ h) {g : ℕ → ℕ} {γ : ℝ} (hg : ∀ᶠ n in U, g n ∈ S n)
      (hgγ : Tendsto (fun n => (g n : ℝ) / n) U (𝓝 γ))
      (hres : ∀ᶠ n : ℕ in U, (n : ZMod d') = h * ρ + g n)
      (hα : 0 < h * f + 2 * j' * (β - f) - j' * (j' + 1) * d' * p') :
      1 ≤ h * f + 2 * j' * (β - f) - j' * (j' + 1) * d' * p' + γ ∨
        h * f + (h - 2 * j') * (β - f) + j' * (j' + 1) * d' * p' + γ ≤ 1 := by
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock h hh
    exact one_le_or_le_one_of_shifted_block hP hg hgγ hres hα hA hZ hfill
  have hsub (x y : ZMod 1) : x = y := Subsingleton.elim x y
  interval_cases d' <;> interval_cases j' <;> try omega
  · -- `(1,1)`: the word `6 D'_n + x_n`.
    norm_num at hlow hup
    have h6 := hword 6 (by norm_num) hx hP.scale (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    norm_num at h6
    rcases h6 with h6 | h6 <;> linarith
  · -- `(1,2)`: the word `7 D'_n`.
    norm_num at hlow hup
    have h7' := hword 7 (by norm_num) h0 h0lim (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    norm_num at h7'
    rcases h7' with h7' | h7' <;> linarith
  · -- `(1,3)`: the word `7 D'_n`.
    norm_num at hlow hup
    have h7' := hword 7 (by norm_num) h0 h0lim (Eventually.of_forall fun _ => hsub _ _)
      (by push_cast; linarith)
    norm_num at h7'
    rcases h7' with h7' | h7' <;> linarith
  · -- `(2,1)`: the word `4 D'_n` shifted by an even shell member.
    norm_num at hlow hup
    have h4 := hword 4 (by norm_num) (hy.mono fun _ h => h.1) hyζ
      ((hn2.and hy).mono fun n hn => by
        rw [hn.1, hn.2.2, show ((4 : ℕ) : ZMod 2) = 0 by decide]; simp)
      (by push_cast; linarith)
    norm_num at h4
    rcases h4 with h4 | h4 <;> linarith
  · -- `(3,1)`: the word `4 D'_n` shifted by a shell member of class `n - 4 min D'_n`.
    norm_num at hlow hup
    have h4 := hword 4 (by norm_num) (hz.mono fun _ h => h.1) hzξ
      ((hρ.and hz).mono fun n hn => by rw [hn.2.2, ← hn.1]; push_cast; ring)
      (by push_cast; linarith)
    norm_num at h4
    rcases h4 with h4 | h4 <;> linarith

end Erdos361.A4
