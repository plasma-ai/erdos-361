module

public import Erdos361.UpperBound.General.JoinDonor
public import Erdos361.UpperBound.General.PhaseCounting
public import Erdos361.Certificates.A4WedgeParity.Parity
import Erdos361.Certificates.A4WedgeParity.Cover
import Erdos361.UpperBound.Anchors.A5.Donor
import Erdos361.UpperBound.General.JoinLabeledPath
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Anchor A4 on the wedge: the donor type `(2,2)`

Work at `u = 59/140`, `B = 1/10` on multiples of 420 with excess, on the wedge
`7/60 ≤ a ≤ 23/196`. Put `p_*(a) = 3/200 - (a - 1/9)/5`.

- Low mass, `p ≤ p_*(a)`: the join shell's vacancy is `L < p - c₀ < (u - t)/2`, so the shell
  gap leaves no member of scale in `(r + 2L, q - 2L)`, where `r = 1 - 2u`. The donor clipped
  at `v = r + 2L` keeps the mass `p' ≥ p - 2L > 2c₀ - p_*` with span `w' ≤ v - a`. Its
  elements are donor elements, so its difference step is even, and packing leaves the
  clipped types `(2,1)`, `(2,2)` and `(4,1)`. The word `8 D'_n` lies on the class of `n` and
  straddles it.
- High mass, `p > p_*(a)`: if `x_n` is even, the word `7 D_n` straddles `n`. Otherwise the
  parity path on the wedge (`A4WedgeParity.parity_below`) bounds `P(u)` below `1/10`; its hosts
  come from the words `h D_n + k z_n` of the type `(2,2)` (`inHost_twoPath`). -/

@[expose] public section

open Filter Topology

namespace Erdos361.A4

open Shared PhaseCounting Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The hosts of the path of a type `(d, 2)` donor.** For a donor of type `(d, 2)` with mass
`p > c`, a limiting member scale of label `χ` lies in the host of `χ` on a box containing
`(a, β)`, when `d ∣ n` and the unit `ι` gives `x_n` the label `e`. Members below `q` are donor
elements, of label `e` and at most `β_n`, and the words `h D_n + k z_n` with `h ≥ 4` and
`h e + k χ ≡ 0` do not straddle `n`. -/
theorem inHost_twoPath (hP : StandingProfile U S P a) (ha₀ : 0 < a) (ha : a < 1 / 4)
    (hp : 0 < P ((1 - 4 * a) / 3)) {d : ℕ} (hType : DonorType U S d 2) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β))
    (hd : ∀ᶠ n in U, d ∣ n) {e : ℕ} (hed : e < d) {ι : ZMod d} (hι : IsUnit ι)
    (he : ∀ᶠ n in U, ι * (leastPositive (S n) : ZMod d) = e) {N : ℕ} {σ c : ℚ}
    (hσ : (0 : ℝ) ≤ σ) {B : Wedge.Box} (ha0 : (B.a0 : ℝ) ≤ a) (ha1 : a ≤ B.a1)
    (hb0 : (B.b0 : ℝ) ≤ β) (hb1 : β ≤ B.b1) (hc : (c : ℝ) < P ((1 - 4 * a) / 3))
    {χ : ZMod d} {y : ℝ} (hy : MemberLimit U S σ ι χ y) :
    (A4WedgeParity.twoPath d N e σ c).InHost B χ.val y := by
  classical
  have : NeZero d := ⟨by omega⟩
  obtain ⟨z, hz, hzy⟩ := hy
  -- Members lie at or above `x_n`.
  have hleast : ∀ᶠ n in U, leastPositive (S n) ≤ z n := hz.mono fun n hn => by
    obtain ⟨⟨h1, -⟩, hS⟩ := mem_prefixMembers.mp hn.1
    exact Nat.sInf_le ⟨h1, hS⟩
  -- A member below `q` is a donor element.
  have hdonor (hq : y < (1 - 4 * a) / 3) : ∀ᶠ n in U, z n ∈ donor (S n) n := by
    filter_upwards [hz, hleast, hzy.eventually_lt (donorUpperCutoff_tendsto hP.le_atTop
      hP.scale ha) hq, hP.le_atTop (eventually_gt_atTop 0)] with n hn hle hlt hpos
    have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_lt_div_iff_of_pos_right hpos'] at hlt
    unfold donor
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hle, by exact_mod_cast hlt.le⟩,
      (mem_prefixMembers.mp hn.1).2⟩
  refine ⟨?_, ?_, fun code l r hcode => ?_⟩
  · have : a ≤ y := le_of_tendsto_of_tendsto hP.scale hzy (hleast.mono fun n hn =>
      div_le_div_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg n))
    linarith
  · refine le_of_tendsto hzy ?_
    filter_upwards [hz, hP.le_atTop (eventually_gt_atTop 0)] with n hn hpos
    obtain ⟨⟨-, hE⟩, -⟩ := mem_prefixMembers.mp hn.1
    have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_le_iff₀ hpos']
    calc (z n : ℝ) ≤ (⌊(σ : ℝ) * (n : ℝ)⌋₊ : ℕ) := by exact_mod_cast hE
      _ ≤ σ * n := Nat.floor_le (by positivity)
  rintro ⟨h₁, h₂⟩
  simp only [A4WedgeParity.twoPath, A4WedgeParity.twoHole] at hcode
  by_cases hc0 : code = 0
  · -- The donor gap: members below `q` are donor elements, of label `e` and at most `β_n`.
    simp only [hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcode
    obtain ⟨hl, rfl⟩ := hcode
    have hq : y < (1 - 4 * a) / 3 := by
      push_cast at h₂
      linarith
    by_cases hχ : χ.val = e
    · simp only [hχ, ↓reduceIte] at hl
      subst hl
      have : y ≤ β := le_of_tendsto_of_tendsto hzy hβ ((hdonor hq).mono fun n hn =>
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.le_sup (f := id) hn)
          (Nat.cast_nonneg n))
      linarith
    · obtain ⟨n, hzn, hD, hT, hen⟩ := (hz.and ((hdonor hq).and (hType.and he))).exists
      have : χ = e := by rw [← hzn.2, LabeledPath.donor_cast hD hT.1, hen]
      exact hχ (by rw [this, ZMod.val_cast_of_lt hed])
  · -- The words `h D_n + k z_n` with `h e + k χ ≡ 0 (mod d)` do not straddle `n`.
    simp only [hc0, ↓reduceIte] at hcode
    split_ifs at hcode with hcd
    simp only [Option.some.injEq, Prod.mk.injEq] at hcode
    obtain ⟨rfl, rfl⟩ := hcode
    obtain ⟨h, hh⟩ : ∃ h, h = 2 + (code - 1) / 8 := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = 1 + (code - 1) % 8 := ⟨_, rfl⟩
    rw [← hh, ← hk] at h₁ h₂ hcd
    have hk1 : 1 ≤ k := by omega
    have hh4 : 4 ≤ h := by omega
    have hcl : ((h * e + k * χ.val : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ d).mpr (Nat.dvd_of_mod_eq_zero hcd.2.2)
    push_cast at hcl
    rw [ZMod.natCast_zmod_val] at hcl
    have hw := donorWord_omitted hP ha₀ ha hp hType hβ (h := h) (by omega)
      (g := fun n => k * z n) (γ := k * y)
      (hz.mono fun n hn => by simpa using (S n).nsmul_mem (mem_prefixMembers.mp hn.1).2 k)
      ((hzy.const_mul (k : ℝ)).congr fun n => by push_cast; ring) (by
        filter_upwards [hd, hz, he] with n hn hzn hen
        rw [(ZMod.natCast_eq_zero_iff _ d).mpr hn]
        push_cast
        have : ι * (h * (leastPositive (S n) : ZMod d) + k * (z n : ZMod d)) = 0 := by
          linear_combination (h : ZMod d) * hen + (k : ZMod d) * hzn.2 + hcl
        exact (hι.mul_right_eq_zero.mp this).symm)
    simp only [A4WedgeParity.twoUpper, A4WedgeParity.twoLower] at h₁ h₂
    push_cast at h₁ h₂ hw
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [div_lt_iff₀ hk'] at h₁
    rw [lt_div_iff₀ hk'] at h₂
    have h4 : (0 : ℝ) ≤ h - 4 := by
      have : (4 : ℝ) ≤ h := by exact_mod_cast hh4
      linarith
    have m₁ := mul_le_mul_of_nonneg_left ha1 h4
    have m₂ := mul_le_mul_of_nonneg_left hb0 h4
    have m₃ := mul_le_mul_of_nonneg_left hc.le (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    rcases hw with hw | hw <;> nlinarith

/-- **Low mass for type `(2,2)`.** A donor of type `(2,2)` with mass `p ≤ p_*(a)`, clipped at
`v = r + 2L` below the shell gap, has an even difference step and the clipped type `(2,1)`,
`(2,2)` or `(4,1)`, and its word `8 D'_n` straddles `n`. -/
theorem not_donorType_two_two_low (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 7 / 60 ≤ a)
    (ha₂ : a ≤ 23 / 196) (hType : DonorType U S 2 2)
    (hlow : P ((1 - 4 * a) / 3) ≤ 3 / 200 - (a - 1 / 9) / 5) : False := by
  classical
  have hl := hP.le_atTop
  obtain ⟨-, hL0, hp⟩ := joinDonorEntry hP h420 hB (by linarith) (by linarith) (by linarith)
  unfold shellVacancy at hL0 hp
  -- The join shell `(t n, u n]` and its gap `(r + 2L, q - 2L)`.
  set t := (1 + 2 * a) / 3 with htdef
  have hT : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hE : Tendsto (fun n : ℕ => (⌊(59 / 140 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (59 / 140)) :=
    ((tendsto_nat_floor_mul_div_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hts : t < 59 / 140 := by linarith
  obtain ⟨-, hgap⟩ := shellGap U S P a _ _ _ _ hP hT hE hts
  set L := (59 / 140 - t) - P (59 / 140) + P t with hLdef
  -- The clip at `v = r + 2L`: `P` is constant on `[v, q - 2L]`, so `p' ≥ p - 2L`.
  set v := 1 - 2 * (59 / 140) + 2 * L with hvdef
  have hvq : v < 1 - 2 * t - 2 * L := by linarith
  have hconst := (exclusion U S P v (1 - 2 * t - 2 * L) hP.toIsProfile hP.omits
    fun z ζ h₁ h₂ hz hzζ => absurd ⟨h₁, h₂⟩ (hgap z ζ hz hzζ)).2
  have hPv := hP.toIsProfile.eq_of_const hvq hconst (Set.left_mem_Icc.mpr hvq.le)
    (Set.right_mem_Icc.mpr hvq.le)
  have hq2 : 1 - 2 * t - 2 * L = (1 - 4 * a) / 3 - 2 * L := by rw [htdef]; ring
  rw [hq2] at hPv
  have hlip := profile_sub_le hP.toIsProfile
    (show (1 - 4 * a) / 3 - 2 * L ≤ (1 - 4 * a) / 3 by linarith)
  have hp'pos : 0 < P v := by linarith
  obtain ⟨-, b, d', j', ρ, -, hbv, -, hd', hj', hlow', -, -, -, -, hdiv, hblock⟩ :=
    A5.prefixLevBlock hP (t := v) (by linarith) hp'pos
  clear_value L v t
  -- The clipped donor's elements lie below `q`, so they are donor elements, congruent to
  -- `x_n` modulo 2, and the clipped difference step is even.
  have h2d : 2 ∣ d' := by
    have hcut := (donorUpperCutoff_tendsto hl hP.scale (by linarith)).eventually
      (lt_mem_nhds (show v < (1 - 4 * a) / 3 by linarith))
    obtain ⟨n, hn, hT, hcn, hpos⟩ :=
      (hdiv.and (hType.and (hcut.and (hl (eventually_gt_atTop 0))))).exists
    refine hn 2 fun z hz hz0 hzv => ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [lt_div_iff₀ hn'] at hcn
    have hzc : z ≤ donorCutoff n (leastPositive (S n)) - 2 * leastPositive (S n) :=
      Nat.cast_le.mp (((Nat.cast_le.mpr hzv).trans
        (Nat.floor_le (mul_nonneg (by linarith) hn'.le))).trans hcn.le)
    have hD : z ∈ donor (S n) n := by
      unfold donor
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.sInf_le ⟨hz0, hz⟩, hzc⟩, hz⟩
    exact LabeledPath.donor_cast hD hT.1
  -- Packing: `6 p' > 6 (2 c₀ - p_*) > r - a + 2 (p_* - c₀) > w'`, so `d' j' ≤ 5`.
  have hdj5 : d' * j' ≤ 5 := by
    by_contra hcon
    have h6 : (6 : ℝ) ≤ d' * j' := by exact_mod_cast (by omega : 6 ≤ d' * j')
    have := mul_le_mul_of_nonneg_right h6 hp'pos.le
    linarith
  have hd2 : 2 ≤ d' := Nat.le_of_dvd hd' h2d
  have hd5 : d' ≤ 5 := le_trans (Nat.le_mul_of_pos_right d' hj') hdj5
  have hj2 : j' ≤ 2 := by
    have := Nat.mul_le_mul_right j' hd2
    omega
  have hd4 : d' ∣ 4 := by
    interval_cases d' <;> omega
  -- The word `8 D'_n` lies on the class of `n`, as `d' ∣ 4 ∣ n`.
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod d') = ((8 : ℕ) : ZMod d') * ρ := by
    filter_upwards [h420] with n hn
    rw [(ZMod.natCast_eq_zero_iff n d').mpr (hd4.trans (dvd_trans (by norm_num) hn)),
      (ZMod.natCast_eq_zero_iff 8 d').mpr (hd4.trans (by norm_num)), zero_mul]
  obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 8 (by omega)
  have h8 := one_le_or_le_one_of_block hP hres hA hZ hfill
  interval_cases d' <;> interval_cases j' <;> try omega
  all_goals
    push_cast at h8 hlow'
    rcases h8 with h8 | h8 <;> linarith

/-- **Excluding type `(2,2)`.** No donor has type `(2,2)`: with mass `p ≤ p_*(a)` by the clipped
donor; above it by the word `7 D_n` if `x_n` is even, and by the parity path on the wedge if
`x_n` is odd. -/
theorem not_donorType_two_two_wedge (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 7 / 60 ≤ a)
    (ha₂ : a ≤ 23 / 196) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 2 2 := by
  intro hType
  rcases le_or_gt (P ((1 - 4 * a) / 3)) (3 / 200 - (a - 1 / 9) / 5) with hlow | hhigh
  · exact not_donorType_two_two_low hP h420 hB ha₁ ha₂ hType hlow
  have ha₀ : 0 < a := by linarith
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hlo, hhi, hq⟩ := donorType_bounds hP ha₀ (by linarith) hp₀ hType hβ
  push_cast at hlo hhi
  have h2 : ∀ᶠ n in U, 2 ∣ n := h420.mono fun n hn => dvd_trans (by norm_num) hn
  have hn2 : ∀ᶠ n in U, ((n : ℕ) : ZMod 2) = 0 :=
    h2.mono fun n hn => (ZMod.natCast_eq_zero_iff n 2).mpr hn
  -- If `x_n` is even, the even word `7 D_n` straddles `n`.
  by_cases h2x : ∀ᶠ n in U, (leastPositive (S n) : ZMod 2) = 0
  · have h7 := donorWord_omitted hP ha₀ (by linarith) hp₀ hType hβ (h := 7) (γ := 0)
      (by norm_num) (Eventually.of_forall fun n => (S n).zero_mem)
      (tendsto_const_nhds.congr fun n => by simp) (by
        filter_upwards [hn2, h2x] with n hn hx
        rw [hn, add_zero, Nat.cast_mul, hx, mul_zero])
    push_cast at h7
    rcases h7 with h7 | h7 <;> linarith
  -- Otherwise `x_n` and `β_n` are odd.
  have he : ∀ᶠ n in U, (1 : ZMod 2) * (leastPositive (S n) : ZMod 2) = ((1 : ℕ) : ZMod 2) := by
    have h1 : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
    filter_upwards [Ultrafilter.eventually_not.mpr h2x] with n hn
    rw [one_mul, h1 _ hn, Nat.cast_one]
  have hf : ∀ᶠ n in U,
      (1 : ZMod 2) * (((donor (S n) n).sup id : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2) := by
    filter_upwards [donor_extrema (donorCard_tendsto hP ha₀ (by linarith)) hp₀, hType, he]
      with n hn hT hen
    rw [LabeledPath.donor_cast hn.2.1 hT.1]
    exact hen
  -- The box of the parity path holds `(a, β)`, and its bound is below `1/10`.
  have hbox : (A4WedgeParity.box.a0 : ℝ) = 7 / 60 ∧ (A4WedgeParity.box.a1 : ℝ) = 23 / 196 ∧
      (A4WedgeParity.box.b0 : ℝ) = 7 / 60 + 4 * (1213 / 88200) ∧
      (A4WedgeParity.box.b1 : ℝ) = 8 / 45 := by
    norm_num [A4WedgeParity.box, A4WedgeParity.parityMass]
  have hmass : ((A4WedgeParity.parityMass : ℚ) : ℝ) = 1213 / 88200 := by
    norm_num [A4WedgeParity.parityMass]
  have hcut : ((A4WedgeParity.parity.cutoff : ℚ) : ℝ) = 59 / 140 := by
    norm_num [A4WedgeParity.parity, A4WedgeParity.twoPath, Wedge.cutoff]
  have hlab : A4WedgeParity.parity.labels = 2 := rfl
  have : NeZero A4WedgeParity.parity.labels := ⟨by rw [hlab]; norm_num⟩
  have hlt := LabeledPath.lt_of_below (Φ := A4WedgeParity.parity) (ι := 1) hP
    (h420.mono fun n hn => dvd_trans (by rw [hlab]; norm_num) hn) (by rw [hcut]; norm_num) ha₀
    hβ (by linarith) (by rw [hcut]; linarith) isUnit_one
    (he.mono fun n hn => hn.trans (Int.cast_natCast _).symm)
    (hf.mono fun n hn => hn.trans (Int.cast_natCast _).symm)
    (by rw [hbox.1]; linarith) (by rw [hbox.2.1]; linarith) (by rw [hbox.2.2.1]; linarith)
    (by rw [hbox.2.2.2]; linarith)
    (fun χ y hy => inHost_twoPath hP ha₀ (by linarith) hp₀ hType hβ h2 (by norm_num)
      isUnit_one he (by norm_num [Wedge.cutoff]) (by rw [hbox.1]; linarith)
      (by rw [hbox.2.1]; linarith) (by rw [hbox.2.2.1]; linarith) (by rw [hbox.2.2.2]; linarith)
      (by rw [hmass]; linarith) hy)
    A4WedgeParity.parity_below
  rw [hcut] at hlt
  push_cast at hlt
  linarith

end Erdos361.A4
