module

public import Erdos361.UpperBound.Rows.Row6.O1Donor
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Rows.Row6.O1Growth
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Twofold growth of the O1 donor -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A donor of Lev parameter at least two gives three times its mass after doubling,
including when its normalized span equals twice its mass. -/
theorem o1_growth_two (hP : StandingProfile U S P a) (D : O1Donor U S P a) (hk : 2 ≤ D.k) :
    3 * P (37 / 84 - 4 * a) ≤ P (2 * (37 / 84 - 4 * a)) - P (2 * a) := by
  let c : ℝ := 37 / 84 - 4 * a
  let X := o1DonorMembers S a
  let lo (n : ℕ) := leastPositive (S n)
  let L (n : ℕ) := (D.hi n - lo n) / D.d
  have hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P c)) := by
    simpa [X, c, o1DonorMembers, card_prefixMembers, prefixDensity] using hP.tendsto c
  have hspan : Tendsto (fun n => ((D.hi n - lo n : ℕ) : ℝ) / n) U (𝓝 (D.b - a)) := by
    refine (D.top_limit.sub hP.scale).congr' ?_
    filter_upwards [D.members] with n hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hn.2.2 hn.1)).2, sub_div]
  have hlarge := eventually_block_large hP.le_atTop hmass D.mass_pos hspan
  have hblock : ∀ᶠ n in U, D.d * L n = D.hi n - lo n ∧
      min (3 * (X n).card - 3) ((X n).card + L n) ≤ ((2 : ℕ) • X n).card := by
    filter_upwards [D.members, D.type_const, hlarge] with n hn hstep hN
    obtain ⟨_, hlen, _, _, _, _, _, hdouble⟩ :=
      levBlock hn.1 hn.2.1 hn.2.2 hN.2.1 hstep.1 (L := L n) rfl
    exact ⟨hlen, by simpa only [two_nsmul] using hdouble⟩
  have hd : (0 : ℝ) < D.d := by exact_mod_cast D.d_pos
  have hwidth : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 ((D.b - a) / D.d)) := by
    refine (hspan.div_const (D.d : ℝ)).congr' ?_
    filter_upwards [hblock] with n hn
    have hlen : ((D.hi n - lo n : ℕ) : ℝ) / D.d = (L n : ℝ) := by
      apply (div_eq_iff hd.ne').mpr
      rw [← Nat.cast_mul, mul_comm (L n), hn.1]
    change ((D.hi n - lo n : ℕ) : ℝ) / n / D.d = _
    rw [div_right_comm, hlen]
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).mono_left hP.le_atTop
  have hlim := ((hmass.const_mul 3).sub herr).min (hmass.add hwidth)
  rw [sub_zero] at hlim
  have hev : ∀ᶠ n in U, (∀ z ∈ X n, z ∈ S n) ∧ lo n ∈ X n ∧
      X n ⊆ Finset.Icc (lo n) (D.hi n) :=
    D.members.mono fun _ hn => ⟨fun _ hz => (mem_prefixMembers.mp hz).2, hn.1, hn.2.2⟩
  have hresult := o1_growth_of_card_lower (e := 0) hP D.b_le D.top_limit hev 2 hlim (by
    filter_upwards [hblock, hlarge] with n hn hN
    have hN' : 3 ≤ 3 * (X n).card := by omega
    have hcount : ((min (3 * (X n).card - 3) ((X n).card + L n) : ℕ) : ℝ) ≤
        (((2 : ℕ) • X n).card : ℝ) := by exact_mod_cast hn.2
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [zero_div, add_zero]
    refine le_trans ?_ (div_le_div_of_nonneg_right hcount hn')
    rw [Nat.cast_min, ← min_div_div_right hn']
    simp only [Nat.cast_add, Nat.cast_sub hN', Nat.cast_mul, Nat.cast_ofNat, add_div, sub_div,
      mul_div_assoc, le_refl])
  have hk' : (2 : ℝ) ≤ D.k := by exact_mod_cast hk
  have hspan' : (2 : ℝ) * P c ≤ (D.b - a) / D.d := by
    apply (le_div_iff₀ hd).mpr
    calc
      2 * P c * (D.d : ℝ) = (D.d : ℝ) * 2 * P c := by ring
      _ ≤ (D.d : ℝ) * D.k * P c := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk' hd.le) D.mass_pos.le
      _ ≤ D.b - a := D.span_lo
  rw [min_eq_left (by linarith only [hspan'] : 3 * P c ≤ P c + (D.b - a) / D.d)] at hresult
  simpa only [Nat.cast_ofNat, c] using hresult

end Erdos361.Row6
