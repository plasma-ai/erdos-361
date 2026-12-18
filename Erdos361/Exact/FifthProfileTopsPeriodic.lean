module

public import Erdos361.Exact.FifthProfileData
public import Erdos361.UpperBound.Outer.LowBands.Band5Join
import Erdos361.Exact.FifthProfileShiftDividing
import Erdos361.Exact.FifthProfileTopsPeriodicEight
import Erdos361.Exact.FifthProfileTopsPeriodicNine
import Erdos361.Exact.FifthProfileTopsPeriodicPhysical
import Erdos361.Exact.FifthProfileTopsPeriodicTwelve
import all Erdos361.UpperBound.Outer.LowBands.Band5PeriodicEleven
import all Erdos361.UpperBound.Outer.LowBands.Band5PeriodicTwelve
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Shared.Triples

/-! # Proper shifted quotients at the fifth join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {d e : ℕ} {r : ZMod d}

/-- Competitive rows with a proper shifted quotient have just two
labels at a missing order eight or nine. -/
theorem fifth_profile_tops_periodic (D : FifthProfileData U S P a s)
    (hg : FifthGcd U S (4 / 21)) (ha : a ≤ 5 / 42) (hc : Band5ShiftedCase U S d e r)
    (hd : d < 28) (hlt : e < d) : FifthProfileTwo U S := by
  classical
  have he : 0 < e := lt_of_lt_of_le (by decide : 0 < 6) hc.quotient_ge
  have hmiss := hc.fiber.mono fun _ h => h.2.2.1
  have hdiv := hc.row.mono fun _ h => h.1
  have hsparse (h : ∀ᶠ n : ℕ in U, ¬ e ∣ n) :
      ∀ᶠ n in U, e ∣ leastPositive (S n) ∧ ∀ c : ZMod e,
        2 * (windowFiber (S n) (leastPositive (S n)) e ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
          leastPositive (S n) / e := by
    filter_upwards [hdiv, hc.sparse e he hlt, h] with n hn hf hne
    exact ⟨hn, hf hn hne⟩
  obtain ⟨m, hm⟩ := hc.quotient_dvd
  have hproper := hc.proper_order hlt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hproper
  rcases hproper with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fifth_profile_shift_six D hg ha hc
  · rcases U.em fun n : ℕ => 8 ∣ n with h8 | h8
    · exact fifth_profile_shift_dividing D hg ha hc (Or.inl rfl) h8
    exact fifth_profile_tops_periodic_eight D hg ha hc h8
  · rcases U.em fun n : ℕ => 9 ∣ n with h9 | h9
    · exact fifth_profile_shift_dividing D hg ha hc (Or.inr rfl) h9
    exact fifth_profile_tops_periodic_nine D hg ha hc hlt h9
  · exfalso
    have hdl : d ∣ Nat.lcm 420 11 := by rw [show d = 22 by omega]; decide
    have h11 : ∀ᶠ n : ℕ in U, ¬ 11 ∣ n := (D.hd.and hmiss).mono fun _ ⟨hn, hdn⟩ h11 =>
      hdn (hdl.trans (Nat.lcm_dvd hn h11))
    obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
      fun n => rowResidues (S n) 11 ⌊(4 / 21 : ℝ) * n⌋₊
    obtain ⟨n, hn, -, -, hS, hW⟩ := (hA.and hc.row).exists
    rw [hn] at hS hW
    refine fifth_profile_sparse_exclude D ha hS (by decide) (by have := hS.card; omega)
      ?_ hA (hsparse h11)
    intro h4
    obtain ⟨i, j, k, -, -, -, hij, -, -, hA', hii, hjj, -⟩ :=
      band5_eleven_paired_of_support hS.zero_mem h4 hW
    right
    refine Finset.one_lt_card.mpr ⟨i, ?_, j, ?_, hij⟩
    · exact Finset.mem_filter.mpr ⟨by simp [hA'], hii⟩
    · exact Finset.mem_filter.mpr ⟨by simp [hA'], hjj⟩
  · exfalso
    rcases sparse_or_exists_halfFull U S (4 / 21) 12 with h | ⟨c, hf⟩
    · obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
        fun n => rowResidues (S n) 12 ⌊(4 / 21 : ℝ) * n⌋₊
      obtain ⟨n, hn, hn420, -, hr, hS, hW⟩ := (hA.and (D.hd.and hc.row)).exists
      rw [hn] at hr hS hW
      rw [(ZMod.natCast_eq_zero_iff n 12).mpr ((by decide : 12 ∣ 420).trans hn420), zero_sub] at hW
      refine fifth_profile_sparse_exclude D ha hS (by decide) (by have := hS.card; omega)
        ?_ hA (hdiv.and h)
      intro h4
      obtain ⟨Z, hZ, hz⟩ := band5_twelve_double_set hS.zero_mem h4 hr hW
      right
      rw [← hZ]
      exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr (hz i hi))
    · exact fifth_profile_tops_periodic_twelve D ha hc hlt hf
  · exfalso
    have hdl : d ∣ Nat.lcm 420 13 := by rw [show d = 26 by omega]; decide
    have h13 : ∀ᶠ n : ℕ in U, ¬ 13 ∣ n := (D.hd.and hmiss).mono fun _ ⟨hn, hdn⟩ h13 =>
      hdn (hdl.trans (Nat.lcm_dvd hn h13))
    obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
      fun n => rowResidues (S n) 13 ⌊(4 / 21 : ℝ) * n⌋₊
    obtain ⟨n, hn, -, -, hS, -⟩ := (hA.and hc.row).exists
    rw [hn] at hS
    exact fifth_profile_sparse_exclude D ha hS (by decide) (by have := hS.card; omega)
      (fun _ => Or.inl le_rfl) hA (hsparse h13)
  · omega
  · omega
  · omega

end Erdos361.Reciprocal
