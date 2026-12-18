module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row24.PackingPrefix
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Exact.FourLargeDouble
import Erdos361.Exact.RampMoreDouble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minimum scales on the middle order-five interval

The third and fourth Lev intervals exclude all but one equality case.
At seven sixteenths doubling leaves zero mass through one quarter.
Two reflections then contradict the mass at the cutoff.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row24 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c : ℝ}

/-- Reflect first about half the complement of the top member. Some member
then lies between 5/16 and 23/64, leaving too little room at the top. -/
private theorem order_five_middle_tie (hP : StandingProfile U S P a)
    (ha : 1 / 8 ≤ a) (hm : P (7 / 16) = 1 / 8) (D : PackingPrefix U S P a (7 / 16))
    (hb : D.b = 7 / 16) (hd : D.d = 1) (hk : D.k = 2) : False := by
  have hspan := D.span
  norm_num [hb, hd, hk] at hspan
  have htop := D.top_limit
  rw [hb] at htop
  have hw : Tendsto (fun n => ((D.top n - leastPositive (S n) : ℕ) : ℝ) / n)
      U (𝓝 (7 / 16 - a)) := by
    apply (htop.sub hP.scale).congr'
    filter_upwards [D.members] with n hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hn.2.2 hn.1)).2, sub_div]
  have hdouble := four_large_double (s := 7 / 16) hP (by norm_num) (by linarith)
    (by linarith) hw (by
      filter_upwards [D.members, D.step_const] with n hn hs
      exact ⟨hn.1, hn.2.1, hn.2.2, hs.trans hd⟩)
  have href := T3.profile_sub_le_of_reflect (j := 0) (β := 2 * (7 / 16)) hP
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) (by norm_num)
  have hzero : P (1 / 4) ≤ 0 := by
    have hbase := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ ha
    linarith [profile_monotone hP.toIsProfile (show 1 / 4 ≤ 2 * a by linarith)]
  have ht := T3.profile_sub_le_of_reflect_mem (β := 5 / 16) hP
    (D.members.mono fun _ hn => (mem_prefixMembers.mp hn.2.1).2) htop
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (by norm_num)
  have hmass : P (5 / 16) < P (23 / 64) := by
    linarith [profile_sub_le hP.toIsProfile (by norm_num : (23 : ℝ) / 64 ≤ 7 / 16)]
  obtain ⟨y, Y, hlo, hhi, hy, hY⟩ := T3.exists_member_of_lt hP (by norm_num) (by norm_num) hmass
  have hpair := T3.profile_sub_le_of_reflect_mem (β := 7 / 16) hP hy hY
    (by linarith : 0 < 9 / 16 - Y) (by linarith) (by linarith)
  linarith [profile_monotone hP.toIsProfile (show 9 / 16 - Y ≤ 1 / 4 by linarith)]

/-- If the minimum is at least the ramp mass, the full prefix has step
times Lev parameter at most two. Its top scale is forced by the ramp. -/
theorem order_five_middle_large (hP : StandingProfile U S P a) (h6 : ∀ᶠ n in U, 6 ∣ n)
    (hl : 9 / 22 < c) (hu : c ≤ 7 / 16) (hm : P c = (2 * c - 1 / 4) / 5) :
    a < P c := by
  by_contra! ha
  have hp : 0 < P c := by linarith
  obtain ⟨D⟩ := exists_packingPrefix hP (by linarith : 0 ≤ c) hp
  have hb : D.b = c := by
    have h := profile_monotone hP.toIsProfile (le_max_left D.b (1 / 3))
    rw [← D.mass_eq] at h
    have hcap := ramp_more_cap hP h6 (le_max_right D.b (1 / 3))
      (max_le (by linarith [D.b_le]) (by norm_num))
    rcases max_choice D.b (1 / 3) with h' | h' <;> linarith [D.b_le]
  have hspan := D.span
  have hwide := D.span_hi
  have hdk : D.d * D.k < 3 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ D.d * (D.k : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hp.le]
  have hd₂ := (Nat.le_mul_of_pos_right D.d D.k_pos).trans_lt hdk
  have hk₂ := (Nat.le_mul_of_pos_left D.k D.d_pos).trans_lt hdk
  have hd : D.d = 1 ∨ D.d = 2 := by have := D.d_pos; omega
  have hd6 : D.d ∣ 6 := by rcases hd with h | h <;> rw [h] <;> decide
  have hdn := h6.mono fun _ hn => hd6.trans hn
  have hcases : D.d = 1 ∧ D.k = 1 ∨ D.d = 2 ∧ D.k = 1 ∨ D.d = 1 ∧ D.k = 2 := by
    have hk := D.k_pos
    rcases hd with h | h <;> rw [h] at hdk <;> omega
  rcases hcases with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  · apply D.toPrefixDonor.no_straddle_of_dvd hP (h := 3) (by omega) (by simp [hd]) hdn
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hspan hwide ⊢
    constructor <;> linarith
  · apply D.toPrefixDonor.no_straddle_of_dvd hP (h := 4) (by omega) (by simp [hd]) hdn
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk] at hspan ⊢
    constructor <;> linarith
  · rcases hu.eq_or_lt with rfl | h
    · exact order_five_middle_tie hP (by linarith) (by linarith) D hb hd hk
    apply D.toPrefixDonor.no_straddle_of_dvd hP (h := 4) (by omega) (by simp [hd]) hdn
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
    constructor <;> linarith

end Erdos361.Reciprocal
