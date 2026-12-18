module

public import Erdos361.Certificates.SmallScale.Rows
public import Erdos361.UpperBound.General.Labels
import all Erdos361.UpperBound.Rows.Row0.SmallConductors
import Erdos361.UpperBound.General.LabelRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two smallest conductor orders at the fourth join

At order eight the two pairs of odd labels save strictly. At order
nine only one nonzero label can survive. Its sixfold constraint
forces full mass at zero and fixes its own least position.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row0

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem eight_false (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n : ℕ in U, 4 ∣ n) (hmass : P (7 / 30) = 1 / 30)
    (hC : LabelTail U S 8 0 (1 / 4)) : False := by
  obtain ⟨b, hb⟩ := eventually_targetLabel U 8
  have hb₀ : b ≠ 0 := by
    intro hb₀
    subst b
    have h := one_le_of_labelTail_target hP hb hC
    norm_num at h
  have hbcast : (b.cast : ZMod 4) = 0 := by
    obtain ⟨n, hbn, hdn⟩ := (hb.and hdiv).exists
    rw [← hbn, ZMod.cast_natCast (by decide : 4 ∣ 8)]
    exact (ZMod.natCast_eq_zero_iff n 4).mpr hdn
  have hb₄ : b = 4 := by
    have hcases : ∀ b : ZMod 8, b ≠ 0 → (b.cast : ZMod 4) = 0 → b = 4 := by decide +kernel
    exact hcases b hb₀ hbcast
  subst b
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (s := 7 / 30) (by norm_num) 8
  obtain ⟨τ, hτ₀, hτC, hτtail, hzero⟩ :=
    exists_zeroOnset hP hL (by decide) (by norm_num) (by norm_num) hC
  have hs : (0 : ℝ) ≤ 7 / 30 := by norm_num
  have hμ := labelMass_nonneg hL
  have hone (r : ZMod 8) (hr : r = 4) : μ r = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) (hμ r)
    exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 1)
      (by norm_num; linarith) (fun _ => r) (by simp [hr]) fun _ => hpos
  have htwo (r : ZMod 8) (hr : r + r = 4) : μ r = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) (hμ r)
    exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 2)
      (by norm_num; linarith) (fun _ => r) (by rw [Fin.sum_univ_two]; exact hr) fun _ => hpos
  have hpair (r t : ZMod 8) (hrt : r + t = 4) : ¬ (0 < μ r ∧ 0 < μ t) := by
    rintro ⟨hrpos, htpos⟩
    exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 2)
      (by norm_num; linarith) ![r, t] (by simpa [Fin.sum_univ_two] using hrt)
      (by intro i; fin_cases i <;> assumption)
  have hfour (r : ZMod 8) (hr : 4 • r = 4) (hpos : 0 < μ r) : μ r ≤ 7 / 30 - (1 - τ) / 4 := by
    have hleast := labelLeastRow hP hL hb hpos hτ₀ (k := 4)
      (by simpa only [hr, sub_self] using hτtail)
    have hpack := (labelPacking (by decide) hP hs hL hpos).1
    push_cast at hleast
    linarith
  have hodd (r t : ZMod 8) (hrt : r + t = 4) (hr : 4 • r = 4) (ht : 4 • t = 4) :
      μ r + μ t ≤ max 0 (7 / 30 - (1 - τ) / 4) := by
    have hm := le_max_right 0 (7 / 30 - (1 - τ) / 4)
    have hm₀ := le_max_left 0 (7 / 30 - (1 - τ) / 4)
    by_cases hrpos : 0 < μ r
    · have htzero : μ t ≤ 0 := le_of_not_gt fun htpos => hpair r t hrt ⟨hrpos, htpos⟩
      linarith [hfour r hr hrpos]
    · by_cases htpos : 0 < μ t
      · linarith [hfour t ht htpos, le_of_not_gt hrpos]
      · linarith [le_of_not_gt hrpos, le_of_not_gt htpos]
  have h13 := hodd 1 3 (by decide) (by decide) (by decide)
  have h57 := hodd 5 7 (by decide) (by decide) (by decide)
  have h2 := htwo 2 (by decide)
  have h4 := hone 4 rfl
  have h6 := htwo 6 (by decide)
  have htotal := sum_labelMass hP.toIsProfile hL
  have huniv : (Finset.univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide +kernel
  rw [huniv] at htotal
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at htotal
  push_cast at htotal
  rcases le_total (7 / 30 - τ / 2) ((1 / 4 : ℝ) / 2) with h | h
  · rw [max_eq_right h] at hzero
    rcases le_total 0 (7 / 30 - (1 - τ) / 4) with hn | hn
    · rw [max_eq_right hn] at h13 h57
      linarith
    · rw [max_eq_left hn] at h13 h57
      linarith
  · rw [max_eq_left h] at hzero
    rcases le_total 0 (7 / 30 - (1 - τ) / 4) with hn | hn
    · rw [max_eq_right hn] at h13 h57
      linarith
    · rw [max_eq_left hn] at h13 h57
      linarith

private theorem nine_shape (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n : ℕ in U, 3 ∣ n) (hmass : P (7 / 30) = 1 / 30)
    (hC : LabelTail U S 9 0 (7 / 25)) :
    (∀ᶠ n in U, ¬ 9 ∣ n) ∧ ∃ μ lam : ZMod 9 → ℝ, LabelProfile U S (7 / 30) 9 μ lam ∧
      μ 0 = 7 / 30 ∧ ∃ r : ZMod 9, IsUnit r ∧ (∀ᶠ n : ℕ in U, (n : ZMod 9) = 6 * r) ∧
        μ r = 7 / 30 - 1 / 6 ∧ lam r = 1 / 6 := by
  obtain ⟨b, hb⟩ := eventually_targetLabel U 9
  have hb₀ : b ≠ 0 := by
    intro hb₀
    subst b
    have h := one_le_of_labelTail_target hP hb hC
    norm_num at h
  have hbcast : (b.cast : ZMod 3) = 0 := by
    obtain ⟨n, hbn, hdn⟩ := (hb.and hdiv).exists
    rw [← hbn, ZMod.cast_natCast (by decide : 3 ∣ 9)]
    exact (ZMod.natCast_eq_zero_iff n 3).mpr hdn
  have hb₃₆ : b = 3 ∨ b = 6 := by
    have hcases : ∀ b : ZMod 9, b ≠ 0 → (b.cast : ZMod 3) = 0 → b = 3 ∨ b = 6 := by
      decide +kernel
    exact hcases b hb₀ hbcast
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (s := 7 / 30) (by norm_num) 9
  obtain ⟨τ, hτ₀, hτC, hτtail, hzero⟩ :=
    exists_zeroOnset hP hL (by decide) (by norm_num) (by norm_num) hC
  have hs : (0 : ℝ) ≤ 7 / 30 := by norm_num
  have hμ := labelMass_nonneg hL
  have hshort (r : ZMod 9) (hr : r = b ∨ r + r = b ∨ r + r + r = b) : μ r = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) (hμ r)
    rcases hr with hr | hr | hr
    · exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 1)
        (by norm_num; linarith) (fun _ => r) (by simp [hr]) fun _ => hpos
    · exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 2)
        (by norm_num; linarith) (fun _ => r) (by rw [Fin.sum_univ_two]; exact hr) fun _ => hpos
    · exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 3)
        (by norm_num; linarith) (fun _ => r) (by rw [Fin.sum_univ_three]; exact hr)
        fun _ => hpos
  have hpair (x y : ZMod 9) (hxy : x + x + y = b) : ¬ (0 < μ x ∧ 0 < μ y) := by
    rintro ⟨hxpos, hypos⟩
    exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 3)
      (by norm_num; linarith) ![x, x, y] (by simpa [Fin.sum_univ_three] using hxy)
      (by intro i; fin_cases i <;> assumption)
  have hlabel (r : ZMod 9) (hr : r ≠ 0) (hp : 0 < μ r) : IsUnit r ∧ 6 • r = b := by
    have hcases : ∀ b r : ZMod 9, (b = 3 ∨ b = 6) → r ≠ 0 →
        ¬(r = b ∨ r + r = b ∨ r + r + r = b) → Nat.Coprime r.val 9 ∧ 6 • r = b := by
      decide +kernel
    obtain ⟨hu, he⟩ := hcases b r hb₃₆ hr (fun h => hp.ne' (hshort r h))
    exact ⟨by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime r.val 9).mpr hu, he⟩
  have htotal := sum_labelMass hP.toIsProfile hL
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod 9)), hmass] at htotal
  push_cast at htotal
  have hzero' : μ 0 ≤ 7 / 30 := hzero.trans (max_le (by linarith) (by norm_num))
  have hpos : 0 < ∑ r ∈ Finset.univ.erase (0 : ZMod 9), μ r := by linarith
  obtain ⟨r, hr, hrpos⟩ : ∃ r ∈ Finset.univ.erase (0 : ZMod 9), 0 < μ r := by
    by_contra! h
    exact hpos.not_ge (Finset.sum_nonpos h)
  obtain ⟨hunit, hreach⟩ := hlabel r (Finset.mem_erase.mp hr).1 hrpos
  have hsingle : ∑ t ∈ Finset.univ.erase (0 : ZMod 9), μ t = μ r := by
    refine Finset.sum_eq_single_of_mem r hr ?_
    intro t ht hne
    refine le_antisymm (le_of_not_gt fun htpos => ?_) (hμ t)
    have hreach' := (hlabel t (Finset.mem_erase.mp ht).1 htpos).2
    have hcases : ∀ r t : ZMod 9, t ≠ r → 6 • r ≠ 0 → 6 • r = 6 • t →
        r + r + t = 6 • r ∨ t + t + r = 6 • r := by decide +kernel
    have h := hcases r t hne (by rwa [hreach]) (hreach.trans hreach'.symm)
    rw [hreach] at h
    exact h.elim (fun h => hpair r t h ⟨hrpos, htpos⟩) (fun h => hpair t r h ⟨htpos, hrpos⟩)
  rw [hsingle] at htotal
  have hleast := labelLeastRow hP hL hb hrpos hτ₀ (k := 6)
    (by simpa only [hreach, sub_self] using hτtail)
  have hpack := (labelPacking (by decide) hP hs hL hrpos).1
  push_cast at hleast
  have hzero'' : μ 0 ≤ 7 / 30 - τ / 2 := by
    rcases le_total (7 / 30 - τ / 2) ((7 / 25 : ℝ) / 2) with h | h
    · rw [max_eq_right h] at hzero
      linarith only [hzero, htotal, hleast, hpack, hτC]
    · rwa [max_eq_left h] at hzero
  have hfull : μ 0 = 7 / 30 := by linarith
  have hτ : τ = 0 := by linarith
  refine ⟨hb.mono fun n hn hd => hb₀ (hn.symm.trans ((ZMod.natCast_eq_zero_iff n 9).mpr hd)),
    μ, lam, hL, hfull, r, hunit, ?_, by linarith, by linarith⟩
  rw [show 6 * r = b by simpa [nsmul_eq_mul] using hreach]
  exact hb

/-- Of the two smallest conductor orders, only nine can attain the
fourth join. The extra label is a unit of least scale one sixth. -/
theorem fourth_profile_zero_conductor_small (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n) (hm : P (7 / 30) = 1 / 30)
    {e : ℕ} {c : ℚ} (hc : Certificates.SmallScale.conductor e = some c)
    (ht : LabelTail U S e 0 (c : ℝ)) (he : e = 8 ∨ e = 9) :
    (∀ᶠ n in U, ¬ 9 ∣ n) ∧ ∃ μ lam : ZMod 9 → ℝ, LabelProfile U S (7 / 30) 9 μ lam ∧
      μ 0 = 7 / 30 ∧ ∃ r : ZMod 9, IsUnit r ∧ (∀ᶠ n : ℕ in U, (n : ZMod 9) = 6 * r) ∧
        μ r = 7 / 30 - 1 / 6 ∧ lam r = 1 / 6 := by
  rcases he with rfl | rfl
  · have hc' : c = 1 / 4 := Option.some.inj hc.symm
    rw [hc'] at ht
    push_cast at ht
    exact (eight_false hP (hdiv.mono fun _ h => (by decide : 4 ∣ 60060).trans h) hm ht).elim
  · have hc' : c = 7 / 25 := Option.some.inj hc.symm
    rw [hc'] at ht
    push_cast at ht
    exact nine_shape hP (hdiv.mono fun _ h => (by decide : 3 ∣ 60060).trans h) hm ht

end Erdos361.Reciprocal
