module

public import Erdos361.Exact.ThirdJoinData
import Erdos361.Certificates.Row16FloorSmall.Sound
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Rows.Row16.FloorPrimeWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Saturated orders seven and nine on the upper order-seven ramp -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

open Certificates.Row16FloorSmall (FloorSupport floor_support_seven floor_support_nine)

/-- Outside zero, each occupied label costs at most three eighths
of the minimum scale, with one possible exception. Its direct target
word raises that allowance to `s - 1 / 6`. -/
theorem third_join_pair_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (D : SevenLateData U S P a s) (he : e = 7 ∨ e = 9)
    (hb₀ : b ≠ 0) (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ c ∈ C, LabelTail U S e c (sevenLateHeight a s)) : False := by
  classical
  have hsupport : FloorSupport C b := by
    rcases he with rfl | rfl
    · exact floor_support_seven hb₀ hC₀ hcard hmiss
    have hbv : b.val = 3 ∨ b.val = 6 := by
      obtain ⟨n, hn, hnb⟩ := (D.hS.and hb).exists
      have hval : b.val = n % 9 := by rw [← hnb, ZMod.val_natCast]
      have h3 := Nat.dvd_iff_mod_eq_zero.mp ((by decide : 3 ∣ 60).trans hn.1)
      have hbpos : b.val ≠ 0 := fun hz => hb₀ ((ZMod.val_eq_zero _).mp hz)
      omega
    exact floor_support_nine hbv hC₀ hcard hmiss
  obtain ⟨_, R, _, hRcard, hcover⟩ := hsupport
  have he₀ : 0 < e := by omega
  let _ : NeZero e := ⟨he₀.ne'⟩
  have hs : 0 ≤ s := by linarith [D.hl]
  have hH : 0 ≤ sevenLateHeight a s := by
    unfold sevenLateHeight
    exact add_nonneg (by linarith [D.hu]) (le_min (by linarith [D.ha]) (le_max_left _ _))
  have hH' : sevenLateHeight a s ≤ 1 - 2 * s + 3 * a / 4 :=
    add_le_add le_rfl (min_le_left _ _)
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  -- Reflection in the target removes every label in b - C.
  let F := C.image fun c => b - c
  let N := (Finset.univ.erase (0 : ZMod e)) \ F
  have hF : F ⊆ Finset.univ.erase (0 : ZMod e) := by
    intro r hr
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_erase.mpr ⟨sub_ne_zero.mpr ?_, Finset.mem_univ _⟩
    rintro rfl
    exact hmiss (by simpa using Finset.add_mem_add hc hC₀)
  have hN : N.card = e - 1 - C.card := by
    unfold N
    rw [Finset.card_sdiff_of_subset hF, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, Finset.card_image_of_injective C sub_right_injective]
  have hrepeat {r c : ZMod e} {k : ℕ} (hr : 0 < μ r) (hc : c ∈ C) (heq : c + k • r = b) :
      2 * s - 3 * a / 4 ≤ (k : ℝ) * lam r := by
    have hcost := labelCost_sum (h := k) (r := fun _ => r) (κ := fun _ => lam r)
      (fun _ => labelCost_of_leastScale D.hP.le_atTop hL hr)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hcost
    rw [show k • lam r = (k : ℝ) * lam r by simp [nsmul_eq_mul]] at hcost
    have hfill := labelTail_add_labelCost hH (htail c hc) hcost
    rw [heq] at hfill
    linarith only [one_le_of_labelTail_target D.hP hb hfill, hH']
  have hm₀ := labelMass_nonneg hL 0
  have hnear : 0 ≤ 3 * a / 8 := by linarith [D.ha]
  have hrare : 0 ≤ s - 1 / 6 - 3 * a / 8 := by linarith [D.hb, D.hl]
  have heach (r : ZMod e) : μ r ≤ (if r = 0 then μ 0 else 0) +
      (if r ∈ N then 3 * a / 8 else 0) + (if r ∈ R then s - 1 / 6 - 3 * a / 8 else 0) := by
    have hleft : 0 ≤ (if r = 0 then μ 0 else 0) := by split <;> first | assumption | exact le_rfl
    have hmid : 0 ≤ (if r ∈ N then 3 * a / 8 else 0) := by
      split <;> first | assumption | exact le_rfl
    have hright : 0 ≤ (if r ∈ R then s - 1 / 6 - 3 * a / 8 else 0) := by
      split <;> first | assumption | exact le_rfl
    by_cases hr₀ : r = 0
    · subst r
      rw [ite_eq_left (rfl : (0 : ZMod e) = 0)]
      linarith only [hmid, hright]
    by_cases hr : 0 < μ r
    · have hpack := labelPacking he₀ D.hP hs hL hr
      have hno (c : ZMod e) (hc : c ∈ C) (hw : c + r = b) : False := by
        have hcost := hrepeat (k := 1) hr hc (by simpa only [one_nsmul] using hw)
        norm_num at hcost
        linarith only [hcost, hpack.1, hr, D.hb, D.hl]
      have hn : r ∈ N := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hr₀, Finset.mem_univ _⟩, ?_⟩
        intro h
        obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp h
        exact hno c hc (by rw [← heq, add_sub_cancel])
      rw [ite_eq_left hn]
      rcases hcover r hr₀ with ⟨c, hc, hw⟩ | ⟨_, c, hc, hw⟩ |
        ⟨hR, ⟨g, _, hg, c, hc, hw⟩, h, hh₀, hh₁, hd⟩
      · exact (hno c hc hw).elim
      · have hcost := hrepeat hr hc hw
        norm_num at hcost
        linarith only [hcost, hpack.1, hleft, hright]
      · have hg' : (g : ℝ) ≤ 4 := by exact_mod_cast hg
        have hlo : 5 / 12 - s ≤ lam r := by
          linarith only [hrepeat hr hc hw, D.hb, D.hl,
            mul_le_mul_of_nonneg_right hg' (D.ha.trans hpack.2)]
        have hdir : ∀ᶠ n : ℕ in U, (n : ZMod e) = h • r := hb.mono fun _ hn => hn.trans hd.symm
        have hwid := Row16.direct_label_width D.hP hs (by omega : 2 ≤ h) hL hr hdir
        have hh₂ : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
        have hh₄ : (4 : ℝ) ≤ h := by exact_mod_cast hh₀
        have hh₆ : (h : ℝ) ≤ 6 := by exact_mod_cast hh₁
        have hHi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hh₄
        have hLo := one_div_le_one_div_of_le hh₂ hh₆
        have hcap : μ r ≤ s - 1 / 6 := hwid.trans (max_le (by linarith only [hLo])
          (by linarith only [hHi, hlo]))
        rw [ite_eq_left hR]
        linarith only [hcap, hleft]
    · linarith only [le_of_not_gt hr, hleft, hmid, hright]
  have hsumNear : (∑ r : ZMod e, if r ∈ N then 3 * a / 8 else 0) =
      (N.card : ℝ) * (3 * a / 8) := by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun r => r ∈ N) = N by ext; simp,
      Finset.sum_const, nsmul_eq_mul]
  have hsumRare : (∑ r : ZMod e, if r ∈ R then s - 1 / 6 - 3 * a / 8 else 0) =
      (R.card : ℝ) * (s - 1 / 6 - 3 * a / 8) := by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun r => r ∈ R) = R by ext; simp,
      Finset.sum_const, nsmul_eq_mul]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun r _ => heach r)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    hsumNear, hsumRare, sum_labelMass D.hP.toIsProfile hL, D.hm] at hsum
  have hR := mul_le_mul_of_nonneg_right (show (R.card : ℝ) ≤ 1 by exact_mod_cast hRcard) hrare
  have hzero := labelMass_le_width he₀ D.hP hs hL 0
  rw [max_eq_right (by linarith [D.hb, D.hl] : 0 ≤ s - a)] at hzero
  rcases he with rfl | rfl
  · rw [show N.card = 3 by omega] at hsum
    norm_num at hsum
    linarith only [hsum, hR, hzero, D.h7 μ lam hL]
  · rw [show N.card = 4 by omega] at hsum
    norm_num at hsum
    linarith only [hsum, hR, hzero, D.hb, D.hl]

end Erdos361.Reciprocal
