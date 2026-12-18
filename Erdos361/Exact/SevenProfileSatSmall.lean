module

public import Erdos361.UpperBound.Rows.Row16.FloorPrimeWidth
public import Erdos361.UpperBound.Rows.Row16.FloorTrimGeometry
import Erdos361.Certificates.Row16FloorSmall.Sound
import Erdos361.UpperBound.General.LabelRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Strict mass loss at saturated orders seven and nine -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361.Reciprocal

open Row16

open Certificates.Row16FloorSmall (FloorSupport floor_support_seven floor_support_nine)

private theorem seven_small_score {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} [NeZero e] {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (he : e = 7 ∨ e = 9) (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 256 / 825)
    (ha₁ : a ≤ 17 / 200) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * s + floorTrimLoss s a))
    (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (hSupport : FloorSupport C b)
    (h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 < s) :
    P s < (2 * s - 1 / 6) / 7 := by
  classical
  let δ := floorTrimLoss s a
  let ell := 2 * s - δ
  have he₀ : 0 < e := NeZero.pos e
  have hs : 0 ≤ s := by linarith only [hs₀]
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
  have hδ₀ : 0 ≤ δ := le_max_left _ _
  have hδ₁ : δ ≤ a / 2 := max_le (by linarith only [ha]) (min_le_left _ _)
  have hH : 0 ≤ 1 - 2 * s + δ := by linarith only [hs₁, hδ₀]
  have hsa : 0 ≤ s - a := by linarith only [hs₀, ha₁]
  have hR : 0 ≤ s - 1 / 6 := by linarith only [hs₀]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  obtain ⟨_, R, _, hRcard, hcover⟩ := hSupport
  -- A positive companion cannot belong to the translated set b - C.
  let F := C.image fun c => b - c
  let N := (Finset.univ.erase (0 : ZMod e)) \ F
  have hF : F ⊆ Finset.univ.erase (0 : ZMod e) := by
    intro r hr
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    refine Finset.mem_erase.mpr ⟨sub_ne_zero.mpr ?_, Finset.mem_univ _⟩
    intro hbc
    rw [← hbc] at hc
    exact hmiss (Finset.mem_add.mpr ⟨b, hc, 0, hC₀, add_zero _⟩)
  have hN : N.card = e - 1 - C.card := by
    unfold N
    rw [Finset.card_sdiff_of_subset hF, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card, Finset.card_image_of_injective C sub_right_injective]
  have hRepeat {r c : ZMod e} {k : ℕ} (hr : 0 < μ r) (hc : c ∈ C) (heq : c + k • r = b) :
      ell ≤ (k : ℝ) * lam r := by
    have hcost := labelCost_sum (h := k) (r := fun _ => r) (κ := fun _ => lam r)
      (fun _ => labelCost_of_leastScale hP.le_atTop hL hr)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hcost
    rw [show k • lam r = (k : ℝ) * lam r by simp [nsmul_eq_mul]] at hcost
    have hfill := labelTail_add_labelCost hH (htail c hc) hcost
    rw [heq] at hfill
    have hn := one_le_of_labelTail_target hP hb hfill
    dsimp only [ell]
    linarith only [hn]
  have hzero := labelMass_le_width he₀ hP hs hL 0
  rw [max_eq_right hsa] at hzero
  have hm₀ := labelMass_nonneg hL 0
  have hEach (r : ZMod e) : μ r ≤ (if r = 0 then μ 0 else 0) +
      (if r ∈ N then a / 4 else 0) + (if r ∈ R then s - 1 / 6 else 0) := by
    have hleft : 0 ≤ (if r = 0 then μ 0 else 0) := by split <;> positivity
    have hmid : 0 ≤ (if r ∈ N then a / 4 else 0) := by split <;> positivity
    have hright : 0 ≤ (if r ∈ R then s - 1 / 6 else 0) := by split <;> positivity
    by_cases hr₀ : r = 0
    · subst r
      rw [ite_eq_left (rfl : (0 : ZMod e) = 0)]
      linarith only [hmid, hright]
    by_cases hr : 0 < μ r
    · have hpack := labelPacking he₀ hP hs hL hr
      have hno (c : ZMod e) (hc : c ∈ C) (hw : c + r = b) : False := by
        have hcost := hRepeat (k := 1) hr hc (by simpa only [one_nsmul] using hw)
        norm_num at hcost
        dsimp only [ell] at hcost
        linarith only [hcost, hpack.1, hr, hδ₁, ha₁, hs₀]
      have hn : r ∈ N := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hr₀, Finset.mem_univ _⟩, ?_⟩
        intro hF
        obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hF
        exact hno c hc (by rw [← heq, add_sub_cancel])
      rcases hcover r hr₀ with ⟨c, hc, hw⟩ | ⟨_, c, hc, hw⟩ |
        ⟨hrare, ⟨g, _, hg₁, c, hc, hw⟩, h, hh₀, hh₁, hd⟩
      · exact (hno c hc hw).elim
      · have hcost := hRepeat hr hc hw
        norm_num at hcost
        dsimp only [ell] at hcost
        rw [ite_eq_left hn]
        linarith only [hcost, hpack.1, hδ₁, hleft, hright]
      · have hgR : (g : ℝ) ≤ 4 := by exact_mod_cast hg₁
        have hcost := hRepeat hr hc hw
        have hprod := mul_le_mul_of_nonneg_right hgR (ha.trans hpack.2)
        dsimp only [ell] at hcost
        have hy : 5 / 12 - s ≤ lam r := by
          linarith only [hcost, hprod, hδ₁, ha₁, hs₀]
        have hdir : ∀ᶠ n : ℕ in U, (n : ZMod e) = h • r := hb.mono fun _ hn => hn.trans hd.symm
        have hwid := direct_label_width hP hs (by omega : 2 ≤ h) hL hr hdir
        have hh₂ : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
        have hh₄ : (4 : ℝ) ≤ h := by exact_mod_cast hh₀
        have hh₆ : (h : ℝ) ≤ 6 := by exact_mod_cast hh₁
        have hHi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hh₄
        have hLo := one_div_le_one_div_of_le hh₂ hh₆
        have hRare : μ r ≤ s - 1 / 6 := hwid.trans (max_le (by linarith only [hLo])
          (by linarith only [hHi, hy]))
        rw [ite_eq_left hrare]
        linarith only [hRare, hleft, hmid]
    · linarith only [le_of_not_gt hr, hleft, hmid, hright]
  have hsumNear : (∑ r : ZMod e, if r ∈ N then a / 4 else 0) = (N.card : ℝ) * (a / 4) := by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun r => r ∈ N) = N by ext; simp,
      Finset.sum_const, nsmul_eq_mul]
  have hsumRare : (∑ r : ZMod e, if r ∈ R then s - 1 / 6 else 0) = (R.card : ℝ) * (s - 1 / 6) := by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun r => r ∈ R) = R by ext; simp,
      Finset.sum_const, nsmul_eq_mul]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod e))) (fun r _ => hEach r)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    hsumNear, hsumRare, sum_labelMass hP.toIsProfile hL] at hsum
  have hRare : (R.card : ℝ) * (s - 1 / 6) ≤ 1 * (s - 1 / 6) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hRcard) hR
  rcases he with rfl | rfl
  · have hNear : (N.card : ℝ) * (a / 4) ≤ 3 * (a / 4) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show N.card ≤ 3 by omega)) (by positivity)
    have hloss := h7 μ lam hL
    norm_num at hsum
    linarith only [hsum, hNear, hRare, hzero, hloss]
  · have hNear : (N.card : ℝ) * (a / 4) ≤ 4 * (a / 4) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show N.card ≤ 4 by omega)) (by positivity)
    norm_num at hsum
    linarith only [hsum, hNear, hRare, hzero, hs₀]

/-- At order seven the strict loss in the zero class pays for all possible
companions. At order nine the larger denominator already gives a strict gap. -/
theorem seven_saturated_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (he : e = 7 ∨ e = 9)
    (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 256 / 825) (ha : a ≤ 17 / 200)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hb₀ : b ≠ 0) (hC₀ : 0 ∈ C)
    (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (1 - 2 * s + floorTrimLoss s a))
    (h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam → μ 0 < s) :
    P s < (2 * s - 1 / 6) / 7 := by
  rcases he with rfl | rfl
  · exact seven_small_score hP (by decide) hs₀ hs₁ ha hb htail hC₀ hcard hmiss
      (floor_support_seven hb₀ hC₀ hcard hmiss) h7
  · have hbv : b.val = 3 ∨ b.val = 6 := by
      obtain ⟨n, hn60, hn⟩ := (h60.and hb).exists
      have hval : b.val = n % 9 := by rw [← hn, ZMod.val_natCast]
      have h3 := Nat.dvd_iff_mod_eq_zero.mp ((by decide : 3 ∣ 60).trans hn60)
      have hbpos : b.val ≠ 0 := fun hz => hb₀ ((ZMod.val_eq_zero _).mp hz)
      omega
    exact seven_small_score hP (by decide) hs₀ hs₁ ha hb htail hC₀ hcard hmiss
      (floor_support_nine hbv hC₀ hcard hmiss) h7

end Erdos361.Reciprocal
