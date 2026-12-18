module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Rows.Row17.SaturatedRows
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The order-eight and order-seven accepted-prefix bounds for R40 -/

@[expose] public section

open Filter Topology
open scoped BigOperators
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row16

/-- A zero-label tail that starts before the target forces the target label
to be nonzero eventually. -/
theorem r40_target_ne_zero_of_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a C : ℝ} {d : ℕ} (hP : StandingProfile U S P a)
    (hC : C < 1) (hTail : LabelTail U S d 0 C) : ∀ᶠ n : ℕ in U, (n : ZMod d) ≠ 0 := by
  let ε := (1 - C) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hC]
  have hHeight : C + ε ≤ 1 := by dsimp [ε]; linarith only [hC]
  filter_upwards [hP.omits, hTail ε hε] with n hn htail
  intro hn₀
  apply hn (htail n hn₀ ?_)
  exact (mul_le_mul_of_nonneg_right hHeight (Nat.cast_nonneg n)).trans_eq (one_mul _)

private theorem r40_prefix_zero_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam) (he : 0 < e) (hs : 0 ≤ s) :
    μ 0 ≤ s := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  exact (labelMass_le_width he hP hs hL 0).trans (max_le hs (by linarith only [ha]))

private theorem pure_budget {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} {e h : ℕ} {r b : ZMod e} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC : 0 ≤ C) (htail : LabelTail U S e 0 C)
    (hr : 0 < μ r) (hword : h • r = b) : 1 - C ≤ (h : ℝ) * lam r := by
  apply labelLeastRow hP hL hb hr hC
  simpa only [hword, sub_self] using htail

private theorem pair_budget {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} {e : ℕ} {r q b : ZMod e} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hC : 0 ≤ C) (htail : LabelTail U S e 0 C)
    (hr : 0 < μ r) (hq : 0 < μ q) (hword : r + q = b) : 1 - C ≤ lam r + lam q := by
  let rs : Fin 2 → ZMod e := ![r, q]
  have hcost := labelCost_sum (r := rs) (κ := fun i => lam (rs i))
    fun i => labelCost_of_leastScale hP.le_atTop hL (by fin_cases i <;> assumption)
  have htarget : LabelTail U S e b (C + (lam r + lam q)) := by
    have h := labelTail_add_labelCost hC htail hcost
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
    change LabelTail U S e (0 + (r + q)) (C + (lam r + lam q)) at h
    simpa only [hword, zero_add] using h
  linarith only [one_le_of_labelTail_target hP hb htarget]

private theorem sum_labels_eight (μ : ZMod 8 → ℝ) :
    ∑ r : ZMod 8, μ r = μ 0 + μ 1 + μ 2 + μ 3 + μ 4 + μ 5 + μ 6 + μ 7 := by
  let E := (ZMod.finEquiv 8).toEquiv
  rw [← Equiv.sum_comp E μ]
  have he (j : Fin 8) : E j = (j.val : ZMod 8) := (ZMod.natCast_zmod_val (E j)).symm
  simp only [he, Fin.sum_univ_succ]
  norm_num
  ring

/-- A zero conductor modulo eight leaves only zero and at most one label in each
of the odd pairs. The odd widths start at one fourth of its complementary budget. -/
theorem r40_prefix_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hbudget : 2 * s < 1 - C)
    (htail : LabelTail U S 8 0 C) : P s ≤ max s (3 * s - (1 - C) / 2) / 8 := by
  let _ : NeZero (8 : ℕ) := ⟨by decide⟩
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := by
    filter_upwards [h60, r40_target_ne_zero_of_tail hP (by linarith only [hs, hbudget]) htail]
      with n hn hn₀
    have h4 := Nat.dvd_iff_mod_eq_zero.mp ((by decide : 4 ∣ 60).trans hn)
    have h8 : n % 8 ≠ 0 := fun h => hn₀ ((ZMod.natCast_eq_zero_iff n 8).mpr
      (Nat.dvd_iff_mod_eq_zero.mpr h))
    exact (ZMod.natCast_eq_natCast_iff' n 4 8).mpr (by omega)
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs 8
  have hsum := sum_labelMass hP.toIsProfile hL
  rw [sum_labels_eight] at hsum
  have hzero := r40_prefix_zero_width hP hL (by decide : 0 < 8) hs
  have hpack {r : ZMod 8} (hr : 0 < μ r) := (labelPacking (by decide : 0 < 8) hP hs hL hr).1
  have hforbid {k : ℕ} {r : ZMod 8} (hk : k ≤ 2) (heq : k • r = 4) : μ r = 0 := by
    apply le_antisymm _ (labelMass_nonneg hL r)
    by_contra! hr
    have hK := pure_budget hP hL hb hC htail hr heq
    have hKle := mul_le_mul_of_nonneg_left (show lam r ≤ s by linarith only [hpack hr, hr])
      (Nat.cast_nonneg (α := ℝ) k)
    have hKs := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 2 by exact_mod_cast hk) hs
    linarith only [hK, hKle, hKs, hbudget]
  have h₂ : μ (2 : ZMod 8) = 0 := hforbid (k := 2) (by decide) (by decide +kernel)
  have h₄ : μ (4 : ZMod 8) = 0 := hforbid (k := 1) (by decide) (by decide +kernel)
  have h₆ : μ (6 : ZMod 8) = 0 := hforbid (k := 2) (by decide) (by decide +kernel)
  let W := max 0 (s - (1 - C) / 4)
  have hodd {r : ZMod 8} (heq : 4 • r = 4) : μ r ≤ W := by
    by_cases hr : 0 < μ r
    · have hK := pure_budget hP hL hb hC htail hr heq
      apply le_trans _ (le_max_right _ _)
      norm_num at hK
      linarith only [hK, hpack hr]
    · exact (le_of_not_gt hr).trans (le_max_left _ _)
  have hp {r q : ZMod 8} (hr : 4 • r = 4) (hq : 4 • q = 4) (heq : r + q = 4) : μ r + μ q ≤ W := by
    by_cases hpos : 0 < μ r
    · have hnot : μ q ≤ 0 := by
        by_contra! hq
        have hb := pair_budget hP hL hb hC htail hpos hq heq
        linarith only [hb, hpack hpos, hpack hq, hpos, hq, hbudget]
      linarith only [hodd hr, hnot]
    · linarith only [hodd hq, le_of_not_gt hpos]
  have h₁₃ : μ 1 + μ 3 ≤ W := hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₅₇ : μ 5 + μ 7 ≤ W := hp (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hmax : s + 2 * W = max s (3 * s - (1 - C) / 2) := by
    dsimp [W]
    by_cases h : s ≤ (1 - C) / 4
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left (by linarith only [h])]
      ring
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h)), max_eq_right (by linarith only [le_of_not_ge h])]
      ring
  norm_num [h₂, h₄, h₆] at hsum
  linarith only [hsum, hzero, h₁₃, h₅₇, hmax]


private theorem labelCost_weaken {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ}
    {r : ZMod e} {x y : ℝ} (h : x ≤ y) (hc : LabelCost U S e r x) : LabelCost U S e r y := by
  obtain ⟨m, hm, hbound⟩ := hc
  refine ⟨m, hm, fun ε hε => ?_⟩
  filter_upwards [hbound ε hε] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right (add_le_add_left h ε) (Nat.cast_nonneg n))

private theorem r40_seven_support {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} {b : ZMod 7} {μ lam : ZMod 7 → ℝ} (hP : StandingProfile U S P a)
    (hL : LabelProfile U S s 7 μ lam) (hs : 0 ≤ s) (hC : 0 ≤ C) (hbudget : 3 * s < 1 - C)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = b) (htail : LabelTail U S 7 0 C) :
    (insert 0 (Finset.univ.filter fun r : ZMod 7 => 0 < μ r)).card ≤ 2 := by
  classical
  let _ : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  let A := insert 0 (Finset.univ.filter fun r : ZMod 7 => 0 < μ r)
  have h₀ : 0 ∈ A := Finset.mem_insert_self _ _
  have hcost (r : ZMod 7) (hr : r ∈ A) : LabelCost U S 7 r s := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact labelCost_weaken hs (labelCost_zero 7)
    · have hpos := (Finset.mem_filter.mp hr).2
      have hpack := (labelPacking (by decide : 0 < 7) hP hs hL hpos).1
      exact labelCost_weaken (by linarith only [hpack, hpos]) (labelCost_of_leastScale hP.le_atTop hL hpos)
  have hnot : b ∉ sumFinset (fun _ : Fin 3 => A) := by
    intro hh
    obtain ⟨r, hr, hsum⟩ := (mem_sumFinset_iff _ _).mp hh
    have hword : LabelCost U S 7 b (3 * s) := by
      simpa only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] using labelCost_sum (r := r) (κ := fun _ => s) fun i => hcost (r i) (hr i)
    have htarget := labelTail_add_labelCost hC htail hword
    rw [zero_add] at htarget
    linarith only [one_le_of_labelTail_target hP hb htarget, hbudget]
  have hsmall := Finset.card_lt_univ_of_notMem hnot
  rw [ZMod.card] at hsmall
  have hcd := Shared.cauchyDavenportMulti 7 3 (fun _ => A) (by decide) (fun _ => ⟨0, h₀⟩)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcd
  change A.card ≤ 2
  omega

/-- In the order-seven conductor shortcut, the companion fiber has a first hit
in four to six copies. Reflecting its positive residual pays for its early width. -/
theorem r40_prefix_seven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} (hP : StandingProfile U S P a) (hs : 1 / 6 ≤ s)
    (hC : 0 ≤ C) (hbelow : C ≤ s) (hbudget : 3 * s < 1 - C) (htail : LabelTail U S 7 0 C) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  classical
  let _ : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  let _ : NeZero (7 : ℕ) := ⟨by decide⟩
  have hs₀ : 0 ≤ s := by linarith only [hs]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs₀ 7
  obtain ⟨b, hb⟩ := eventually_targetLabel U 7
  have hb₀ : b ≠ 0 := by
    obtain ⟨n, hn, hn₀⟩ := (hb.and
      (r40_target_ne_zero_of_tail hP (by linarith only [hbudget, hs₀]) htail)).exists
    rwa [hn] at hn₀
  let A := insert 0 (Finset.univ.filter fun r : ZMod 7 => 0 < μ r)
  have hA : A.card ≤ 2 := r40_seven_support hP hL hs₀ hC hbudget hb htail
  have hsum := sum_labelMass hP.toIsProfile hL
  have htotal : (∑ r : ZMod 7, μ r) = ∑ r ∈ A, μ r := by
    symm
    apply Finset.sum_subset (by simp)
    intro r _ hr
    have hpos : ¬ 0 < μ r := fun hp => hr (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
    exact le_antisymm (le_of_not_gt hpos) (labelMass_nonneg hL r)
  rw [htotal] at hsum
  have hzero := r40_prefix_zero_width hP hL (by decide : 0 < 7) hs₀
  by_cases hComp : ∃ r : ZMod 7, r ≠ 0 ∧ 0 < μ r
  · obtain ⟨r, hr₀, hr⟩ := hComp
    have hAeq : ({0, r} : Finset (ZMod 7)) = A := by
      apply Finset.eq_of_subset_of_card_le
      · intro r' hr'
        rcases Finset.mem_insert.mp hr' with rfl | hr'
        · exact Finset.mem_insert_self _ _
        · have : r' = r := Finset.mem_singleton.mp hr'
          subst r'
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
      · simpa [Ne.symm hr₀] using hA
    rw [← hAeq] at hsum
    norm_num [Ne.symm hr₀] at hsum
    let h := (b / r).val
    have h₀ : 0 < h := by
      apply Nat.pos_of_ne_zero
      exact fun hh => (div_ne_zero hb₀ hr₀) ((ZMod.val_eq_zero (b / r)).mp hh)
    have h₆ : h ≤ 6 := by have := ZMod.val_lt (b / r); omega
    have hword : h • r = b := by
      rw [nsmul_eq_mul]
      change ((b / r).val : ZMod 7) * r = b
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hr₀]
    have hcost := pure_budget hP hL hb hC htail hr hword
    have hPacking := (labelPacking (by decide : 0 < 7) hP hs₀ hL hr).1
    have h₄ : 4 ≤ h := by
      by_contra! hsmall
      have hleft := mul_le_mul_of_nonneg_left (show lam r ≤ s by linarith only [hPacking, hr])
        (Nat.cast_nonneg (α := ℝ) h)
      have hright := mul_le_mul_of_nonneg_right (show (h : ℝ) ≤ 3 by
        exact_mod_cast (show h ≤ 3 by omega)) hs₀
      linarith only [hleft, hright, hcost, hbudget]
    have hh : (0 : ℝ) < h := Nat.cast_pos.mpr h₀
    have hh₄ : (4 : ℝ) ≤ h := Nat.cast_le.mpr h₄
    have hh₆ : (h : ℝ) ≤ 6 := Nat.cast_le.mpr h₆
    have hrecip := one_div_le_one_div_of_le hh hh₆
    let N := 1 - (h : ℝ) * lam r
    by_cases hN : 0 ≤ N
    · have hNhi : N ≤ s := by dsimp [N]; linarith only [hcost, hbelow]
      have hZ := Row17.saturated_zero_reflection hP hL (by decide : 0 < 7) hs₀ hb hr hword
      change μ 0 ≤ max (N / 2) (s - N / 2) at hZ
      rw [max_eq_right (by linarith only [hNhi])] at hZ
      have hmul : 0 ≤ ((h : ℝ) - 2) * N := mul_nonneg (by linarith only [hh₄]) hN
      have hOne : N + h * lam r = 1 := by dsimp [N]; ring
      have hpay : 1 / (h : ℝ) ≤ lam r + N / 2 := by
        rw [div_le_iff₀ hh]
        linarith only [hOne, hmul]
      linarith only [hsum, hZ, hPacking, hpay, hrecip]
    · have hpay : 1 / (h : ℝ) ≤ lam r := by
        rw [div_le_iff₀ hh]
        have hn := le_of_not_ge hN
        dsimp [N] at hn
        linarith only [hn]
      linarith only [hsum, hzero, hPacking, hpay, hrecip]
  · have hAeq : A = {0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨Finset.mem_insert_self _ _, fun r hr => ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hr
      · rfl
      · by_contra h
        exact hComp ⟨r, h, (Finset.mem_filter.mp hr).2⟩
    rw [hAeq, Finset.sum_singleton] at hsum
    norm_num at hsum
    linarith only [hsum, hzero, hs]

end Erdos361.Row16
