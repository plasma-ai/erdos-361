module

public import Erdos361.Certificates.Row6PairCap.Classes
public import Erdos361.UpperBound.General.Windows
import Erdos361.Certificates.Row6PairCap.SmallCover
import Erdos361.UpperBound.General.TruncatedPairs
import Erdos361.UpperBound.Rows.Row6.PairCapNine
import Erdos361.UpperBound.Rows.Row6.PairCapRank
import Erdos361.UpperBound.Rows.Row6.PairCapReceiver
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 6 pair cap

Under excess at `37/84`, on multiples of `4620` with least scale at least `1/25`, two windows
of an actual period `Y < 1` with `2(u + v) ≤ 1 + Y` carry at most `Y/2`. The truncated cap at
height `C = 1/2 - Y` covers every such pair, and a saturated pair has order `9`, `13` or at
least `17`. Its tails from `1/2 - Y ≤ 149/320` close order nine by its dual certificates,
order thirteen by the receiver certificates of the class `(1/25, 149/320)`, and the larger
orders by the rank tables.

At any positive scale, the cap at height `C = min(37/84, 1/2 - Y)` covers the pairs with
`u + v ≤ min((1 + Y)/2, 37/84 + 3Y/2)`. Its tails from `37/84` close orders thirteen and from
seventeen by the tables of the class `(0, 37/84)`.

At a least scale `a ≥ l` of a small-scale class `(l, C)`, the cap at height `min(C, 1/2 - Y)`
covers the pairs with `u + v ≤ min((1 + Y)/2, C + 3Y/2)`, and the tables of the class close
orders thirteen and from seventeen. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row6

/-- An odd order missing a multiple of `4620` is nine, thirteen, or at least seventeen. -/
private theorem saturatedOrders {e : ℕ} (ho : Odd e) (hdiv : ¬ e ∣ 4620) :
    e = 9 ∨ e = 13 ∨ 17 ≤ e := by
  by_cases h : 17 ≤ e
  · exact Or.inr (Or.inr h)
  · have hlt := Nat.lt_of_not_ge h
    interval_cases e
    all_goals norm_num [Nat.odd_iff] at ho
    all_goals norm_num at hdiv
    all_goals norm_num

/-- **Row 6 pair cap.** Under excess at `37/84`, on multiples of `4620` with least scale at
least `1/25`, every actual period `Y < 1` satisfies the window pair cap. -/
theorem windowPairCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) (ha : 1 / 25 ≤ a) (hy : IsActualPeriod U S y Y)
    (hY : Y < 1) : WindowPairCap P Y := by
  have hYa : a ≤ Y := by
    refine Shared.le_of_eventually_le_div hP.scale hy.tendsto ?_
    filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hyS hyn
    have hy0 : 0 < y n := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.cast_zero, zero_div] at hyn
      exact lt_irrefl 0 hyn
    have : leastPositive (S n) ≤ y n := Nat.sInf_le ⟨hy0, hyS⟩
    exact_mod_cast this
  have has : a ≤ 37 / 84 := by
    refine le_of_not_gt fun h => ?_
    have := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (37 / 84) h.le
    linarith
  have hEven : ∀ᶠ n : ℕ in U, Even n := hclass.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4620).trans hn)
  have h₃ : ∀ᶠ n : ℕ in U, 3 ∣ n := hclass.mono fun _ hn => (by norm_num : 3 ∣ 4620).trans hn
  have hpair {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hbud : 2 * (u + v) ≤ 1 + Y) :
      windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
    apply truncatedPairCap_of_saturatedWindowCeilings (C := 1 / 2 - Y) hP hEven hy
      (by linarith only) hexcess _ hu huv (by linarith only [hbud])
    intro x z e b A B L R hmin hxz hxzC _ hOdd hb₀ hA₀ hAB hmiss hrank hL hR hsaturated htail
    have hb := hsaturated.mono fun _ hn => hn.1
    have hdiv : ¬ e ∣ 4620 := by
      intro hd
      obtain ⟨n, hdn, hbn⟩ := (hclass.and hb).exists
      exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hdn)))
    have htail' (c : ZMod e) (hc : c ∈ A + B) : LabelTail U S e c (149 / 320) :=
      labelTail_mono (htail c hc) (by linarith only [ha, hYa])
    rcases saturatedOrders hOdd hdiv with rfl | rfl | he₁₇
    · exact profile_le_of_nineSaturatedPair hP hy hL hR
        (by linarith only [hmin, hxz, hxzC, ha, hY]) h₃ hb hb₀ hA₀ hAB hrank hmiss
        (hsaturated.mono fun _ hn => hn.2) (by linarith only [hxzC])
        (by linarith only [hy.pos]) htail
    · exact profile_le_of_receiverPair hP ha has hb₀ hsaturated htail'
    · have hT₀ : (0 : ZMod e) ∈ A + B := by
        simpa only [add_zero] using Finset.add_mem_add hA₀ (hAB hA₀)
      exact profile_le_of_rankSupport hP hclass ha he₁₇ hOdd hb₀ hb hT₀ hrank htail'
  intro u v hu hv hbud
  rcases le_total u v with h | h
  · exact hpair hu h hbud
  · rw [add_comm]
    exact hpair hv h (by linarith only [hbud])

/-- **Row 6 short pair cap.** Under excess at `37/84` on multiples of `4620`, at any positive
least scale, every actual period `Y < 1` caps two windows with
`u + v ≤ min((1 + Y)/2, 37/84 + 3Y/2)` at `Y/2`. -/
theorem shortPairCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) (ha : 0 < a) (hy : IsActualPeriod U S y Y) (hY : Y < 1)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ min ((1 + Y) / 2) (37 / 84 + 3 * Y / 2)) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  have has : a ≤ 37 / 84 := by
    refine le_of_not_gt fun h => ?_
    have := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (37 / 84) h.le
    linarith
  have hEven : ∀ᶠ n : ℕ in U, Even n := hclass.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4620).trans hn)
  have h₃ : ∀ᶠ n : ℕ in U, 3 ∣ n := hclass.mono fun _ hn => (by norm_num : 3 ∣ 4620).trans hn
  set C := min (37 / 84) (1 / 2 - Y) with hCdef
  have hC₁ : C ≤ 37 / 84 := min_le_left _ _
  have hC₂ : C ≤ 1 / 2 - Y := min_le_right _ _
  have htotal : u + v ≤ C + 3 * Y / 2 := by
    refine huv.trans (le_of_eq ?_)
    rw [hCdef, ← min_add_add_right, min_comm]
    congr 1
    ring
  have hpair {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (htotal : u + v ≤ C + 3 * Y / 2) :
      windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
    apply truncatedPairCap_of_saturatedWindowCeilings (C := C) hP hEven hy
      (by linarith only [hC₂]) hexcess _ hu huv htotal
    intro x z e b A B L R hmin hxz hxzC _ hOdd hb₀ hA₀ hAB hmiss hrank hL hR hsaturated htail
    have hb := hsaturated.mono fun _ hn => hn.1
    have hdiv : ¬ e ∣ 4620 := by
      intro hd
      obtain ⟨n, hdn, hbn⟩ := (hclass.and hb).exists
      exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hdn)))
    have htail' (c : ZMod e) (hc : c ∈ A + B) : LabelTail U S e c (37 / 84) :=
      labelTail_mono (htail c hc) hC₁
    rcases saturatedOrders hOdd hdiv with rfl | rfl | he₁₇
    · exact profile_le_of_nineSaturatedPair hP hy hL hR
        (by linarith only [hmin, hxz, hxzC, ha, hY, hC₂]) h₃ hb hb₀ hA₀ hAB hrank hmiss
        (hsaturated.mono fun _ hn => hn.2) (by linarith only [hxzC, hC₂])
        (by linarith only [hy.pos, hC₂]) htail
    · exact profile_le_of_receiverPairK0 hP ha.le has hb₀ hsaturated htail'
    · have hT₀ : (0 : ZMod e) ∈ A + B := by
        simpa only [add_zero] using Finset.add_mem_add hA₀ (hAB hA₀)
      exact profile_le_of_rankSupportK0 hP hclass ha.le he₁₇ hOdd hb₀ hb hT₀ hrank htail'
  rcases le_total u v with h | h
  · exact hpair hu h htotal
  · rw [add_comm]
    exact hpair hv h (by linarith only [htotal])

/-- **Row 6 pair cap at a small-scale class.** Under excess at `37/84` on multiples of `4620`,
at a least scale `a ≥ l` of a small-scale class `(l, C)`, every actual period `Y < 1` caps two
windows with `u + v ≤ min((1 + Y)/2, C + 3Y/2)` at `Y/2`. -/
theorem smallPairCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) {l C₀ : Certificates.NQ}
    (hlC : (l, C₀) ∈ Certificates.Row6PairCap.smallClasses) (ha : (l.val : ℝ) ≤ a)
    (hy : IsActualPeriod U S y Y) (hY : Y < 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ min ((1 + Y) / 2) (C₀.val + 3 * Y / 2)) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  obtain ⟨hl, -, -, -, -, -⟩ := Certificates.Row6PairCap.smallClass_bounds hlC
  have ha₀ : 0 < a := hl.trans_le ha
  have has : a ≤ 37 / 84 := by
    refine le_of_not_gt fun h => ?_
    have := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (37 / 84) h.le
    linarith
  have hEven : ∀ᶠ n : ℕ in U, Even n := hclass.mono fun _ hn =>
    even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4620).trans hn)
  have h₃ : ∀ᶠ n : ℕ in U, 3 ∣ n := hclass.mono fun _ hn => (by norm_num : 3 ∣ 4620).trans hn
  set C := min (C₀.val : ℝ) (1 / 2 - Y) with hCdef
  have hC₁ : C ≤ C₀.val := min_le_left _ _
  have hC₂ : C ≤ 1 / 2 - Y := min_le_right _ _
  have htotal : u + v ≤ C + 3 * Y / 2 := by
    refine huv.trans (le_of_eq ?_)
    rw [hCdef, ← min_add_add_right, min_comm]
    congr 1
    ring
  have hpair {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (htotal : u + v ≤ C + 3 * Y / 2) :
      windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
    apply truncatedPairCap_of_saturatedWindowCeilings (C := C) hP hEven hy
      (by linarith only [hC₂]) hexcess _ hu huv htotal
    intro x z e b A B L R hmin hxz hxzC _ hOdd hb₀ hA₀ hAB hmiss hrank hL hR hsaturated htail
    have hb := hsaturated.mono fun _ hn => hn.1
    have hdiv : ¬ e ∣ 4620 := by
      intro hd
      obtain ⟨n, hdn, hbn⟩ := (hclass.and hb).exists
      exact hb₀ (hbn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hdn)))
    have htail' (c : ZMod e) (hc : c ∈ A + B) : LabelTail U S e c C₀.val :=
      labelTail_mono (htail c hc) hC₁
    rcases saturatedOrders hOdd hdiv with rfl | rfl | he₁₇
    · exact profile_le_of_nineSaturatedPair hP hy hL hR
        (by linarith only [hmin, hxz, hxzC, ha₀, hY, hC₂]) h₃ hb hb₀ hA₀ hAB hrank hmiss
        (hsaturated.mono fun _ hn => hn.2) (by linarith only [hxzC, hC₂])
        (by linarith only [hy.pos, hC₂]) htail
    · exact profile_le_of_receiverPairSmall hlC hP ha has hb₀ hsaturated htail'
    · have hT₀ : (0 : ZMod e) ∈ A + B := by
        simpa only [add_zero] using Finset.add_mem_add hA₀ (hAB hA₀)
      exact profile_le_of_rankSupportSmall hlC hP hclass ha he₁₇ hOdd hb₀ hb hT₀ hrank htail'
  rcases le_total u v with h | h
  · exact hpair hu h htotal
  · rw [add_comm]
    exact hpair hv h (by linarith only [htotal])

/-- **Row 6 pair cap at the least period.** Under excess at `37/84`, on multiples of `4620`
with least scale at least `1/25`, the least period satisfies the window pair cap. -/
theorem leastWindowPairCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hexcess : 3 / 28 < P (37 / 84)) (ha : 1 / 25 ≤ a) : WindowPairCap P a := by
  have has : a ≤ 37 / 84 := by
    refine le_of_not_gt fun h => ?_
    have := Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (37 / 84) h.le
    linarith
  exact windowPairCap hP hclass hexcess ha
    (leastPositive_actualPeriod hP (by linarith only [ha])) (by linarith only [has])

end Erdos361.Row6
