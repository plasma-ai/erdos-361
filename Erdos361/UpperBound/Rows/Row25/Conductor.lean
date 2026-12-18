module

public import Erdos361.UpperBound.Rows.Row19.Conductor
import Erdos361.UpperBound.General.ConductorBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-! # Conductor comparisons with the improved zero width

The conductor comparison packs the zero class in `[a, s]` before reflecting it through the
last missing multiple at height `δ`. Below `δ` the reflection pairs the members in
`[a, δ - a]`, so the zero width is at most `max (s - δ/2) (δ/2 - a)` rather than
`max (s - δ/2) (δ/2)`. The rest is row 19's conductor comparison
(`Row19.profile_le_of_conductor`). -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row25

open Anchors Row19

/-- **Improved zero count.** Let the positive members of `S` start at `x`, and let `N` be zero or
an omitted multiple of `e`. The zero-label members `X` through `E` and their reflections through
`N` are disjoint multiples of `e`, so unless `X` is empty, `2 e |X|` is at most `2E - N` or
`N - 2x`, up to `3e`. -/
theorem zeroLabel_card_le {S : AddSubmonoid ℕ} {E e x N : ℕ} (he : 0 < e)
    (hmin : ∀ z ∈ S, 0 < z → x ≤ z) (heN : e ∣ N) (hN : N ≠ 0 → N ∉ S) :
    (labelMembers S E e 0).card = 0 ∨
      ((2 * (e * (labelMembers S E e 0).card) : ℕ) : ℤ) ≤ 2 * E - N + 3 * e ∨
      ((2 * (e * (labelMembers S E e 0).card) : ℕ) : ℤ) ≤ N - 2 * x + 3 * e := by
  classical
  set X := labelMembers S E e 0
  have hmem (z : ℕ) (hz : z ∈ X) : 1 ≤ z ∧ z ≤ E ∧ z ∈ S ∧ e ∣ z := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_labelMembers.mp hz
    exact ⟨h₁, h₂, h₃, (ZMod.natCast_eq_zero_iff z e).mp h₄⟩
  rcases X.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · exact Or.inl (Finset.card_eq_zero.mpr h0)
  right
  have hxE : x ≤ E := by
    obtain ⟨h₁, h₂, h₃, -⟩ := hmem z₀ hz₀
    exact (hmin z₀ h₃ (by omega)).trans h₂
  let Xl := X.filter (· < N)
  let Xh := X.filter fun z => ¬ z < N
  have hsplit : Xl.card + Xh.card = X.card := Finset.card_filter_add_card_filter_not _
  let Y := Xl.image (N - ·)
  have hYc : Y.card = Xl.card := Finset.card_image_of_injOn fun z hz w hw hzw => by
    have hz' := (Finset.mem_filter.mp hz).2
    have hw' := (Finset.mem_filter.mp hw).2
    change N - z = N - w at hzw
    omega
  have hdisj : Disjoint Xl Y := by
    rw [Finset.disjoint_left]
    intro w hw hwY
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hwY
    obtain ⟨hzX, hzN⟩ := Finset.mem_filter.mp hz
    have hz₁ := hmem z hzX
    have hw₁ := hmem _ (Finset.mem_filter.mp hw).1
    have hsum := S.add_mem hz₁.2.2.1 hw₁.2.2.1
    rw [Nat.add_sub_cancel' hzN.le] at hsum
    exact hN (by omega) hsum
  have hunion : (Xl ∪ Y).card = 2 * Xl.card := by
    rw [Finset.card_union_of_disjoint hdisj, hYc, two_mul]
  -- Every member of `Xl ∪ Y` is a multiple of `e` in the window of `Xl` and its reflection.
  have hwindow {lo hi : ℕ} (hl : ∀ z ∈ Xl, lo ≤ z ∧ z ≤ hi)
      (hr : ∀ z ∈ Xl, lo ≤ N - z ∧ N - z ≤ hi) : e * (2 * Xl.card) ≤ hi - lo + e := by
    rw [← hunion]
    refine card_mul_le_of_same_label he _ 0 fun w hw => ?_
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨h₁, h₂⟩ := hl w hw
      exact ⟨h₁, h₂, (ZMod.natCast_eq_zero_iff w e).mpr (hmem w (Finset.mem_filter.mp hw).1).2.2.2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨h₁, h₂⟩ := hr z hz
      exact ⟨h₁, h₂, (ZMod.natCast_eq_zero_iff _ e).mpr
        (Nat.dvd_sub heN (hmem z (Finset.mem_filter.mp hz).1).2.2.2)⟩
  have hlow (z : ℕ) (hz : z ∈ Xl) : x ≤ z ∧ z ≤ E ∧ z < N := by
    obtain ⟨hzX, hzN⟩ := Finset.mem_filter.mp hz
    obtain ⟨h₁, h₂, h₃, -⟩ := hmem z hzX
    exact ⟨hmin z h₃ (by omega), h₂, hzN⟩
  rcases le_or_gt N E with hNE | hEN
  · -- The reflected pairs lie in `[1, N]`, and the rest of the members in `[N, E]`.
    have h₁ := hwindow (lo := 1) (hi := N) (fun z hz => ⟨(hmem z (Finset.mem_filter.mp hz).1).1,
      (hlow z hz).2.2.le⟩) (fun z hz => ⟨by have := hlow z hz; omega, by omega⟩)
    have h₂ := card_mul_le_of_same_label he Xh 0 (lo := N) (hi := E) fun z hz => by
      obtain ⟨hzX, hzN⟩ := Finset.mem_filter.mp hz
      obtain ⟨-, hzE, -, hdvd⟩ := hmem z hzX
      exact ⟨by omega, hzE, (ZMod.natCast_eq_zero_iff z e).mpr hdvd⟩
    left
    rw [← hsplit]
    push_cast
    have h₁' : (e : ℤ) * (2 * Xl.card) ≤ N + e := by
      have : ((e * (2 * Xl.card) : ℕ) : ℤ) ≤ ((N - 1 + e : ℕ) : ℤ) := by exact_mod_cast h₁
      push_cast at this
      have hN1 : ((N - 1 : ℕ) : ℤ) ≤ N := by omega
      linarith
    have h₂' : (e : ℤ) * Xh.card ≤ E - N + e := by
      have : ((e * Xh.card : ℕ) : ℤ) ≤ ((E - N + e : ℕ) : ℤ) := by exact_mod_cast h₂
      push_cast [Nat.cast_sub hNE] at this
      linarith
    linarith
  · -- Every member lies below `N`, in `[x, N - x]` or in `[N - E, E]`.
    have hXh : Xh.card = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun z hz => not_not.mpr (by have := (hmem z hz).2.1; omega))
    rw [← hsplit, hXh, add_zero]
    rcases le_or_gt x (N - E) with hx | hx
    · have h := hwindow (lo := x) (hi := N - x)
        (fun z hz => ⟨(hlow z hz).1, by have := hlow z hz; omega⟩)
        (fun z hz => ⟨by have := hlow z hz; omega, by have := hlow z hz; omega⟩)
      right
      have hxN : x ≤ N := by omega
      have h' : ((e * (2 * Xl.card) : ℕ) : ℤ) ≤ ((N - x - x + e : ℕ) : ℤ) := by exact_mod_cast h
      push_cast [Nat.cast_sub hxN, Nat.cast_sub (show x ≤ N - x by omega)] at h' ⊢
      linarith
    · have h := hwindow (lo := N - E) (hi := E)
        (fun z hz => ⟨by have := hlow z hz; omega, (hlow z hz).2.1⟩)
        (fun z hz => ⟨by have := hlow z hz; omega, by have := hlow z hz; omega⟩)
      left
      have h' : ((e * (2 * Xl.card) : ℕ) : ℤ) ≤ ((E - (N - E) + e : ℕ) : ℤ) := by exact_mod_cast h
      push_cast [Nat.cast_sub hEN.le, Nat.cast_sub (show N - E ≤ E by omega)] at h' ⊢
      linarith

/-- **Improved zero width.** The last omitted multiple at height `D` and the scale `a ≤ s` of the
least positive member bound the zero-label mass by `max (s - D/2) (D/2 - a)`. -/
theorem zeroLabelMass_le_least {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {s D a : ℝ}
    {e : ℕ} (he : 0 < e) (hl : l ≤ atTop) (hs : 0 ≤ s) {μ lam : ZMod e → ℝ}
    (hL : LabelProfile l S s e μ lam) {K : ℕ → ℕ}
    (hK : Tendsto (fun n => ((e * K n : ℕ) : ℝ) / n) l (𝓝 D))
    (hmiss : ∀ᶠ n in l, K n ≠ 0 → e * K n ∉ S n)
    (hscale : Tendsto (fun n => (leastPositive (S n) : ℝ) / n) l (𝓝 a)) (has : a ≤ s) :
    μ 0 ≤ max (s - D / 2) (D / 2 - a) := by
  classical
  have herr := (tendsto_const_div_atTop_nhds_zero_nat (3 * (e : ℝ) / 2)).mono_left hl
  have hlim : Tendsto (fun n : ℕ => max (max (s - ((e * K n : ℕ) : ℝ) / n / 2)
      (((e * K n : ℕ) : ℝ) / n / 2 - (leastPositive (S n) : ℝ) / n) + 3 * (e : ℝ) / 2 / n) 0) l
      (𝓝 (max (max (s - D / 2) (D / 2 - a)) 0)) := by
    simpa only [add_zero] using
      ((((tendsto_const_nhds (x := s)).sub (hK.div_const 2)).max
        ((hK.div_const 2).sub hscale)).add herr).max tendsto_const_nhds
  have hpos : 0 ≤ max (s - D / 2) (D / 2 - a) :=
    le_max_iff.mpr (by by_contra! h; linarith [h.1, h.2])
  rw [← max_eq_left hpos]
  apply le_of_tendsto_of_tendsto (hL.mass 0) hlim
  filter_upwards [hmiss, hl (eventually_gt_atTop 0)] with n hm hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmin : ∀ z ∈ S n, 0 < z → leastPositive (S n) ≤ z := fun z hz hz₀ =>
    Nat.sInf_le ⟨hz₀, hz⟩
  have hcount := zeroLabel_card_le (S := S n) (E := ⌊s * n⌋₊) he hmin (dvd_mul_right e (K n))
    fun h => hm fun hK₀ => h (by rw [hK₀, mul_zero])
  have hE : (⌊s * n⌋₊ : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  set c := (labelMembers (S n) ⌊s * n⌋₊ e 0).card
  set N := e * K n
  set x := leastPositive (S n)
  rcases hcount with h0 | hcount
  · change (e * (c : ℝ)) / n ≤ _
    rw [h0, Nat.cast_zero, mul_zero, zero_div]
    exact le_max_right _ _
  apply le_max_of_le_left
  have hcR : 2 * ((e : ℝ) * c) ≤ 2 * s * n - N + 3 * e ∨
      2 * ((e : ℝ) * c) ≤ N - 2 * x + 3 * e := by
    rcases hcount with h | h
    · left
      have h' : ((2 * (e * c) : ℕ) : ℝ) ≤ 2 * (⌊s * n⌋₊ : ℝ) - N + 3 * e := by exact_mod_cast h
      push_cast at h'
      linarith
    · right
      have h' : ((2 * (e * c) : ℕ) : ℝ) ≤ (N : ℝ) - 2 * x + 3 * e := by exact_mod_cast h
      push_cast at h'
      exact h'
  change (e * (c : ℝ)) / n ≤ _
  rw [div_le_iff₀ hn']
  have hdist : (max (s - (N : ℝ) / n / 2) ((N : ℝ) / n / 2 - (x : ℝ) / n) + 3 * (e : ℝ) / 2 / n) *
      n = max (s * n - N / 2) (N / 2 - x) + 3 * e / 2 := by
    rw [add_mul, max_mul_of_nonneg _ _ hn'.le]
    field_simp
  rw [hdist]
  rcases hcR with h | h
  · have := le_max_left (s * n - N / 2) (N / 2 - (x : ℝ))
    linarith
  · have := le_max_right (s * n - N / 2) (N / 2 - (x : ℝ))
    linarith

/-- **Conductor comparison with the improved zero width.** As `Row19.profile_le_of_conductor`,
with the zero width `max (s - D/2) (D/2 - a)` from the scale `a` of the least positive member. -/
theorem profile_le_of_conductor_least {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {e : ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (he : ConductorOrder e) (hs : 0 ≤ s) (has : a ≤ s) (hC : 0 ≤ C)
    (hsC : 3 * s + C < 1) (htail : LabelTail U S e 0 C) :
    ∃ D : ℝ, ∃ k : ℕ, 0 ≤ D ∧ D ≤ C ∧ k ≤ conductorTop e ∧
      e * P s ≤ max (s - D / 2) (D / 2 - a) + k * s - (1 - D) * conductorRank e k := by
  classical
  have he0 : 0 < e := by
    rcases he with rfl | rfl | ⟨hp, -⟩
    · norm_num
    · norm_num
    · exact hp.pos
  let _ : NeZero e := ⟨he0.ne'⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  have hb0 : b ≠ 0 := by
    intro h
    subst b
    linarith [one_le_of_labelTail_target hP hb htail]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs e
  obtain ⟨K, D, hD0, hDC, hK, hmiss, htailD⟩ :=
    exists_lastOmittedMultiple U he0 hP.le_atTop hC htail
  have hzero' := zeroLabelMass_le_least he0 hP.le_atTop hs hL hK hmiss hP.scale has
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hμ := labelMass_nonneg hL
  have hμs (r : ZMod e) : μ r ≤ s :=
    (labelMass_le_width he0 hP hs hL r).trans (max_le hs (by linarith))
  have hw : ConductorWords s (1 - D) b μ := by
    intro h w _ hpos hsum
    have hrow := labelTailRow hP hL hs he0 hb w hpos hD0
      (by simpa only [hsum, sub_self] using htailD)
    linarith
  have hmass : ∑ r, μ r = e * P s := sum_labelMass hP.toIsProfile hL
  obtain ⟨n, hbn, hdn⟩ := (hb.and h420).exists
  rcases he with rfl | rfl | ⟨hp, hlower⟩
  · have hb4 : b = 4 := by
      have h8 : n % 8 = 0 ∨ n % 8 = 4 := by omega
      rw [← hbn, ← ZMod.natCast_mod n 8]
      rcases h8 with h | h
      · exact absurd (by rw [← hbn, ← ZMod.natCast_mod n 8, h]; rfl) hb0
      · rw [h]
        rfl
    subst hb4
    have hbound := orderEight_mass_le hs hμ (by linarith) hw
    rcases le_total (s - (1 - D) / 4) 0 with h | h
    · refine ⟨D, 0, hD0, hDC, by norm_num [conductorTop], ?_⟩
      rw [max_eq_left h] at hbound
      have hr : conductorRank (8 : ℕ) 0 = 0 := by norm_num [conductorRank]
      rw [hr]
      push_cast at hmass ⊢
      linarith
    · refine ⟨D, 2, hD0, hDC, by norm_num [conductorTop], ?_⟩
      rw [max_eq_right h] at hbound
      have hr : conductorRank (8 : ℕ) 2 = 2 / 4 := by norm_num [conductorRank]
      rw [hr]
      push_cast at hmass ⊢
      linarith
  · have hb36 : b = 3 ∨ b = 6 := by
      have h9 : n % 9 = 0 ∨ n % 9 = 3 ∨ n % 9 = 6 := by omega
      rw [← hbn, ← ZMod.natCast_mod n 9]
      rcases h9 with h | h | h
      · exact absurd (by rw [← hbn, ← ZMod.natCast_mod n 9, h]; rfl) hb0
      · rw [h]
        exact Or.inl rfl
      · rw [h]
        exact Or.inr rfl
    have hbound := orderNine_mass_le hs hμ (by linarith) hb36 hw
    rcases le_total (s - (1 - D) / 6) 0 with h | h
    · refine ⟨D, 0, hD0, hDC, by norm_num [conductorTop], ?_⟩
      rw [max_eq_left h] at hbound
      have hr : conductorRank (9 : ℕ) 0 = 0 := by norm_num [conductorRank]
      rw [hr]
      push_cast at hmass ⊢
      linarith
    · refine ⟨D, 1, hD0, hDC, by norm_num [conductorTop], ?_⟩
      rw [max_eq_right h] at hbound
      have hr : conductorRank (9 : ℕ) 1 = 1 / 6 := by norm_num [conductorRank]
      rw [hr]
      push_cast at hmass ⊢
      linarith
  · have : Fact e.Prime := ⟨hp⟩
    obtain ⟨J, hJ, hbound⟩ := prime_mass_le (by linarith) hμ hμs hw _ hlower
    have he8 : e ≠ 8 := by rintro rfl; exact absurd hp (by norm_num)
    have he9 : e ≠ 9 := by rintro rfl; exact absurd hp (by norm_num)
    refine ⟨D, J, hD0, hDC, by simpa [conductorTop, he8, he9] using hJ, ?_⟩
    simp only [conductorRank, he8, he9, ↓reduceIte]
    linarith

end Erdos361.Row25
