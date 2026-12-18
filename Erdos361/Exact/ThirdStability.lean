module

public import Erdos361.Exact.CoreProfile
import Erdos361.Exact.ThirdSmall
import Erdos361.Exact.ThirdFirst
import Erdos361.Exact.ThirdTrim
import Erdos361.Exact.ThirdSecond
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Stability below one third on multiples of sixty

The terminal interval excludes small minima. Two Lev bounds then
force the minimum up to one quarter. Transfer the lost mass to a
bound for the number of holes in the original avoiding set.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- A competitive profile has zero mass up to one quarter. -/
theorem third_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 13 / 40 < c) (hch : c ≤ 1 / 3) (hm : c - 1 / 4 ≤ P c) :
    P (1 / 4) = 0 := by
  have htail := third_tail hP hS hc hm
  have ha := third_small hP hS hc hch htail
  apply Shared.profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  by_contra! h
  have ha' := third_first hP hS hc htail hm h
  exact third_second hP hS hc hch ha ha' (third_trim hP hc hch htail hm ha ha')

/-- Density at least c - 1/4 up to a vanishing error implies o(n)
members through n/4. -/
theorem third_low_mass {c : ℝ} {M : ℕ → ℕ} {f : ℕ → ℝ}
    (hc : 13 / 40 < c) (hch : c ≤ 1 / 3)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c))
    (hf : Tendsto f atTop (𝓝 (c - 1 / 4))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 60 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      f n ≤ (A.card : ℝ) / n → ((A ∩ Finset.Icc 1 (n / 4)).card : ℝ) < ε * n := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 60 ∣ n ∧ ∃ A ⊆ Finset.Icc 1 (M n), Avoids A n ∧
    f n ≤ (A.card : ℝ) / n ∧ ε * n ≤ ((A ∩ Finset.Icc 1 (n / 4)).card : ℝ)}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    apply hfail.mono
    intro n h
    push Not at h
    exact h
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hG : ∀ᶠ n in (U : Filter ℕ), n ∈ G :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self G)
  choose! A hA hav hs hbad using fun n (h : n ∈ G) => h.2
  have hpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := hU (eventually_gt_atTop 0)
  have hgood : ∀ᶠ n in (U : Filter ℕ), M n ≤ n ∧ A n ⊆ Finset.Icc 1 (M n) ∧
      Avoids (A n) n := by
    filter_upwards [hG, hpos, hU (hM.eventually (gt_mem_nhds (by linarith : c < 1)))]
      with n h hn hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp hm).le, hA n h, hav n h⟩
  obtain ⟨S, B, P, a, hP, _, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood (hM.mono_left hU) (by linarith : 0 < c - 1 / 4)
      (hf.mono_left hU) (hG.mono hs)
  have hzero := third_profile hP ((hG.mono fun _ h => h.1).and hx) hc hch hm
  have hlow : Tendsto (fun n => (semigroupPrefixCard (S n) (n / 4) : ℝ) / n)
      U (𝓝 0) := by
    have h := hP.tendsto (1 / 4)
    rw [hzero] at h
    have hflo (n : ℕ) : ⌊1 / (4 : ℝ) * n⌋₊ = n / 4 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 4
    simpa only [prefixDensity, hflo] using h
  have hlim := hloss.add hlow
  rw [zero_add] at hlim
  obtain ⟨n, hg, hn, hb, hsmall⟩ :=
    (hG.and (hpos.and (hB.and (hlim.eventually (gt_mem_nhds hε))))).exists
  have hsub : A n ∩ Finset.Icc 1 (n / 4) ⊆ (A n \ B n) ∪
      ((Finset.Icc 1 (n / 4)).filter (· ∈ S n)) := by
    intro x hx
    obtain ⟨hxA, hxI⟩ := Finset.mem_inter.mp hx
    by_cases h : x ∈ B n
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, hb.2 x h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, h⟩)
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_sdiff_of_subset hb.1] at hcount
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← add_div, ← Nat.cast_sub (Finset.card_le_card hb.1), ← Nat.cast_add,
    div_lt_iff₀ hn'] at hsmall
  exact hsmall.not_ge ((hbad n hg).trans (Nat.cast_le.mpr hcount))

/-- Every competing set fills all but o(n) sites in (n/4, M]. -/
theorem third_stability {c : ℝ} {M : ℕ → ℕ} (hc : 13 / 40 < c) (hch : c ≤ 1 / 3)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 60 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      M n - n / 4 ≤ A.card → ((Finset.Ioc (n / 4) (M n) \ A).card : ℝ) < ε * n := by
  have hmass := third_low_mass hc hch hM (hM.sub (tendsto_const_nhds (x := 1 / 4))) ε hε
  filter_upwards [hmass, eventually_gt_atTop 0] with n hm hn
  intro h60 A hA ha hsize
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hratio : (M n : ℝ) / n - 1 / 4 ≤ (A.card : ℝ) / n := by
    rw [sub_le_iff_le_add, ← mul_le_mul_iff_left₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne',
      div_mul_cancel₀ _ hn'.ne']
    linarith [show 4 * (M n : ℝ) ≤ 4 * A.card + n by
      exact_mod_cast (show 4 * M n ≤ 4 * A.card + n by omega)]
  apply lt_of_le_of_lt _ (hm h60 A hA ha hratio)
  apply Nat.cast_le.mpr
  have hsub : A ⊆ (A ∩ Finset.Icc 1 (n / 4)) ∪ (Finset.Ioc (n / 4) (M n) ∩ A) := by
    intro x hx
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp (hA hx)
    rcases le_or_gt x (n / 4) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨hl, h⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_Ioc.mpr ⟨h, hr⟩, hx⟩)
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsplit := Finset.card_sdiff_add_card_inter (Finset.Ioc (n / 4) (M n)) A
  rw [Nat.card_Ioc] at hsplit
  omega

end Erdos361.Reciprocal
