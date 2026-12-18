module

public import Erdos361.UpperBound.Rows.Row5.PairCap
import Erdos361.UpperBound.General.OrderNineReceiver
import Erdos361.UpperBound.General.ThreeWindows
import Erdos361.UpperBound.General.TruncatedPairs
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public import Erdos361.Exact.FifthsBridgeStrict
public import Erdos361.Exact.FifthsBridgeBoost

/-! # Pair bounds at the intersection of the two interval masses -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ} {y : ℕ → ℕ}

private theorem fifths_bridge_pair_bound {d : ℕ} {lo C H : ℝ}
    (hP : StandingProfile U S P a) (heq : P (59 / 140) = 1 / 10)
    (hy : IsActualPeriod U S y Y) (hclass : ∀ᶠ n in U, d ∣ n)
    (hcase : (d = 420 ∧ lo = 3 / 70 ∧ C = 1 / 2 - 3 / 70) ∨
      (d = 4620 ∧ lo = 1 / 24 ∧ C = 1 / 2 - 1 / 24) ∨
      (d = 4620 ∧ lo = 1 / 100 ∧ C = 23 / 50 ∧ H = 16 / 35 ∧ y = fun n => leastPositive (S n)))
    (ha : lo < a) (haY : a ≤ Y) (hH : H ≤ 1 / 2 - Y) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : u + v ≤ H + 3 * Y / 2) :
    windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
  have haux : 420 ∣ d ∧ 0 < lo ∧ H ≤ C := by
    rcases hcase with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,_⟩ <;>
      exact ⟨by decide, by norm_num, by linarith⟩
  obtain ⟨hd, hl, hHC⟩ := haux
  have h420 := hclass.mono fun _ hn => hd.trans hn
  have h₃ := h420.mono fun _ hn => (by decide : 3 ∣ 420).trans hn
  have heven := h420.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)
  have ha₁ : a ≤ 59 / 140 := by
    by_contra! h
    have := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h.le
    linarith
  have htailMono {e : ℕ} {c : ZMod e} {C C' : ℝ} (hm : LabelTail U S e c C) (hCC : C ≤ C') :
      LabelTail U S e c C' := by
    intro ε hε
    filter_upwards [hm ε hε] with n hn z hz hcut
    apply hn z hz
    exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hcut
  have hpair {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (ht : u + v ≤ H + 3 * Y / 2) :
      windowMass P Y u + windowMass P Y v ≤ Y / 2 := by
    apply truncatedPairCap_of_saturatedWindowCeilings (C := H) hP heven hy
      (by linarith) (show 0 < P (59 / 140) by linarith) _ hu huv ht
    intro x z e b A B X Z hmin hxz hxzC he ho hb₀ hA hAB hmiss hrank hX hZ hsat htail
    have hb := hsat.mono fun _ hn => hn.1
    have hdiv := not_dvd_of_label hb₀ hb hclass
    have hT₀ : 0 ∈ A + B := by
      simpa only [add_zero] using Finset.add_mem_add hA (hAB hA)
    let _ : NeZero e := ⟨he.ne'⟩
    have hY : Y < 1 / 2 := by
      by_contra! h
      have htail₀ := htailMono (htail 0 hT₀) (show H ≤ 0 by linarith)
      obtain ⟨μ, lam, hmass⟩ := exists_labelProfile (S := S) U (s := a / 2) (by linarith) e
      have hl := labelTail_lowerWidth hP.le_atTop hmass he (le_rfl : (0 : ℝ) ≤ 0) htail₀
      have hu := labelMass_le_width he hP (by linarith) hmass 0
      rw [max_eq_left (by linarith)] at hu
      linarith [le_max_right (0 : ℝ) (a / 2 - 0)]
    exfalso
    by_cases he₁₇ : 17 ≤ e
    · apply fifths_bridge_strict (C := C) hP heq _ ha he₁₇ ho hb hclass hdiv hT₀ hrank
        (fun c hc => htailMono (htail c hc) hHC)
      exact hcase.imp_right fun h => h.imp_right fun h => ⟨h.1, h.2.1, h.2.2.1⟩
    have h105 : 105 ∣ d := (by decide : 105 ∣ 420).trans hd
    have heClass : e = 9 ∨ (e = 11 ∧ ¬ 11 ∣ d) ∨ e = 13 := by
      have hmiss105 : ¬ e ∣ 105 := fun hd => hdiv (hd.trans h105)
      have heLt : e < 17 := by omega
      have hsmall : ∀ j : Fin 17, j.val % 2 = 1 → ¬j.val ∣ 105 →
          j.val = 9 ∨ j.val = 11 ∨ j.val = 13 := by
        decide +kernel
      rcases hsmall ⟨e, heLt⟩ (Nat.odd_iff.mp ho) hmiss105 with h₉ | h₁₁ | h₁₃
      · exact Or.inl h₉
      · exact Or.inr (Or.inl ⟨h₁₁, h₁₁ ▸ hdiv⟩)
      · exact Or.inr (Or.inr h₁₃)
    rcases heClass with rfl | hp
    · have h := profile_le_of_orderNineSaturatedPair Shared.sumsetGrowth hP hy hX hZ
        (by linarith) h₃ hb hb₀ hA hAB hrank hmiss (hsat.mono fun _ hn => hn.2)
        (by linarith) (by linarith) htail
      linarith [profile_monotone hP.toIsProfile (by norm_num : (59 / 140 : ℝ) ≤ 11 / 26)]
    apply fifths_bridge_fixed_prime hP heq ha₁ _ hb₀ hb hT₀ hrank hmiss htail
    rcases hcase with ⟨_,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_,hH',rfl⟩
    · exact Or.inl ⟨hp.imp (fun h => ⟨h.1, ha⟩) (fun h => ⟨h, by linarith⟩), by linarith⟩
    · exact Or.inl ⟨Or.inr ⟨hp.resolve_left (fun h => h.2 (by decide)), ha⟩, by linarith⟩
    · have he13 := hp.resolve_left (fun h => h.2 (by decide))
      subst e
      exact Or.inr ⟨rfl, ha, hH', h420, hsat.mono fun _ hn => hn.2.orderDvd⟩
  rcases le_total u v with h | h
  · exact hpair hu h ht
  · rw [add_comm]
    exact hpair hv h (by linarith)

theorem fifths_bridge_fixed_pair (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (heq : P (59 / 140) = 1 / 10)
    (ha : 3 / 70 < a ∨ (1 / 24 < a ∧ ∀ᶠ n in U, 4620 ∣ n))
    (hy : IsActualPeriod U S y Y) : WindowPairCap P Y := by
  have haY : a ≤ Y := by
    refine Shared.le_of_eventually_le_div hP.scale hy.tendsto ?_
    filter_upwards [hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hyS hyn
    have hy₀ : 0 < y n := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_div] at hyn
      exact lt_irrefl 0 hyn
    exact_mod_cast (Nat.sInf_le ⟨hy₀, hyS⟩ : leastPositive (S n) ≤ y n)
  intro u v hu hv hb
  rcases ha with ha | ⟨ha, hd⟩
  · exact fifths_bridge_pair_bound hP heq hy h420 (Or.inl ⟨rfl,rfl,rfl⟩)
      ha haY le_rfl hu hv (by linarith)
  · exact fifths_bridge_pair_bound hP heq hy hd (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
      ha haY le_rfl hu hv (by linarith)

theorem fifths_bridge_fixed_short {u v : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 4620 ∣ n) (heq : P (59 / 140) = 1 / 10)
    (ha : 1 / 100 < a) (ha' : a ≤ 1 / 24) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : u + v ≤ 16 / 35 + 3 * a / 2) : windowMass P a u + windowMass P a v ≤ a / 2 :=
  fifths_bridge_pair_bound hP heq (leastPositive_actualPeriod hP (by linarith)) hd
    (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩)) ha le_rfl (by linarith) hu hv ht

end Erdos361.Reciprocal
