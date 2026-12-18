module

public import Erdos361.Exact.RampShapeMargin
public import Erdos361.Exact.CoreProfile
public import Erdos361.Reciprocal.Lower
import Erdos361.Exact.RampShapeFour
import Erdos361.Exact.RampShapeLimit
import Erdos361.Exact.RampShapePositive
import Erdos361.Exact.RampShapeShift
import Erdos361.Exact.RigidZero
import Erdos361.Exact.RigidTwo
import Mathlib.Tactic.Linarith

/-!
# Stability throughout the order-five ramp

On multiples of twelve, a competing prefix between one quarter and one
third forces a profile of scale zero. Its mass propagates to one third,
where the two-class rigidity theorem applies. The pure progression
modulo four is impossible, leaving precisely the order-five model.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

/-- At the reciprocal endpoint only the mixed shape can occur. -/
theorem ramp_five_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hx : ∀ᶠ n in (U : Filter ℕ), 0 < leastPositive (S n))
    (hdiv : ∀ᶠ n in (U : Filter ℕ), 12 ∣ n)
    (hc : 1 / 4 < c) (hc' : c < 1 / 3) (hm : (2 * c - 1 / 4) / 5 ≤ P c) :
    Tendsto (fun n => ((((Finset.Icc 1 (n / 3)).filter (· ∈ S n)) \
      (multiplesInInterval (n / 3) 5 ∪
        ((Finset.Ioc (n / 4) (n / 3)).filter fun x => 5 ∣ x + n))).card : ℝ) / n)
      U (𝓝 0) := by
  have ha0 := le_antisymm (le_of_not_gt (ramp_no_positive hP hdiv hc hc' hm)) ha
  subst a
  have hmass := ramp_third_mass hP hx hdiv hc hc' hm
  obtain ⟨hgcd, hpure⟩ := ramp_four hP hdiv hmass
  have hq : ∀ᶠ n in (U : Filter ℕ), 3 < leastNondivisor n := by
    filter_upwards [hdiv, hP.le_atTop (eventually_gt_atTop 0)] with n hd hn
    by_contra! h
    have hlo := two_le_leastNondivisor n
    apply leastNondivisor_not_dvd hn
    rcases (show leastNondivisor n = 2 ∨ leastNondivisor n = 3 by omega) with h2 | h3
    · rw [h2]
      omega
    · rw [h3]
      omega
  have hmass' : 1 / ((3 : ℕ) * ((3 : ℝ) + 1)) ≤ P (1 / ((3 : ℕ) : ℝ)) := by
    norm_num
    exact hmass
  have htwo := zero_rigidity (by decide : 2 ≤ 3) hP (hq.and hx) hmass'
  exact ((rigid_two (by decide : 2 ≤ 3) hP hmass' (hq.and hx) htwo hgcd).resolve_left hpure).2.2

/-- At any fixed interior ratio every competitive set is missing
a vanishing fraction of both progressions. -/
theorem ramp_five_holes {M : ℕ → ℕ} {c : ℝ} (h₁ : 1 / 4 < c) (h₂ : c < 1 / 3)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 12 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      M n / 5 + ((M n + n) / 5 - n / 4) ≤ A.card →
      5000 * (((multiplesInInterval (M n) 5 ∪
        ((Finset.Ioc (n / 4) (M n)).filter fun x => 5 ∣ x + n)) \ A).card + 10) ≤
        min (M n) (n - 3 * M n) := by
  by_contra hfail
  rw [not_eventually] at hfail
  let D (n : ℕ) := multiplesInInterval (M n) 5 ∪
    ((Finset.Ioc (n / 4) (M n)).filter fun x => 5 ∣ x + n)
  let G : Set ℕ := {n | 12 ∣ n ∧ ∃ A ⊆ Finset.Icc 1 (M n), Avoids A n ∧
    M n / 5 + ((M n + n) / 5 - n / 4) ≤ A.card ∧
    min (M n) (n - 3 * M n) < 5000 * ((D n \ A).card + 10)}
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
  have hM : ∀ᶠ n in (U : Filter ℕ), M n ≤ n / 3 := by
    filter_upwards [hU (ramp_five_margin h₁ h₂ hlim)] with n h
    omega
  have hgood : ∀ᶠ n in (U : Filter ℕ), M n ≤ n ∧ A n ⊆ Finset.Icc 1 (M n) ∧
      Avoids (A n) n := by
    filter_upwards [hG, hM] with n h hm
    exact ⟨by omega, hA n h, hav n h⟩
  let f (n : ℕ) := (2 * ((M n : ℝ) / n) - 1 / 4) / 5 - 2 / n
  have hf : Tendsto f U (𝓝 ((2 * c - 1 / 4) / 5)) := by
    have h := (((hlim.const_mul 2).sub_const (1 / 4)).div_const 5).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    rw [sub_zero] at h
    exact h.mono_left hU
  have hsize : ∀ᶠ n in (U : Filter ℕ), f n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG, hU (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have bound := hs n h
    have hu : 8 * (M n : ℝ) ≤ 20 * (A n).card + n + 40 := by
      exact_mod_cast (show 8 * M n ≤ 20 * (A n).card + n + 40 by omega)
    unfold f
    rw [← mul_le_mul_iff_left₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne',
      div_mul_cancel₀ _ hn'.ne', div_mul_eq_mul_div, sub_mul, mul_assoc, div_mul_cancel₀ _ hn'.ne']
    linarith
  obtain ⟨S, B, P, a, hP, ha, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood (hlim.mono_left hU) (by linarith) hf hsize
  have hout := ramp_five_profile hP ha hx (hG.mono fun _ h => h.1) h₁ h₂ hm
  have hholes := ramp_mixed_limit hM ((hG.mono hA).and (hG.mono hs)) hB hloss hout
  obtain ⟨n, hg, hcount⟩ :=
    (hG.and (ramp_hole_budget hU h₁ h₂ (hlim.mono_left hU) hholes)).exists
  exact (hbad n hg).not_ge hcount

/-- The hole bound for multiples alone suffices for the finite counts. -/
theorem ramp_five_stability {M : ℕ → ℕ} {c : ℝ} (h₁ : 1 / 4 < c) (h₂ : c < 1 / 3)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 12 ∣ n → ¬ 5 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      M n / 5 + ((M n + n) / 5 - n / 4) ≤ A.card →
      5000 * ((multiplesInInterval (M n) 5 \ A).card + 10) ≤ min (M n) (n - 3 * M n) := by
  filter_upwards [ramp_five_holes h₁ h₂ hlim] with n hn
  intro hd _ A hA ha hs
  apply le_trans _ (hn hd A hA ha hs)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.subset_union_left
      (Finset.Subset.refl _))) _)

end Erdos361.Reciprocal
