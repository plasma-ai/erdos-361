module

public import Erdos361.Exact.RampMoreProfile
public import Erdos361.Exact.OrderFiveConductor
public import Erdos361.Exact.RampShapePostExtend
import Erdos361.Exact.ZeroFive
import Erdos361.Exact.RampMoreDouble
import Erdos361.Exact.CriticalLimitBound
import Mathlib.Tactic.Linarith

/-!
# Stability up to the order-five transition

The positive minimum is excluded through three eighths. Beyond that
point the zero minimum case still gives the full model, so the only
remaining input on the open interval is to exclude positive minima.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

theorem ramp_more_margin {M : ℕ → ℕ} {c : ℝ} (h₁ : 1 / 3 < c) (h₂ : c < 17 / 36)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, n / 4 + 20 ≤ M n ∧ n / 3 ≤ M n ∧ 55 * M n ≤ 26 * n := by
  filter_upwards [hlim.eventually (lt_mem_nhds h₁),
    hlim.eventually (gt_mem_nhds (by linarith : c < 26 / 55)),
    eventually_ge_atTop 240] with n hl hu hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hn'] at hl
  rw [div_lt_iff₀ hn'] at hu
  have hlow : n ≤ 3 * M n := by exact_mod_cast (show (n : ℝ) ≤ 3 * M n by linarith)
  exact ⟨by omega, by omega, by exact_mod_cast (show 55 * (M n : ℝ) ≤ 26 * n by linarith)⟩

/-- Missing sites of any model transfer from the monoid to the avoiding
set when both prefixes have the same limiting density. -/
theorem ramp_more_limit {U : Ultrafilter ℕ} {M : ℕ → ℕ} {S : ℕ → AddSubmonoid ℕ}
    {A B D : ℕ → Finset ℕ} {f : ℕ → ℝ} {P : ℝ → ℝ} {a c : ℝ}
    (hP : StandingProfile U S P a)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 c))
    (hf : Tendsto f U (𝓝 (P c)))
    (hsize : ∀ᶠ n in (U : Filter ℕ), f n ≤ ((A n).card : ℝ) / n)
    (hA : ∀ᶠ n in (U : Filter ℕ), A n ⊆ Finset.Icc 1 (M n))
    (hB : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hh : Tendsto (fun n => ((D n \ ((Finset.Icc 1 (M n)).filter (· ∈ S n))).card : ℝ) / n)
      U (𝓝 0)) :
    Tendsto (fun n => ((D n \ A n).card : ℝ) / n) U (𝓝 0) := by
  have hpref := Shared.profileAlongCutoffs U S P hP.toIsProfile M c hlim
  have hright := (hh.add hpref).sub (hf.sub hloss)
  rw [zero_add, sub_zero, sub_self] at hright
  apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) _ hright
  filter_upwards [hA, hB, hsize] with n ha hb hs
  let C := (Finset.Icc 1 (M n)).filter (· ∈ S n)
  have hsub : B n ⊆ C :=
    fun x hx => Finset.mem_filter.mpr ⟨ha (hb.1 hx), hb.2 x hx⟩
  have hcount : (D n \ A n).card + (B n).card ≤ (D n \ C).card + C.card := by
    calc
      _ ≤ (D n \ B n).card + (B n).card := Nat.add_le_add_right
        (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hb.1)) _
      _ ≤ _ := by
        rw [Finset.card_sdiff_add_card, Finset.card_sdiff_add_card]
        exact Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl _) hsub)
  have hbound : ((D n \ A n).card : ℝ) / n + (B n).card / (n : ℝ) ≤
      ((D n \ C).card : ℝ) / n + (C.card : ℝ) / n := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg n)
  change ((D n \ A n).card : ℝ) / n ≤ ((D n \ C).card : ℝ) / n + (C.card : ℝ) / n -
    (f n - (((A n).card : ℝ) - (B n).card) / n)
  rw [sub_div]
  linarith only [hbound, hs]

/-- On the open interval it suffices to force a conductor for a
competitive profile with positive minimum scale. -/
def OrderFivePositive (c : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n)) →
    0 < a → P c = (2 * c - 1 / 4) / 5 → Row10.HasConductor U S 5 c

/-- Competitive sets miss only a vanishing fraction of the multiples
of five if the positive minimum case is excluded. -/
theorem ramp_more_model {M : ℕ → ℕ} {c : ℝ} (h₁ : 1 / 3 < c) (h₂ : c < 17 / 36)
    (hpos : 3 / 8 < c → OrderFivePositive c)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) (K : ℕ) :
    ∀ᶠ n in atTop, 6 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      M n / 5 + ((M n + n) / 5 - n / 4) ≤ A.card →
      K * ((rampModelFive (M n) n \ A).card + 10) ≤ M n := by
  by_contra hfail
  rw [not_eventually] at hfail
  let D (n : ℕ) := rampModelFive (M n) n
  let G : Set ℕ := {n | 6 ∣ n ∧ ∃ A ⊆ Finset.Icc 1 (M n), Avoids A n ∧
    M n / 5 + ((M n + n) / 5 - n / 4) ≤ A.card ∧
    M n < K * ((D n \ A).card + 10)}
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
  have hM : ∀ᶠ n in (U : Filter ℕ), n / 4 + 20 ≤ M n ∧ n / 3 ≤ M n ∧ 55 * M n ≤ 26 * n :=
    hU (ramp_more_margin h₁ h₂ hlim)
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
  have hd : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n := hG.mono fun _ h => h.1
  have heq := le_antisymm (ramp_more_cap hP hd h₁.le h₂.le) hm
  have hhalf : ∀ᶠ n in U, 2 * M n ≤ n := hM.mono fun _ h => by omega
  have hz : a = 0 := by
    rcases le_or_gt c (3 / 8) with hc | hc
    · exact ramp_more_zero hP ha hd h₁ hc hm
    rcases ha.eq_or_lt with hz | hp
    · exact hz.symm
    exact (order_five_conductor hP h₁.le h₂.le (hpos hc hP (hd.and hx) hp heq) hm).1
  subst a
  have hh := zero_five_profile hP (hd.and hx) h₁ h₂ hm hhalf
  rw [← heq] at hf
  have hholes := ramp_more_limit (D := fun n => rampModelFive (M n) n) hP
    (hlim.mono_left hU) hf hsize (hG.mono hA) hB hloss hh
  obtain ⟨n, hg, hm, hcount⟩ := (hG.and (hM.and
    (eventual_linear_bound (by decide : 0 < 3) hU hholes K (K * 10)))).exists
  have hb := hbad n hg
  rw [Nat.mul_add] at hb
  exact hb.not_ge (hcount.trans hm.2.1)

/-- The finite comparison needs only the first progression at a fixed tolerance. -/
theorem ramp_more_holes {M : ℕ → ℕ} {c : ℝ} (h₁ : 1 / 3 < c) (h₂ : c < 17 / 36)
    (hpos : 3 / 8 < c → OrderFivePositive c)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 6 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      M n / 5 + ((M n + n) / 5 - n / 4) ≤ A.card →
      5000 * ((multiplesInInterval (M n) 5 \ A).card + 10) ≤ M n := by
  filter_upwards [ramp_more_model h₁ h₂ hpos hlim 5000] with n h
  intro h6 A hA ha hs
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.subset_union_left
      (Finset.Subset.refl A))) _)).trans (h h6 A hA ha hs)

end Erdos361.Reciprocal
