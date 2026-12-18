module

public import Erdos361.Exact.CoreProfile
public import Erdos361.Reciprocal.Lower
import Erdos361.Exact.CriticalLimitBound
import Erdos361.Exact.RigidLev
import Erdos361.Exact.RigidPositive
import Erdos361.Exact.RigidTwo
import Erdos361.Exact.RigidZero
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Three shapes for the prefix at two thirds

Counting complementary pairs leaves a weaker threshold on the prefix
than in the reciprocal upper bound. At this threshold the three
limiting models still force arbitrarily small relative hole counts.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

/-- Each alternative describes only the terms needed for the corresponding
upper bound. The right edge of the prefix includes n / 3. -/
inductive ThirdPrefix (K n : ℕ) (A : Finset ℕ) : Prop where
  | interval (h : K * ((Finset.Ioc (n / 4) (n / 3) \ A).card + 1) ≤ n)
  | multiples (h : K * ((multiplesInInterval (n / 3) 4 \ A).card + 1) ≤ n)
  | mixed (h5 : ¬ 5 ∣ n)
      (h : K * ((multiplesInInterval (n / 3) 5 \ A).card + 1) ≤ n)
      (hnear : K * ((((Finset.Ioc (n / 4) (n / 3)).filter fun x => 5 ∣ x + n) \ A).card + 1) ≤ n)

/-- The two progressions fit the threshold without rounding loss. -/
private theorem mixed_size (n : ℕ) :
    (multiplesInInterval (n / 3) 5 ∪
      ((Finset.Ioc (n / 4) (n / 3)).filter fun x => 5 ∣ x + n)).card ≤
      n / 3 - n / 4 := by
  let Q := (Finset.Ioc (n / 4) (n / 3)).filter fun x => 5 ∣ x + n
  have hQ : Q.card ≤ (Finset.Ioc (n / 4) ((n / 3 + n) / 5)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x + n) / 5)
    · intro x hx
      obtain ⟨hx, hd⟩ := Finset.mem_filter.mp hx
      obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hx
      change (x + n) / 5 ∈ Finset.Ioc _ _
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro x hx y hy he
      have hd := (Finset.mem_filter.mp hx).2
      have hd' := (Finset.mem_filter.mp hy).2
      dsimp at he
      omega
  rw [Nat.card_Ioc] at hQ
  apply (Finset.card_union_le _ _).trans
  rw [multiplesInInterval_card _ (by decide : 0 < 5)]
  change n / 3 / 5 + Q.card ≤ n / 3 - n / 4
  omega

private theorem prefix_holes {U : Ultrafilter ℕ} {A B C D : ℕ → Finset ℕ}
    (K : ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hcard : ∀ᶠ n in (U : Filter ℕ), (D n).card ≤ (A n).card)
    (hsub : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ B n ⊆ C n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hout : Tendsto (fun n => ((C n \ D n).card : ℝ) / n) U (𝓝 0)) :
    ∀ᶠ n in (U : Filter ℕ), K * ((D n \ A n).card + 1) ≤ n := by
  have h := model_holes_limit hcard hsub hloss hout
  simpa [Nat.mul_add] using eventual_linear_bound (k := 1) (by decide) hU h K K

private theorem third_cutoff_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((n / k : ℕ) : ℝ) / n) atTop (𝓝 (1 / (k : ℝ))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : Tendsto (fun n : ℕ => (⌊(1 / (k : ℝ)) * n⌋₊ : ℝ) / n) atTop
      (𝓝 (1 / (k : ℝ))) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by positivity)))
  simpa only [div_mul_eq_mul_div, one_mul, Nat.floor_div_eq_div] using h

/-- The holes in the interval model are controlled by the profile
through one quarter. -/
private theorem interval_outside {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hlow : P (1 / ((3 : ℕ) + 1 : ℝ)) = 0) :
    Tendsto (fun n => ((((Finset.Icc 1 (n / 3)).filter (· ∈ S n)) \
      (Finset.Ioc (n / 4) (n / 3))).card : ℝ) / n) U (𝓝 0) := by
  have h := hP.tendsto (1 / ((3 : ℕ) + 1 : ℝ))
  rw [hlow] at h
  have ht : Tendsto (fun n => (semigroupPrefixCard (S n) (n / 4) : ℝ) / n) U (𝓝 0) := by
    simpa only [prefixDensity, div_mul_eq_mul_div, one_mul, ← Nat.cast_add_one,
      Nat.floor_div_eq_div] using h
  apply ht.congr'
  filter_upwards with n
  have he : ((Finset.Icc 1 (n / 3)).filter (· ∈ S n)) \ Finset.Ioc (n / 4) (n / 3) =
      (Finset.Icc 1 (n / 4)).filter (· ∈ S n) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    grind
  rw [he]
  rfl

private theorem third_prefix_limit {U : Ultrafilter ℕ} {A : ℕ → Finset ℕ}
    (K : ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hgood : ∀ᶠ n in (U : Filter ℕ), 6 ∣ n ∧ A n ⊆ Finset.Icc 1 (n / 3) ∧
      Avoids (A n) n ∧ n / 3 - n / 4 ≤ (A n).card) :
    ∀ᶠ n in (U : Filter ℕ), ThirdPrefix K n (A n) := by
  have hk : 2 ≤ 3 := by decide
  have hM := (third_cutoff_limit (k := 3) (by decide)).mono_left hU
  have hf := hM.sub ((third_cutoff_limit (k := 4) (by decide)).mono_left hU)
  rw [show (1 : ℝ) / (3 : ℕ) - 1 / (4 : ℕ) = 1 / ((3 : ℕ) * ((3 : ℕ) + 1) : ℝ) by
    norm_num] at hf
  have hsets : ∀ᶠ n in (U : Filter ℕ), n / 3 ≤ n ∧ A n ⊆ Finset.Icc 1 (n / 3) ∧
      Avoids (A n) n :=
    hgood.mono fun n hn => ⟨Nat.div_le_self n _, hn.2.1, hn.2.2.1⟩
  have hsize : ∀ᶠ n in (U : Filter ℕ),
      ((n / 3 : ℕ) : ℝ) / n - ((n / 4 : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hgood] with n hg
    have h : n / 3 ≤ (A n).card + n / 4 := by omega
    rw [sub_le_iff_le_add, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg n)
  obtain ⟨S, B, P, a, hP, ha, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hsets hM (by positivity) hf hsize
  let C (n : ℕ) := (Finset.Icc 1 (n / 3)).filter (· ∈ S n)
  have hsub : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ B n ⊆ C n := by
    filter_upwards [hgood, hB] with n hg hb
    exact ⟨hb.1, fun x hx => Finset.mem_filter.mpr ⟨hg.2.1 (hb.1 hx), hb.2 x hx⟩⟩
  have hdiv : ∀ᶠ n : ℕ in U, ∀ j : ℕ, 0 < j → j ≤ 3 → j ∣ n := by
    filter_upwards [hgood] with n hg
    intro j hj hj3
    interval_cases j <;> omega
  rcases ha.eq_or_lt with he | hp
  · subst a
    have hmul (hout : Tendsto (fun n => ((C n \ multiplesInInterval (n / 3) 4).card : ℝ) / n)
        U (𝓝 0)) : ∀ᶠ n in (U : Filter ℕ), ThirdPrefix K n (A n) := by
      have hc : ∀ᶠ n in (U : Filter ℕ), (multiplesInInterval (n / 3) 4).card ≤ (A n).card := by
        filter_upwards [hgood] with n hg
        rw [multiplesInInterval_card _ (by decide : 0 < 4)]
        omega
      exact (prefix_holes K hU hc hsub hloss hout).mono fun _ h => ThirdPrefix.multiples h
    by_cases hgcd : ∀ᶠ n in U, (C n).gcd id = 4
    · apply hmul
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [hgcd] with n hg
      have hsub : C n ⊆ multiplesInInterval (n / 3) 4 := by
        intro x hx
        have hd : 4 ∣ x := hg ▸ Finset.gcd_dvd (f := id) hx
        obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
        exact Finset.mem_image.mpr ⟨x / 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Nat.mul_div_cancel' hd⟩
      simp [Finset.sdiff_eq_empty_iff_subset.mpr hsub]
    have hne := Ultrafilter.eventually_not.mpr hgcd
    have hlim : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 (P (1 / (3 : ℕ)))) :=
      Shared.profileAlongCutoffs U S P hP.toIsProfile _ _ hM
    obtain ⟨_, hgcd, _⟩ := rigid_lev (S := S) hU hk hm hlim (by
      filter_upwards [hdiv, hP.omits, hne] with n hd hn hg
      exact ⟨hd, hn, Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.mp hx).2, hg⟩)
    have hS : ∀ᶠ n in U, 3 < leastNondivisor n ∧ 0 < leastPositive (S n) := by
      filter_upwards [hdiv, hx, hU (eventually_gt_atTop 0)] with n hd hx hn
      refine ⟨?_, hx⟩
      by_contra! hq
      exact leastNondivisor_not_dvd hn (hd _ (by have := two_le_leastNondivisor n; omega) hq)
    have htwo := zero_rigidity hk hP hS hm
    rcases rigid_two hk hP hm hS htwo hgcd with hout | ⟨_, hcop, hout⟩
    · exact hmul hout
    have hh := prefix_holes K hU (hgood.mono fun n hg => (mixed_size n).trans hg.2.2.2)
      hsub hloss hout
    filter_upwards [hh, hcop] with n hh hc
    have h5 : ¬ 5 ∣ n := by
      intro h5
      have := hc.symm.gcd_eq_one
      rw [Nat.gcd_eq_left h5] at this
      omega
    refine ThirdPrefix.mixed h5 ?_ ?_
    · exact le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Finset.card_le_card
        (Finset.sdiff_subset_sdiff Finset.subset_union_left (Finset.Subset.refl _))))) hh
    · exact le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Finset.card_le_card
        (Finset.sdiff_subset_sdiff Finset.subset_union_right (Finset.Subset.refl _))))) hh
  · have hlow := rigid_positive hP hk hdiv hp hm
    have hc : ∀ᶠ n in (U : Filter ℕ), (Finset.Ioc (n / 4) (n / 3)).card ≤ (A n).card := by
      filter_upwards [hgood] with n hg
      rw [Nat.card_Ioc]
      exact hg.2.2.2
    exact (prefix_holes K hU hc hsub hloss (interval_outside hP hlow)).mono fun _ h =>
      ThirdPrefix.interval h

/-- Any fixed linear margin on missing sites eventually holds for one
of the three models, even at the smaller threshold from pair counting. -/
theorem two_thirds_shapes (K : ℕ) :
    ∀ᶠ n in atTop, 6 ∣ n → ∀ A ⊆ Finset.Icc 1 (n / 3), Avoids A n →
      n / 3 - n / 4 ≤ A.card → ThirdPrefix K n A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 6 ∣ n ∧ ∃ A ⊆ Finset.Icc 1 (n / 3), Avoids A n ∧
    n / 3 - n / 4 ≤ A.card ∧ ¬ ThirdPrefix K n A}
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
  have hgood := hG.mono fun n h => And.intro h.1
    (And.intro (hA n h) (And.intro (hav n h) (hs n h)))
  obtain ⟨n, hn, h⟩ := (hG.and (third_prefix_limit K hU hgood)).exists
  exact hbad n hn h

end Erdos361.Reciprocal
