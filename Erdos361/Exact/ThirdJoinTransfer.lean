module

public import Erdos361.Exact.FinalLabelTransfer
public import Erdos361.Exact.FinalTransfer
import Erdos361.UpperBound.Rows.Row16.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stability at nineteen sixtieths

The limiting mass equals the width from one quarter to the
cutoff. Equality forces a full interval or a full zero label
modulo seven. Either condition transfers to the original prefix.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

def ThirdJoinProfile : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) →
      0 ≤ a → P (19 / 60) = 1 / 15 →
      P (1 / 4) = 0 ∨ ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S (19 / 60) 7 μ lam ∧ μ 0 = 19 / 60

def ThirdJoinDense (N n : ℕ) (A : Finset ℕ) : Prop :=
  10 ^ 10 * ((Ioc (n / 4) N \ A).card + 100) ≤ n ∨
    10 ^ 10 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n

/-- The interval construction requires this many prefix members in
both columns, even when the largest endpoint moves with the target. -/
theorem third_join_stable (hc : ThirdJoinProfile) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (19 / 60))) :
    ∀ᶠ n in atTop, 60 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      M n - n / 4 ≤ A.card → ThirdJoinDense (M n) n A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 60 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    M n - n / 4 ≤ A.card ∧ ¬ ThirdJoinDense (M n) n A}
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
  have hlim := hM.mono_left hU
  have hroom : ∀ᶠ n in U, n / 4 ≤ M n ∧ M n ≤ n := by
    filter_upwards [hU (eventually_gt_atTop 0),
      hlim.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 4 < 19 / 60)),
      hlim.eventually (gt_mem_nhds (by norm_num : (19 : ℝ) / 60 < 1))] with n hn hl hu
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ hn'] at hl
    have : n ≤ 4 * M n := by exact_mod_cast (show (n : ℝ) ≤ 4 * M n by linarith)
    exact ⟨by omega, by exact_mod_cast ((div_lt_one hn').mp hu).le⟩
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hroom] with n hg hr
    exact ⟨hr.2, hA n hg, hav n hg⟩
  have h4 : Tendsto (fun n : ℕ => ((n / 4 : ℕ) : ℝ) / n) U (𝓝 (1 / 4)) := by
    simpa using (final_ratio_limit (i := 1) (j := 4) (by decide)).mono_left hU
  have hf := hlim.sub h4
  rw [show (19 : ℝ) / 60 - 1 / 4 = 1 / 15 by norm_num] at hf
  have hsize : ∀ᶠ n in U,
      (M n : ℝ) / n - ((n / 4 : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG] with n hg
    rw [sub_le_iff_le_add, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.sub_le_iff_le_add.mp (hs n hg)
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by norm_num) hf hsize
  have hd := (hG.mono fun _ h => h.1).and hx
  have hm : P (19 / 60) = 1 / 15 := by
    have hle : a ≤ 19 / 60 := by
      by_contra! h
      linarith [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h.le]
    linarith [(Row16.scaled_all (s := 19 / 60) (by norm_num) le_rfl).profile_le hP hd ha hle]
  have hbudget {g : ℕ → ℕ} (h : Tendsto (fun n => (g n : ℝ) / n) U (𝓝 0)) :
      ∀ᶠ n in U, 10 ^ 10 * (g n + 100) ≤ n := by
    simpa only [Nat.mul_add, Nat.div_one] using
      eventual_linear_bound one_pos hU h (10 ^ 10) (10 ^ 10 * 100)
  have hstable : ∀ᶠ n in U, ThirdJoinDense (M n) n (A n) := by
    rcases hc hP hd ha hm with h | ⟨μ, lam, hL, he⟩
    · have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss
        h4 hlim (hroom.mono fun _ hr => ⟨hr.1, le_rfl⟩) (by linarith)
      exact (hbudget ht).mono fun _ hn => Or.inl hn
    · have ht := final_label_transfer hP hm (by norm_num) hlim hf hsize
        (hG.mono hA) hB hloss hL he
      exact (hbudget ht).mono fun _ hn => Or.inr hn
  obtain ⟨n, hg, h⟩ := (hG.and hstable).exists
  exact hbad n hg h

end Erdos361.Reciprocal
