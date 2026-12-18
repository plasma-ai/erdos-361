module

public import Erdos361.Exact.FinalTransfer
import Erdos361.UpperBound.Rows.Row17.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Transferring equality on the plateau above one third

The order-seven bound at thirteen thirty-sixths caps the whole
prefix. Thus the profile of a competitive set attains equality,
and a full interval transfers back to the original set.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

def ThirdPlateauProfile (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) →
      0 ≤ a → P s = 1 / 12 → P (1 / 3) - P (1 / 4) = 1 / 12

theorem third_plateau_room {s : ℝ} (hl : 1 / 3 < s) (hu : s < 13 / 36) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, n / 3 < M n ∧ 5 * M n ≤ 2 * n := by
  filter_upwards [eventually_gt_atTop 0, hM.eventually (lt_mem_nhds hl),
    hM.eventually (gt_mem_nhds hu)] with n hn hlo hhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  have : n < 3 * M n := by exact_mod_cast (show (n : ℝ) < 3 * M n by linarith)
  exact ⟨by omega, by exact_mod_cast (show 5 * (M n : ℝ) ≤ 2 * n by linarith)⟩

/-- A prefix with at least one twelfth of the target in members
misses only a sublinear number of sites between a quarter and a third. -/
theorem third_plateau_stable {s : ℝ} (hl : 1 / 3 < s) (hu : s < 13 / 36)
    (hc : ThirdPlateauProfile s) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) (K : ℕ) :
    ∀ᶠ n in atTop, 60 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n → n / 12 ≤ A.card →
      K * (Ioc (n / 4) (n / 3) \ A).card ≤ n := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 60 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    n / 12 ≤ A.card ∧ n < K * (Ioc (n / 4) (n / 3) \ A).card}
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
  have hroom : ∀ᶠ n in U, n / 3 < M n ∧ 5 * M n ≤ 2 * n := hU (third_plateau_room hl hu hM)
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hroom] with n hg hr
    exact ⟨by omega, hA n hg, hav n hg⟩
  have hratio (i : ℕ) (hi : 0 < i) :
      Tendsto (fun n : ℕ => ((n / i : ℕ) : ℝ) / n) U (𝓝 (1 / (i : ℝ))) := by
    simpa using (final_ratio_limit (i := 1) hi).mono_left hU
  have hf := hratio 12 (by decide)
  push_cast at hf
  have hsize : ∀ᶠ n in U, ((n / 12 : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG] with n hg
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hs n hg)) (Nat.cast_nonneg _)
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by norm_num) hf hsize
  have hd := (hG.mono fun _ h => h.1).and hx
  have hm : P s = 1 / 12 := by
    have hle : a ≤ 13 / 36 := by
      by_contra! h
      linarith [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale s (hu.trans h).le]
    have hcap := (Row17.scaled_all (s := 13 / 36) le_rfl (by norm_num)).profile_le hP hd ha hle
    linarith [Shared.profile_monotone hP.toIsProfile hu.le]
  have hfull := hc hP hd ha hm
  have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss
    (hratio 4 (by decide)) (hratio 3 (by decide)) (hroom.mono fun _ hr => by omega)
    (by norm_num; linarith)
  obtain ⟨n, hg, h⟩ := (hG.and (eventual_linear_bound one_pos hU ht K 0)).exists
  exact (hbad n hg).not_ge (by simpa using h)

end Erdos361.Reciprocal
