module

public import Erdos361.Exact.FinalTransfer
import Mathlib.Tactic.Linarith

/-!
# The interval ending at one third on multiples of sixty

A competitive profile vanishing through one quarter must be full
from there to the cutoff. Transfer that interval to the original set
with the same tolerance for both roundings.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

def ThirdExtendProfile (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → s - 1 / 4 ≤ P s → P (1 / 4) = 0

theorem third_extend_stable {s : ℝ} (hl : 19 / 60 < s) (hu : s ≤ 1 / 3)
    (hc : ThirdExtendProfile s) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 60 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      M n - n / 4 ≤ A.card → ((Ioc (n / 4) (M n) \ A).card : ℝ) < ε * n := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 60 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    M n - n / 4 ≤ A.card ∧ ε * n ≤ ((Ioc (n / 4) (M n) \ A).card : ℝ)}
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
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hU (eventually_gt_atTop 0)
  have hlim := hM.mono_left hU
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds (show s < 1 by linarith))]
      with n hg hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp h).le, hA n hg, hav n hg⟩
  have hq : Tendsto (fun n : ℕ => ((n / 4 : ℕ) : ℝ) / n) U (𝓝 (1 / 4)) := by
    simpa using (final_ratio_limit (i := 1) (j := 4) (by decide)).mono_left hU
  have hsize : ∀ᶠ n in U,
      (M n : ℝ) / n - ((n / 4 : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG] with n hg
    rw [sub_le_iff_le_add, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.sub_le_iff_le_add.mp (hs n hg)
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by linarith) (hlim.sub hq) hsize
  have hz := hc hP ((hG.mono fun _ h => h.1).and hx) ha hlo
  have hqs : 1 / 4 < s := by linarith
  have hm : P s = s - 1 / 4 := by
    linarith [Shared.profile_sub_le hP.toIsProfile hqs.le]
  have hcut : ∀ᶠ n in U, n / 4 ≤ M n ∧ M n ≤ M n := by
    filter_upwards [hpos, hlim.eventually (lt_mem_nhds hqs)] with n hn h
    have hle := (lt_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp h
    have : n ≤ 4 * M n := by exact_mod_cast (show (n : ℝ) ≤ 4 * M n by linarith)
    omega
  have ht := final_interval_transfer hP hm hlim (hlim.sub hq) hsize (hG.mono hA) hB hloss
    hq hlim hcut (by linarith)
  obtain ⟨n, hg, hn, h⟩ := (hG.and (hpos.and (ht.eventually (gt_mem_nhds hε)))).exists
  exact ((div_lt_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp h).not_ge (hbad n hg)

end Erdos361.Reciprocal
