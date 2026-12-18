module

public import Erdos361.Exact.FinalTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Recovering the first band on the rising order-ten segment -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- A profile reaching the linear count has a full first band. -/
def TenRiseControl (s : ℝ) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
    s - 27 / 110 ≤ P s → P s = s - 27 / 110 ∧ P (1 / 10) - P (1 / 11) = 1 / 110

/-- The same density threshold applies to the original prefix and the
prefix left by complementary pairing at the reflected cutoff. -/
theorem ten_rise_stable {s : ℝ} (hl : 921 / 3080 < s) (hu : s < 3 / 10)
    (hc : TenRiseControl s) {M : ℕ → ℕ} (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 4620 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      M n - 27 * n / 110 ≤ A.card → ((Ioc (n / 11) (n / 10) \ A).card : ℝ) < ε * n := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 4620 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    M n - 27 * n / 110 ≤ A.card ∧ ε * n ≤ ((Ioc (n / 11) (n / 10) \ A).card : ℝ)}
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
  have hq : Tendsto (fun n : ℕ => ((27 * n / 110 : ℕ) : ℝ) / n) U (𝓝 (27 / 110)) := by
    simpa using (final_ratio_limit (i := 27) (j := 110) (by decide)).mono_left hU
  have hsize : ∀ᶠ n in U,
      (M n : ℝ) / n - ((27 * n / 110 : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG] with n hg
    rw [sub_le_iff_le_add, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_iff_le_add.mp (hs n hg))
      (Nat.cast_nonneg _)
  obtain ⟨S, B, P, a, hP, -, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by linarith) (hlim.sub hq) hsize
  obtain ⟨hm, hfull⟩ := hc hP ((hG.mono fun _ h => h.1).and hx) hlo
  have h11 : Tendsto (fun n : ℕ => ((n / 11 : ℕ) : ℝ) / n) U (𝓝 (1 / 11)) := by
    simpa using (final_ratio_limit (i := 1) (j := 11) (by decide)).mono_left hU
  have h10 : Tendsto (fun n : ℕ => ((n / 10 : ℕ) : ℝ) / n) U (𝓝 (1 / 10)) := by
    simpa using (final_ratio_limit (i := 1) (j := 10) (by decide)).mono_left hU
  have hcut : ∀ᶠ n in U, n / 11 ≤ n / 10 ∧ n / 10 ≤ M n := by
    filter_upwards [hpos, h10.eventually_lt hlim (by linarith)] with n hn h
    rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
    exact ⟨by omega, Nat.cast_le.mp h.le⟩
  have ht := final_interval_transfer hP hm hlim (hlim.sub hq) hsize (hG.mono hA) hB hloss
    h11 h10 hcut (by linarith)
  obtain ⟨n, hg, hn, h⟩ := (hG.and (hpos.and (ht.eventually (gt_mem_nhds hε)))).exists
  exact ((div_lt_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp h).not_ge (hbad n hg)

end Erdos361.Reciprocal
