module

public import Erdos361.Exact.FinalLabelTransfer
public import Erdos361.Exact.FinalTransfer
import Erdos361.UpperBound.Rows.Row26.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Transferring the two shapes at eleven thirty-sixths -/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

def ThirteenJoinProfile : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
    0 ≤ a → P (11 / 36) = 1 / 18 → P (1 / 4) = 0 ∨
      ∃ μ lam : ZMod 13 → ℝ, LabelProfile U S (11 / 36) 13 μ lam ∧ μ 0 = 11 / 36

def ThirteenJoinDense (N n : ℕ) (A : Finset ℕ) : Prop :=
  100000 * (Ioc (n / 4) N \ A).card ≤ n ∨
    10 ^ 12 * ((multiplesInInterval N 13 \ A).card + 1) ≤ n / 12

/-- In either column the interval witness guarantees the short
prefix at least the size of the interval above one quarter. -/
theorem thirteen_join_stable (hc : ThirteenJoinProfile) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (11 / 36))) :
    ∀ᶠ n in atTop, 4620 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      M n - n / 4 ≤ A.card → ThirteenJoinDense (M n) n A := by
  classical
  let s : ℝ := 11 / 36
  have hl : 1 / 4 < s := by norm_num [s]
  have hu : s < 1 := by norm_num [s]
  change Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s) at hM
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 4620 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    M n - n / 4 ≤ A.card ∧ ¬ ThirteenJoinDense (M n) n A}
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
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds hu)]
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
  have hd := (hG.mono fun _ h => h.1).and hx
  have hb := Shared.profileLeOfThreshold U S P 4620 (11 / 36) _
    hP.toIsProfile (by norm_num) ((hd.mono fun _ hn => hn.1).and hP.omits)
    (Row26.holds (11 / 36) (by norm_num) (by norm_num))
  norm_num at hb
  have hm : P s = s - 1 / 4 := by dsimp [s] at hlo ⊢; linarith
  rcases hc hP hd ha (by change P s = _; rw [hm]; norm_num [s]) with hz | ⟨μ, lam, hL, he⟩
  · have hcut : ∀ᶠ n in U, n / 4 ≤ M n ∧ M n ≤ M n := by
      filter_upwards [hpos, hlim.eventually (lt_mem_nhds hl)] with n hn h
      have hle := (lt_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp h
      have : n ≤ 4 * M n := by exact_mod_cast (show (n : ℝ) ≤ 4 * M n by linarith)
      omega
    have ht := final_interval_transfer hP hm hlim (hlim.sub hq) hsize (hG.mono hA) hB hloss
      hq hlim hcut (by linarith)
    obtain ⟨n, hg, h⟩ := (hG.and (eventual_linear_bound one_pos hU ht 100000 0)).exists
    exact hbad n hg (Or.inl (by simpa using h))
  · have ht := final_label_transfer hP hm (by norm_num [s]) hlim (hlim.sub hq) hsize
      (hG.mono hA) hB hloss hL he
    obtain ⟨n, hg, h⟩ := (hG.and
      (eventual_linear_bound (k := 12) (by decide) hU ht (10 ^ 12) (10 ^ 12))).exists
    exact hbad n hg (Or.inr (by simpa [Nat.mul_add] using h))

end Erdos361.Reciprocal
