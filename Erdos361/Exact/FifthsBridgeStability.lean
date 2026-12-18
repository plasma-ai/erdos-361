module

public import Erdos361.Exact.FifthsBridgeControl
import Erdos361.Exact.FinalTransfer
import Erdos361.Exact.FinalLabelTransfer
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# From the switch classifications to every competitive prefix

The mass budget permits only sublinear losses on each full band
or label. Both roundings of the cutoff are allowed.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

private theorem fifths_bridge_unit_limit {i : ℕ} (hi : 0 < i) :
    Tendsto (fun n : ℕ => ((n / i : ℕ) : ℝ) / n) atTop (𝓝 (1 / (i : ℝ))) := by
  simpa using final_ratio_limit (i := 1) hi

private theorem fifths_bridge_dense_of_shapes {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s m : ℝ} {f : ℕ → ℝ} {A B : ℕ → Finset ℕ} {N : ℕ → ℕ}
    (hl : 2 / 5 < s) (hP : StandingProfile U S P a) (hm : P s = m)
    (hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 s))
    (hf : Tendsto f U (𝓝 m)) (hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n)
    (hA : ∀ᶠ n in U, A n ⊆ Icc 1 (N n))
    (hB : ∀ᶠ n in U, B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hshape : FifthsBridgeShapes U S P s) (K : ℕ) :
    ∀ᶠ n in U, FifthsBridgeDense s n (N n) K (A n) := by
  have htop : ∀ᶠ n in U, n / 3 ≤ N n := by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0),
      hN.eventually (lt_mem_nhds (show 1 / 3 < s by linarith))] with n hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : n ≤ 3 * N n := by
      exact_mod_cast (show (n : ℝ) ≤ 3 * N n by linarith [(lt_div_iff₀ hn').mp h])
    omega
  have hbudget {g : ℕ → ℕ} (h : Tendsto (fun n => (g n : ℝ) / n) U (𝓝 0)) :
      ∀ᶠ n in U, K * g n ≤ n := by
    simpa using eventual_linear_bound (k := 1) one_pos hP.le_atTop h K 0
  have hratio (i : ℕ) (hi : 0 < i) := (fifths_bridge_unit_limit hi).mono_left hP.le_atTop
  rcases hshape with he | ⟨hs, he⟩ | ⟨h, hs, μ, lam, hL, he⟩
  · have ht := final_interval_transfer hP hm hN hf hsize hA hB hloss
      (hratio 6 (by decide)) (hratio 5 (by decide)) (htop.mono fun n hn => by omega)
      (by norm_num; linarith)
    exact (hbudget ht).mono fun _ h => Or.inl h
  · have ht := final_interval_transfer hP hm hN hf hsize hA hB hloss
      (hratio 8 (by decide)) (hratio 7 (by decide)) (htop.mono fun n hn => by omega)
      (by norm_num; linarith)
    exact (hbudget ht).mono fun _ h => Or.inr (Or.inl ⟨hs, h⟩)
  · have ht := final_label_transfer hP hm (by linarith) hN hf hsize hA hB hloss hL he
    filter_upwards [h, hbudget ht] with n h ht
    exact Or.inr (Or.inr ⟨h, hs, ht⟩)

/-- A profile classification restricted to a specified class of targets. -/
def FifthsBridgeOn (s : ℝ) (D : ℕ → Prop) : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a m : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    (∀ᶠ n in U, D n) → 0 ≤ a → (∀ᶠ n in U, fifthsBridgeMass s n = m) → m ≤ P s →
    P s = m ∧ FifthsBridgeShapes U S P s

/-- Any fixed density tolerance works for all competitive avoiding sets
once the endpoint classifications are available. -/
theorem fifths_bridge_stability {s : ℝ} {N : ℕ → ℕ} {D : ℕ → Prop}
    (hc : FifthsBridgeOn s D)
    (hl : 2 / 5 < s) (hu : s < 3 / 7)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s)) (K : ℕ) :
    ∀ᶠ n in atTop, 420 ∣ n → D n → ∀ A ⊆ Icc 1 (N n), Avoids A n →
      FifthsBridgeCompetitive s n A → FifthsBridgeDense s n (N n) K A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 420 ∣ n ∧ D n ∧ ∃ A ⊆ Icc 1 (N n), Avoids A n ∧
    FifthsBridgeCompetitive s n A ∧ ¬ FifthsBridgeDense s n (N n) K A}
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
  choose! A hA hav hsize hbad using fun n (h : n ∈ G) => h.2.2
  have hpos := hU (eventually_gt_atTop 0)
  have hlim := hN.mono_left hU
  have hgood : ∀ᶠ n in U, N n ≤ n ∧ A n ⊆ Icc 1 (N n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds (show s < 1 by linarith))]
      with n hg hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp h).le, hA n hg, hav n hg⟩
  obtain ⟨m, hm, he⟩ : ∃ m : ℝ, 0 < m ∧ ∀ᶠ n in U, fifthsBridgeMass s n = m := by
    by_cases h : ∀ᶠ n in U, 11 ∣ n
    · refine ⟨max (1 / 10) (s - 9 / 28), lt_max_of_lt_left (by norm_num), ?_⟩
      exact h.mono fun _ hn => ite_eq_left hn
    · refine ⟨max (max (1 / 10) (s - 9 / 28)) ((5 * s - 1) / 11),
        lt_max_of_lt_left (lt_max_of_lt_left (by norm_num)), ?_⟩
      exact (Ultrafilter.eventually_not.mpr h).mono fun _ hn => ite_eq_right hn
  have hf : Tendsto (fun n : ℕ => m - 20 / n) U (𝓝 m) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (20 : ℝ)).mono_left hU |>.const_sub m
  have hs : ∀ᶠ n in U, m - 20 / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG, hpos, he] with n hg hn hen
    have h := hsize n hg
    unfold FifthsBridgeCompetitive at h
    rw [hen] at h
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
    exact h
  obtain ⟨S, B, P, a, hP, ha, hm', hposS, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim hm hf hs
  obtain ⟨hp, hsh⟩ := hc hP ((hG.mono fun _ h => h.1).and hposS) (hG.mono fun _ h => h.2.1) ha he hm'
  have ht := fifths_bridge_dense_of_shapes hl hP hp hlim hf hs (hG.mono hA) hB hloss hsh K
  obtain ⟨n, hg, h⟩ := (hG.and ht).exists
  exact hbad n hg h

end Erdos361.Reciprocal
