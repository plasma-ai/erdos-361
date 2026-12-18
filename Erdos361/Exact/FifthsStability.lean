module

public import Erdos361.Exact.FifthsControl
import Erdos361.Exact.FinalLabelTransfer
import Erdos361.Exact.FinalTransfer
import Erdos361.Exact.ZeroLabel
import Erdos361.UpperBound.Rows.Row14.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stability at two fifths

The two bands and both modular models can compete. A full zero label
at another cutoff transfers to two fifths before we count missing
multiples in the original set.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- A full zero label forces zero minimum scale and remains full at every cutoff. -/
theorem full_zero_label_at {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} {e : ℕ} [NeZero e] {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hx : ∀ᶠ n in U, 0 < leastPositive (S n))
    (ha : 0 ≤ a) (hs : 0 < s) (hL : LabelProfile U S s e μ lam) (he : μ 0 = s)
    (ht : 0 ≤ t) :
    a = 0 ∧ ∃ ν κ : ZMod e → ℝ, LabelProfile U S t e ν κ ∧ ν 0 = t := by
  have h := labelMass_le_width (NeZero.pos e) hP hs.le hL 0
  have hz : a = 0 := by
    rcases le_max_iff.mp h with h | h <;> linarith
  subst a
  exact ⟨rfl, zero_label_full hP hx (NeZero.pos e) hs (he ▸ hL.mass 0) ht⟩

/-- Equality at one quarter forces a full zero class wherever the
quarter bound is attained through nine twentieths. -/
theorem four_full_label {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 6 ∣ n ∧ ¬ 4 ∣ n) (hh : 1 / 16 ≤ P (1 / 4))
    (hl : 0 ≤ s) (hu : s ≤ 9 / 20) (hm : P s = s / 4) :
    ∃ μ lam : ZMod 4 → ℝ, LabelProfile U S s 4 μ lam ∧ μ 0 = s := by
  classical
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hl 4
  refine ⟨μ, lam, hL, tendsto_nhds_unique (hL.mass 0) ?_⟩
  have hlim := (hP.tendsto s).const_mul (4 : ℝ)
  rw [hm, show (4 : ℝ) * (s / 4) = s by linarith] at hlim
  apply hlim.congr'
  filter_upwards [four_core hP hd hh] with n h
  have hcard : semigroupPrefixCard (S n) ⌊s * (n : ℝ)⌋₊ =
      (labelMembers (S n) ⌊s * (n : ℝ)⌋₊ 4 0).card := by
    unfold semigroupPrefixCard
    congr 1
    ext z
    rw [mem_filter, mem_Icc, mem_labelMembers]
    refine ⟨fun ⟨⟨hz, hz'⟩, hS⟩ => ⟨hz, hz', hS, ?_⟩,
      fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1⟩⟩
    apply (ZMod.natCast_eq_zero_iff z 4).mpr
    apply h z hS
    have hle : (z : ℝ) ≤ s * n :=
      (Nat.cast_le.mpr hz').trans (Nat.floor_le (by positivity))
    exact_mod_cast (show 20 * (z : ℝ) ≤ 9 * n by
      linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)])
  simp only [prefixDensity, hcard, mul_div_assoc, Nat.cast_ofNat]

/-- Below two fifths the competitive threshold allows one lost point
per removed site. The normalized loss tends to zero. -/
theorem fifths_stable_moving (hc : FifthsProfile) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (2 / 5))) (K : ℕ) :
    ∀ᶠ n in atTop, 30 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      n / 10 ≤ A.card + (2 * n / 5 - M n) → FifthsDense n (M n) K A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 30 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    n / 10 ≤ A.card + (2 * n / 5 - M n) ∧ ¬ FifthsDense n (M n) K A}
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
  have hpos := hU (eventually_gt_atTop 0)
  have hlim := hM.mono_left hU
  have hgood : ∀ᶠ n in U, M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds (by norm_num : (2 : ℝ) / 5 < 1))]
      with n hg hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp h).le, hA n hg, hav n hg⟩
  let f (n : ℕ) := min (1 / 10) ((M n : ℝ) / n - 3 / 10)
  have hf : Tendsto f U (𝓝 (1 / 10)) := by
    simpa [f, show (2 : ℝ) / 5 - 3 / 10 = 1 / 10 by norm_num] using
      (tendsto_const_nhds (x := (1 : ℝ) / 10)).min (hlim.sub_const (3 / 10))
  have hsize : ∀ᶠ n in U, f n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG, hpos] with n hg hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := hs n hg
    have hd := hg.1
    rcases le_total (2 * n / 5) (M n) with hM | hM
    · apply (min_le_left _ _).trans
      rw [le_div_iff₀ hn']
      have hle : n ≤ 10 * (A n).card := by omega
      linarith [show (n : ℝ) ≤ 10 * (A n).card by exact_mod_cast hle]
    · apply (min_le_right _ _).trans
      rw [sub_le_iff_le_add, div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
      have hle : 10 * M n ≤ 10 * (A n).card + 3 * n := by omega
      linarith [show 10 * (M n : ℝ) ≤ 10 * (A n).card + 3 * n by exact_mod_cast hle]
  obtain ⟨S, B, P, a, hP, ha, hlo, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by norm_num) hf hsize
  have hd := (hG.mono fun _ h => h.1).and hx
  have hm : P (2 / 5) = 1 / 10 := by
    have hle : a ≤ 2 / 5 := by
      by_contra! h
      linarith [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h.le]
    linarith [(Row14.scaled_all (s := 2 / 5) le_rfl (by norm_num)).profile_le hP hd ha hle]
  have hstable : ∀ᶠ n in U, FifthsDense n (M n) K (A n) := by
    rcases hc hP hd ha hm with h | ⟨hh, h4⟩ | ⟨μ, lam, hL, he⟩
    · have hcut : ∀ᶠ n in U, n / 6 ≤ n / 5 ∧ n / 5 ≤ M n := by
        filter_upwards [hpos, hlim.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 5 < 2 / 5))]
          with n hn h
        have hle := (lt_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp h
        have : n ≤ 5 * M n := by exact_mod_cast (show (n : ℝ) ≤ 5 * M n by linarith)
        omega
      have hratio (i : ℕ) (hi : 0 < i) :
          Tendsto (fun n : ℕ => ((n / i : ℕ) : ℝ) / n) U (𝓝 (1 / (i : ℝ))) := by
        simpa using (final_ratio_limit (i := 1) hi).mono_left hU
      have ht := final_interval_transfer hP hm hlim hf hsize (hG.mono hA) hB hloss
        (hratio 6 (by decide)) (hratio 5 (by decide)) hcut (by norm_num; linarith)
      filter_upwards [eventual_linear_bound one_pos hU ht K 0] with n hn
      exact Or.inl (by simpa using hn)
    · have h6 : ∀ᶠ n in U, 6 ∣ n ∧ ¬ 4 ∣ n :=
        (hG.mono fun _ h => dvd_trans (by decide : 6 ∣ 30) h.1).and h4
      obtain ⟨μ, lam, hL, he⟩ := four_full_label hP h6 hh
        (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num) (by linarith)
      have ht := final_label_transfer hP hm (by norm_num) hlim hf hsize (hG.mono hA)
        hB hloss hL he
      filter_upwards [h4, eventual_linear_bound one_pos hU ht 100000 100000] with n hn hb
      exact Or.inr (Or.inl ⟨hn, by simpa [FourDense, Nat.mul_add] using hb⟩)
    · obtain ⟨_, ν, κ, hK, heq⟩ := full_zero_label_at hP hx ha (by norm_num) hL he
        (by norm_num : (0 : ℝ) ≤ 2 / 5)
      have ht := final_label_transfer hP hm (by norm_num) hlim hf hsize (hG.mono hA)
        hB hloss hK heq
      filter_upwards [eventual_linear_bound one_pos hU ht 1000000 100000000] with n hn
      exact Or.inr (Or.inr (by simpa [Nat.mul_add] using hn))
  obtain ⟨n, hg, h⟩ := (hG.and hstable).exists
  exact hbad n hg h

/-- A competitive prefix with either rounding is close to one of the three models. -/
theorem fifths_stable (hc : FifthsProfile) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (2 / 5))) (K : ℕ) :
    ∀ᶠ n in atTop, 30 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      n / 10 ≤ A.card → FifthsDense n (M n) K A := by
  filter_upwards [fifths_stable_moving hc hM K] with n h
  exact fun hd A hA ha hs => h hd A hA ha (hs.trans (Nat.le_add_right _ _))

end Erdos361.Reciprocal
