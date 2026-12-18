module

public import Erdos361.Exact.CoreProfile
public import Erdos361.Exact.ElevenProfileDefs
public import Erdos361.Reciprocal.Lower
import Erdos361.UpperBound.General.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Recovering the first band from the limiting profile

A competing set loses few sites on passage to a monoid. If the
monoid already uses its entire mass budget, the set must occupy
almost every site in each interval or residue class of full density.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

private theorem ten_missing {A B C T : Finset ℕ} {M : ℕ} {S : AddSubmonoid ℕ}
    (hA : A ⊆ Icc 1 M) (hB : B ⊆ A) (hb : ∀ x ∈ B, x ∈ S)
    (hT : T ⊆ C) (ht : ∀ x ∈ T, x ∈ Icc 1 M ∧ x ∈ S) :
    (C \ A).card + B.card + T.card ≤ semigroupPrefixCard S M + C.card := by
  classical
  have hsub : B ∪ (T \ A) ⊆ (Icc 1 M).filter (· ∈ S) := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_filter.mpr ⟨hA (hB h), hb x h⟩
    exact mem_filter.mpr (ht x (mem_sdiff.mp h).1)
  have hdis : Disjoint B (T \ A) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (hB hx)
  have hbound : (B ∪ (T \ A)).card ≤ semigroupPrefixCard S M := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hbound
  have hi := card_le_card (inter_subset_inter hT (Subset.refl A))
  have := card_sdiff_add_card_inter C A
  have := card_sdiff_add_card_inter T A
  omega

private theorem ten_holes {A B : Finset ℕ} {u v M : ℕ} {S : AddSubmonoid ℕ}
    (hu : u ≤ v) (hv : v ≤ M) (hA : A ⊆ Icc 1 M) (hB : B ⊆ A)
    (hb : ∀ x ∈ B, x ∈ S) :
    (Ioc u v \ A).card + B.card + semigroupPrefixCard S v ≤
      semigroupPrefixCard S M + (v - u) + semigroupPrefixCard S u := by
  classical
  let T := (Ioc u v).filter (· ∈ S)
  have h := ten_missing (T := T) (C := Ioc u v) hA hB hb (filter_subset _ _) (by
    intro x hx
    obtain ⟨hx', hs⟩ := mem_filter.mp hx
    have := mem_Ioc.mp hx'
    exact ⟨mem_Icc.mpr (by omega), hs⟩)
  rw [Nat.card_Ioc] at h
  have hs : semigroupPrefixCard S v = semigroupPrefixCard S u + T.card :=
    Shared.semigroupPrefixCard_eq_add S hu
  omega

private theorem eleven_holes {A B : Finset ℕ} {M : ℕ} {S : AddSubmonoid ℕ}
    (hA : A ⊆ Icc 1 M) (hB : B ⊆ A) (hb : ∀ x ∈ B, x ∈ S) :
    11 * ((multiplesInInterval M 11 \ A).card + B.card + (labelMembers S M 11 0).card) ≤
      11 * semigroupPrefixCard S M + M := by
  have hT : labelMembers S M 11 0 ⊆ multiplesInInterval M 11 := by
    intro x hx
    obtain ⟨h₀, h₁, _, hz⟩ := mem_labelMembers.mp hx
    have hd := (ZMod.natCast_eq_zero_iff x 11).mp hz
    exact mem_image.mpr ⟨x / 11, mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd h₀ hd) (by decide), by omega⟩, Nat.mul_div_cancel' hd⟩
  have h := ten_missing hA hB hb hT (by
    intro x hx
    obtain ⟨h₀, h₁, hs, _⟩ := mem_labelMembers.mp hx
    exact ⟨mem_Icc.mpr ⟨h₀, h₁⟩, hs⟩)
  rw [multiplesInInterval_card _ (by decide : 0 < 11)] at h
  omega

private theorem ten_limit {i j : ℕ} (hj : 0 < j) :
    Tendsto (fun n : ℕ => ((i * n / j : ℕ) : ℝ) / n) atTop (𝓝 ((i : ℝ) / j)) := by
  apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
  refine Eventually.of_forall fun n => ?_
  have h := Shared.abs_floor_sub_le (show 0 ≤ (i : ℝ) / j by positivity) n
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div] at h
  rw [div_mul_eq_mul_div, ← Nat.cast_mul]
  exact h

/-- Transfer either full-density conclusion to the original set.
The extra alternative is needed only at the tie with order eleven. -/
theorem ten_stability_cases {d : ℕ} {ramp : Prop}
    (hshape : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
      StandingProfile U S P a → (∀ᶠ n in U, d ∣ n ∧ 0 < leastPositive (S n)) →
      3 / 55 ≤ P (3 / 10) → P (3 / 10) = 3 / 55 ∧
        (P (1 / 10) - P (1 / 11) = 1 / 110 ∨ ramp ∧ ElevenFull U S 11))
    (K : ℕ) :
    ∀ᶠ n in atTop, d ∣ n → ∀ A ⊆ Icc 1 (3 * n / 10), Avoids A n →
      3 * n / 55 ≤ A.card → K * (Ioc (n / 11) (n / 10) \ A).card ≤ n ∨
        ramp ∧ K * (multiplesInInterval (3 * n / 10) 11 \ A).card ≤ n := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | d ∣ n ∧ ∃ A ⊆ Icc 1 (3 * n / 10), Avoids A n ∧
    3 * n / 55 ≤ A.card ∧ n < K * (Ioc (n / 11) (n / 10) \ A).card ∧
    (ramp → n < K * (multiplesInInterval (3 * n / 10) 11 \ A).card)}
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
  let M (n : ℕ) := 3 * n / 10
  have hgood : ∀ᶠ n in (U : Filter ℕ), M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n :=
    hG.mono fun n hn => ⟨by unfold M; omega, hA n hn, hav n hn⟩
  have hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 (3 / 10)) := by
    simpa [M] using (ten_limit (i := 3) (j := 10) (by decide)).mono_left hU
  have hf : Tendsto (fun n => ((3 * n / 55 : ℕ) : ℝ) / n) U (𝓝 (3 / 55)) := by
    simpa using (ten_limit (i := 3) (j := 55) (by decide)).mono_left hU
  obtain ⟨S, B, P, a, hP, _, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hM (by norm_num : (0 : ℝ) < 3 / 55) hf
      (hG.mono fun n hn => div_le_div_of_nonneg_right (Nat.cast_le.mpr (hs n hn)) (Nat.cast_nonneg n))
  obtain ⟨he, hfill⟩ := hshape hP ((hG.mono fun _ h => h.1).and hx) hm
  have hp := Shared.profileAlongCutoffs U S P hP.toIsProfile M _ hM
  rcases hfill with hfill | ⟨hramp, hfill⟩
  case inr =>
    have heq (n : ℕ) : ⌊(3 / 10 : ℝ) * n⌋₊ = M n := by
      rw [div_mul_eq_mul_div]
      simpa [M] using Nat.floor_div_eq_div (K := ℝ) (3 * n) 10
    unfold ElevenFull at hfill
    simp only [heq, Nat.cast_ofNat] at hfill
    have hlim := ((((hp.sub hf).add hloss).const_mul 11).add hM |>.sub hfill).const_mul (K : ℝ)
    have hfalse : 11 ≤ (K : ℝ) * (11 * (P (3 / 10) - 3 / 55 + 0) + 3 / 10 - 3 / 10) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [hG, hB, hU (eventually_gt_atTop 0)] with n hn hb hn0
      have h := eleven_holes (M := M n) (hA n hn) hb.1 hb.2
      have hreal : (n : ℝ) ≤ K * ((multiplesInInterval (M n) 11 \ A n).card : ℝ) := by
        exact_mod_cast ((hbad n hn).2 hramp).le
      have hpos : (0 : ℝ) < n := by exact_mod_cast hn0
      simp only [← sub_div, ← add_div, ← mul_div_assoc, le_div_iff₀ hpos]
      refine (mul_le_mul_of_nonneg_left hreal (by norm_num : (0 : ℝ) ≤ 11)).trans ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K)
      have hc := Nat.cast_le (α := ℝ) |>.mpr h
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] at hc
      linarith only [hc, Nat.cast_le (α := ℝ) |>.mpr (hs n hn)]
    rw [he] at hfalse
    norm_num at hfalse
  have hu : Tendsto (fun n : ℕ => ((n / 11 : ℕ) : ℝ) / n) U (𝓝 (1 / 11)) := by
    simpa using (ten_limit (i := 1) (j := 11) (by decide)).mono_left hU
  have hv : Tendsto (fun n : ℕ => ((n / 10 : ℕ) : ℝ) / n) U (𝓝 (1 / 10)) := by
    simpa using (ten_limit (i := 1) (j := 10) (by decide)).mono_left hU
  have hq := Shared.profileAlongCutoffs U S P hP.toIsProfile _ _ hu
  have hr := Shared.profileAlongCutoffs U S P hP.toIsProfile _ _ hv
  have hlim := ((((hp.sub hf).add hloss).add (hv.sub hu)).sub (hr.sub hq)).const_mul (K : ℝ)
  have hfalse : 1 ≤ (K : ℝ) * (P (3 / 10) - 3 / 55 + 0 + (1 / 10 - 1 / 11) -
      (P (1 / 10) - P (1 / 11))) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hG, hB, hU (eventually_gt_atTop 0)] with n hn hb hn0
    have h := ten_holes (u := n / 11) (v := n / 10) (by omega) (by omega : n / 10 ≤ 3 * n / 10)
      (hA n hn) hb.1 hb.2
    have hnat := (hbad n hn).1.le
    have hreal : (n : ℝ) ≤ K * ((Ioc (n / 11) (n / 10) \ A n).card : ℝ) := by exact_mod_cast hnat
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn0
    simp only [M, ← sub_div, ← add_div, ← mul_div_assoc, le_div_iff₀ hpos, one_mul]
    refine hreal.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K))
    rw [← Nat.cast_sub (by omega : n / 11 ≤ n / 10)]
    have hc := Nat.cast_le (α := ℝ) |>.mpr h
    simp only [Nat.cast_add] at hc
    linarith only [hc, Nat.cast_le (α := ℝ) |>.mpr (hs n hn)]
  rw [he, hfill] at hfalse
  norm_num at hfalse

/-- Only total mass and first-band mass enter the transfer. -/
theorem ten_stability_of_profile
    (hshape : ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
      3 / 55 ≤ P (3 / 10) → P (3 / 10) = 3 / 55 ∧ P (1 / 10) - P (1 / 11) = 1 / 110)
    (K : ℕ) :
    ∀ᶠ n in atTop, 4620 ∣ n → ∀ A ⊆ Icc 1 (3 * n / 10), Avoids A n →
      3 * n / 55 ≤ A.card → K * (Ioc (n / 11) (n / 10) \ A).card ≤ n := by
  have h := ten_stability_cases (d := 4620) (ramp := False) (fun hP hd hm => by
    obtain ⟨he, hf⟩ := hshape hP hd hm
    exact ⟨he, Or.inl hf⟩) K
  simpa only [false_and, or_false] using h

end Erdos361.Reciprocal
