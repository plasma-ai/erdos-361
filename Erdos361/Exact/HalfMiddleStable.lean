module

public import Erdos361.Exact.HalfMiddleCount
import Erdos361.Exact.CoreProfile
import Erdos361.Exact.HalfMiddleProfile
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stability of the interval above eleven twenty-fourths

The discarded part of the monoid core and the part through one third
have vanishing total density. Every missing interval site costs a
member in one of these two sets.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

private theorem half_middle_missing {n N : ℕ} {A B : Finset ℕ} {S : AddSubmonoid ℕ}
    (hN : 11 * n < 24 * N) (hn : 1000 ≤ n) (hA : A ⊆ Icc 1 N)
    (hs : N - n / 3 + 1 ≤ A.card) (hb : B ⊆ A ∧ ∀ x ∈ B, x ∈ S)
    (hloss : 200 * (A.card - B.card + semigroupPrefixCard S (n / 3)) < n) :
    HalfMiddleDense N n A := by
  classical
  have hsub : B ⊆ ((Icc 1 (n / 3)).filter (· ∈ S)) ∪ (Ioc (n / 3) N ∩ A) := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_Icc.mp (hA (hb.1 hx))
    rcases le_or_gt x (n / 3) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h⟩, hb.2 x hx⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_Ioc.mpr ⟨h, h2⟩, hb.1 hx⟩)
  have hcount : B.card ≤ semigroupPrefixCard S (n / 3) + (Ioc (n / 3) N ∩ A).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have hsplit := card_sdiff_add_card_inter (Ioc (n / 3) N) A
  rw [Nat.card_Ioc] at hsplit
  unfold HalfMiddleDense
  omega

/-- Zero mass through one third forces the dense interval estimate
for every competitive prefix containing the core. -/
theorem half_middle_dense_of_zero {U : Ultrafilter ℕ} {M : ℕ → ℕ} {A B : ℕ → Finset ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c : ℝ}
    (hP : StandingProfile U S P a) (hc : 11 / 24 < c)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 c)) (hzero : P (1 / 3) = 0)
    (hB : ∀ᶠ n in U, B n ⊆ A n ∧ ∀ x ∈ B n, x ∈ S n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0)) :
    ∀ᶠ n in U, A n ⊆ Icc 1 (M n) → M n - n / 3 + 1 ≤ (A n).card →
      HalfMiddleDense (M n) n (A n) := by
  have hlow : Tendsto (fun n => (semigroupPrefixCard (S n) (n / 3) : ℝ) / n) U (𝓝 0) := by
    have h := hP.tendsto (1 / 3)
    rw [hzero] at h
    have hflo (n : ℕ) : ⌊1 / (3 : ℝ) * n⌋₊ = n / 3 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 3
    simpa only [prefixDensity, hflo] using h
  have htotal := hloss.add hlow
  rw [zero_add] at htotal
  have hlarge : ∀ᶠ n : ℕ in U, 1000 ≤ n := hP.le_atTop (eventually_ge_atTop 1000)
  have hratio := htotal.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 200 by norm_num))
  filter_upwards [hlarge, hB, hlim.eventually (lt_mem_nhds hc), hratio] with n hn hb hcut hsmall
  intro hA hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine half_middle_missing ?_ hn hA hs hb ?_
  · exact_mod_cast (show 11 * (n : ℝ) < 24 * M n by linarith [(lt_div_iff₀ hn').mp hcut])
  · rw [← add_div, ← Nat.cast_sub (card_le_card hb.1), ← Nat.cast_add, div_lt_iff₀ hn'] at hsmall
    exact_mod_cast (show 200 * (((A n).card - (B n).card +
      semigroupPrefixCard (S n) (n / 3) : ℕ) : ℝ) < n by linarith)

theorem half_middle_stable {c : ℝ} {M : ℕ → ℕ} (hc : 11 / 24 < c) (hch : c ≤ 1 / 2)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 30 ∣ n → ∀ A ⊆ Icc 1 (M n), Avoids A n →
      M n - n / 3 + 1 ≤ A.card → HalfMiddleDense (M n) n A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 30 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    M n - n / 3 + 1 ≤ A.card ∧ ¬ HalfMiddleDense (M n) n A}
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
  have hgood : ∀ᶠ n in (U : Filter ℕ), M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds (by linarith : c < 1))]
      with n hg hn h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp h).le, hA n hg, hav n hg⟩
  have hsize : ∀ᶠ n in (U : Filter ℕ), (M n : ℝ) / n - 1 / 3 ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hG, hpos] with n hg hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : 3 * M n ≤ 3 * (A n).card + n := by have := hs n hg; omega
    rw [sub_le_iff_le_add, ← mul_le_mul_iff_left₀ hn', add_mul,
      div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne']
    linarith [show 3 * (M n : ℝ) ≤ 3 * (A n).card + n by exact_mod_cast h]
  obtain ⟨S, B, P, a, hP, ha, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by linarith : 0 < c - 1 / 3)
      (hlim.sub (tendsto_const_nhds (x := 1 / 3))) hsize
  have hzero := half_middle_profile hP ((hG.mono fun _ hg => hg.1).and hx) hc hch hm ha
  obtain ⟨n, hg, hd⟩ := (hG.and (half_middle_dense_of_zero hP hc hlim hzero hB hloss)).exists
  exact hbad n hg (hd (hA n hg) (hs n hg))

end Erdos361.Reciprocal
