module

public import Erdos361.Exact.SevenMoreJoin
public import Erdos361.Exact.SevenProfileTransfer
import Erdos361.UpperBound.Rows.Row14.Main
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stability at eleven twenty-fourths

For a competitive prefix the limiting profile either vanishes through
one third or fills the multiples of seven. The same two alternatives
give the finite counts for both roundings of the cutoff.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

/-- The two possible limiting profiles at the transition. -/
def SevenEndpointProfile : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ},
    StandingProfile U S P a → (∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n)) →
    1 / 8 ≤ P (11 / 24) → 0 ≤ a →
    P (1 / 3) = 0 ∨ ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S (11 / 24) 7 μ lam ∧ μ 0 = 11 / 24

private theorem seven_endpoint_missing {n N : ℕ} {A B : Finset ℕ} {S : AddSubmonoid ℕ}
    (hN : 41 * n < 90 * N) (hA : A ⊆ Icc 1 N)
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

theorem seven_endpoint_stable (hp : SevenEndpointProfile) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (11 / 24))) :
    ∀ᶠ n in atTop, 30 ∣ n → HalfMiddleControl (M n) n := by
  classical
  unfold HalfMiddleControl
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 30 ∣ n ∧ ∃ A ⊆ Icc 1 (M n), Avoids A n ∧
    M n - n / 3 + 1 ≤ A.card ∧ ¬ HalfMiddleDense (M n) n A ∧
    n < 1000000 * ((multiplesInInterval (M n) 7 \ A).card + 100)}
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
  choose! A hA hav hs hbad hholes using fun n (h : n ∈ G) => h.2
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hU (eventually_gt_atTop 0)
  have hlim := hM.mono_left hU
  have hgood : ∀ᶠ n in (U : Filter ℕ), M n ≤ n ∧ A n ⊆ Icc 1 (M n) ∧ Avoids (A n) n := by
    filter_upwards [hG, hpos, hlim.eventually (gt_mem_nhds (by norm_num : (11 : ℝ) / 24 < 1))]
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
  have hf := hlim.sub (tendsto_const_nhds (x := 1 / 3))
  rw [show (11 : ℝ) / 24 - 1 / 3 = 1 / 8 by norm_num] at hf
  obtain ⟨S, B, P, a, hP, ha, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood hlim (by norm_num) hf hsize
  have hd := (hG.mono fun _ hg => hg.1).and hx
  rcases hp hP hd hm ha with hzero | ⟨μ, lam, hL, heq⟩
  case inr =>
    have hcap : P (11 / 24) ≤ 1 / 8 := by
      have hpos : 0 < P (11 / 24) := by linarith
      have hle : a ≤ 11 / 24 := by
        by_contra! h
        exact hpos.ne' (Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ h.le)
      linarith [(Row14.scaled_all (s := 11 / 24) (by norm_num) le_rfl).profile_le hP hd ha hle]
    exact heq.not_lt (seven_transfer hP hcap (by norm_num) hlim hf hsize (hG.mono hA) hB hloss
      (hG.mono hholes) μ lam hL)
  have hlow : Tendsto (fun n => (semigroupPrefixCard (S n) (n / 3) : ℝ) / n) U (𝓝 0) := by
    have h := hP.tendsto (1 / 3)
    rw [hzero] at h
    have hflo (n : ℕ) : ⌊1 / (3 : ℝ) * n⌋₊ = n / 3 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 3
    simpa only [prefixDensity, hflo] using h
  have htotal := hloss.add hlow
  rw [zero_add] at htotal
  have hcut := hlim.eventually (lt_mem_nhds (by norm_num : (41 : ℝ) / 90 < 11 / 24))
  have hratio := htotal.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 200 by norm_num))
  obtain ⟨n, hg, hn, hb, hcut, hsmall⟩ := (hG.and (hpos.and (hB.and (hcut.and hratio)))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply hbad n hg
  refine seven_endpoint_missing ?_ (hA n hg) (hs n hg) hb ?_
  · exact_mod_cast (show 41 * (n : ℝ) < 90 * M n by linarith [(lt_div_iff₀ hn').mp hcut])
  · rw [← add_div, ← Nat.cast_sub (card_le_card hb.1), ← Nat.cast_add, div_lt_iff₀ hn'] at hsmall
    exact_mod_cast (show 200 * (((A n).card - (B n).card +
      semigroupPrefixCard (S n) (n / 3) : ℕ) : ℝ) < n by linarith)

/-- The reflected cutoff has prefix length ⌈11n/24⌉ - 1. -/
theorem seven_endpoint_of_profile (hp : SevenEndpointProfile) :
    ∀ᶠ n in atTop, 30 ∣ n →
      maximumSizeReal (11 / 24) n =
        11 * n / 24 - n / 3 + 1 + triangularInverse (n - 2 * (11 * n / 24)) ∧
      maximumSizeReal (13 / 24) n = n / 6 + 1 := by
  have hfloor (k n : ℕ) : ⌊(k : ℝ) / 24 * n⌋₊ = k * n / 24 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (k * n) 24
  have hlo := seven_endpoint_stable hp (M := fun n => 11 * n / 24) (by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    have h := Shared.abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 11 / 24) n
    rwa [show ⌊(11 : ℝ) / 24 * n⌋₊ = 11 * n / 24 by simpa using hfloor 11 n] at h)
  have hhi := seven_endpoint_stable hp (M := fun n => n - 13 * n / 24 - 1) (by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    have h := Shared.abs_reflectedCutoff_sub_le (by norm_num : (0 : ℝ) ≤ 13 / 24) (by norm_num) n
    rwa [show ⌊(13 : ℝ) / 24 * n⌋₊ = 13 * n / 24 by simpa using hfloor 13 n,
      show (1 : ℝ) - 13 / 24 = 11 / 24 by norm_num] at h)
  filter_upwards [hlo, hhi, eventually_ge_atTop 1000] with n hl hu hn
  intro hd
  exact seven_more_join_real (by omega) hn (hl hd) (hu hd)

end Erdos361.Reciprocal
