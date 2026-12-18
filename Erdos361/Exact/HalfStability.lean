module

public import Erdos361.Exact.CoreProfile
public import Erdos361.Exact.HalfUpper
import Erdos361.Exact.HalfProfile
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Stability for sets of distinct terms near one half

The core profile controls the low terms of every competing set. Above
the midpoint the complementary pairs reduce the same estimate to the
prefix through n - M - 1.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- For cutoffs tending to c from either side, every set of density at
least c - 1/3 up to a vanishing error has o(n) terms through n/3. -/
theorem half_low_mass {c : ℝ} {M : ℕ → ℕ} {f : ℕ → ℝ}
    (hc : 17 / 36 < c) (hch : c ≤ 1 / 2)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c))
    (hf : Tendsto f atTop (𝓝 (c - 1 / 3))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 6 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      f n ≤ (A.card : ℝ) / n → ((A ∩ Finset.Icc 1 (n / 3)).card : ℝ) < ε * n := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | 6 ∣ n ∧ ∃ A ⊆ Finset.Icc 1 (M n), Avoids A n ∧
    f n ≤ (A.card : ℝ) / n ∧ ε * n ≤ ((A ∩ Finset.Icc 1 (n / 3)).card : ℝ)}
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
  have hpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := hU (eventually_gt_atTop 0)
  have hgood : ∀ᶠ n in (U : Filter ℕ), M n ≤ n ∧ A n ⊆ Finset.Icc 1 (M n) ∧
      Avoids (A n) n := by
    filter_upwards [hG, hpos, hU (hM.eventually (gt_mem_nhds (by linarith : c < 1)))]
      with n h hn hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by exact_mod_cast ((div_lt_one hn').mp hm).le, hA n h, hav n h⟩
  obtain ⟨S, B, P, a, hP, _, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hgood (hM.mono_left hU) (by linarith : 0 < c - 1 / 3)
      (hf.mono_left hU) (hG.mono hs)
  have hzero := half_profile hP ((hG.mono fun _ h => h.1).and hx) hc hch hm
  have hlow : Tendsto (fun n => (semigroupPrefixCard (S n) (n / 3) : ℝ) / n)
      U (𝓝 0) := by
    have h := hP.tendsto (1 / 3)
    rw [hzero] at h
    have hflo (n : ℕ) : ⌊1 / (3 : ℝ) * n⌋₊ = n / 3 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 3
    simpa only [prefixDensity, hflo] using h
  have hlim := hloss.add hlow
  rw [zero_add] at hlim
  obtain ⟨n, hg, hn, hb, hsmall⟩ :=
    (hG.and (hpos.and (hB.and (hlim.eventually (gt_mem_nhds hε))))).exists
  have hsub : A n ∩ Finset.Icc 1 (n / 3) ⊆ (A n \ B n) ∪
      ((Finset.Icc 1 (n / 3)).filter (· ∈ S n)) := by
    intro x hx
    obtain ⟨hxA, hxI⟩ := Finset.mem_inter.mp hx
    by_cases h : x ∈ B n
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, hb.2 x h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, h⟩)
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_sdiff_of_subset hb.1] at hcount
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← add_div, ← Nat.cast_sub (Finset.card_le_card hb.1), ← Nat.cast_add,
    div_lt_iff₀ hn'] at hsmall
  exact hsmall.not_ge ((hbad n hg).trans (Nat.cast_le.mpr hcount))

/-- The lower prefix inherits the required size. Each complementary
pair above it has capacity one, as does the midpoint itself. -/
private theorem half_prefix_size {n M P : ℕ} {A : Finset ℕ}
    (hM : M < n) (hP : P = min M (n - M - 1))
    (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A n)
    (hsize : min M (n / 2) - n / 3 + 1 ≤ A.card) :
    P - n / 3 + 1 ≤ (A ∩ Finset.Icc 1 P).card ∨ P < n / 3 := by
  let T := A \ Finset.Icc 1 P
  have htop (x : ℕ) (hx : x ∈ T) : P < x ∧ x ≤ M := by
    obtain ⟨hxA, hxP⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxl, hxr⟩ := Finset.mem_Icc.mp (hA hxA)
    rw [Finset.mem_Icc] at hxP
    omega
  have ht := top_card_le (v := P) (S := ∅) (M := M) ha (Finset.empty_subset _)
    (by simp) (show T ⊆ A from Finset.sdiff_subset) htop (by omega) (by simp; omega)
  simp only [Finset.sum_empty, Nat.sub_zero] at ht
  have hcard : T.card + (A ∩ Finset.Icc 1 P).card = A.card :=
    Finset.card_sdiff_add_card_inter _ _
  omega

/-- The reflected cutoff has limiting ratio min(c,1-c). -/
private theorem half_prefix_limit {c : ℝ} {M : ℕ → ℕ} (hc : c < 1)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => (min (M n) (n - M n - 1) : ℕ) / (n : ℝ)) atTop (𝓝 (min c (1 - c))) := by
  have hone := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim := hM.min ((tendsto_const_nhds (x := (1 : ℝ))).sub hM |>.sub hone)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hM.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with n hm hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn : M n < n := by exact_mod_cast (div_lt_one hn').mp hm
  simp only [Nat.cast_min, Nat.cast_sub hmn.le, Nat.cast_sub (show 1 ≤ n - M n by omega),
    Nat.cast_one, ← min_div_div_right hn'.le, sub_div, div_self hn'.ne']

/-- Every competitive set satisfies the finite hole budget at the reflected
prefix for all sufficiently large targets divisible by six. -/
theorem half_stability {c : ℝ} {M : ℕ → ℕ} (hc : 17 / 36 < c) (hch : c < 19 / 36)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 6 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      min (M n) (n / 2) - n / 3 + 1 ≤ A.card →
      let P := min (M n) (n - M n - 1)
      72 * (P - n / 3 - (A ∩ Finset.Ioc (n / 3) P).card + 1) < n := by
  let P (n : ℕ) := min (M n) (n - M n - 1)
  have hp := half_prefix_limit (by linarith : c < 1) hM
  have hlo : 17 / 36 < min c (1 - c) := lt_min hc (by linarith)
  have hup : min c (1 - c) ≤ 1 / 2 := by
    rcases le_total c (1 / 2) with h | h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  have hmass := half_low_mass hlo hup hp (hp.sub (tendsto_const_nhds (x := 1 / 3)))
    (1 / 72) (by norm_num)
  filter_upwards [hmass, hM.eventually (gt_mem_nhds (by linarith : c < 1)),
    hp.eventually (lt_mem_nhds hlo), eventually_gt_atTop 72] with n hm hn hp hn0
  intro h6 A hA ha hsize
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmn : M n < n := by exact_mod_cast (div_lt_one hn').mp hn
  have huv : n / 3 ≤ P n := by
    have : 17 * n < 36 * P n := by
      exact_mod_cast (show 17 * (n : ℝ) < 36 * P n by
        unfold P
        linarith [(lt_div_iff₀ hn').mp hp])
    omega
  let D := A ∩ Finset.Icc 1 (P n)
  have hd : P n - n / 3 + 1 ≤ D.card :=
    (half_prefix_size (P := P n) hmn rfl hA ha hsize).resolve_right (not_lt.mpr huv)
  have hav : Avoids D n := fun T hT =>
    ha T (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hT).trans Finset.inter_subset_left))
  have hratio : (P n : ℝ) / n - 1 / 3 ≤ (D.card : ℝ) / n := by
    have hh : 3 * P n ≤ 3 * D.card + n := by omega
    rw [sub_le_iff_le_add, ← mul_le_mul_iff_left₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne',
      div_mul_cancel₀ _ hn'.ne']
    linarith [show 3 * (P n : ℝ) ≤ 3 * D.card + n by exact_mod_cast hh]
  have hsmall := hm h6 D Finset.inter_subset_right hav hratio
  have hlow : 72 * (D ∩ Finset.Icc 1 (n / 3)).card < n := by
    exact_mod_cast (show 72 * ((D ∩ Finset.Icc 1 (n / 3)).card : ℝ) < n by linarith)
  have hsub : D ⊆ (D ∩ Finset.Icc 1 (n / 3)) ∪ (A ∩ Finset.Ioc (n / 3) (P n)) := by
    intro x hx
    obtain ⟨hxA, hxI⟩ := Finset.mem_inter.mp hx
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hxI
    rcases le_or_gt x (n / 3) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨hl, h⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxA, Finset.mem_Ioc.mpr ⟨h, hr⟩⟩)
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change 72 * (P n - n / 3 - (A ∩ Finset.Ioc (n / 3) (P n)).card + 1) < n
  omega

end Erdos361.Reciprocal
