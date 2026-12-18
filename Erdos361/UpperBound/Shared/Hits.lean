module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Hits, reflection and pairs

A submonoid `S` omitting its target `n` cannot contain `n` minus a sum of its members. So an
integer `z ≤ n` and its reflection `n - z` are never both in `S`, which bounds the members of an
interval and of its reflection together by the length of the interval. Along an ultrafilter, a
range of scales whose members would all produce hits holds no members at all, and the profile is
constant there. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Shared

/-- **Strict straddle.** -/
theorem strictStraddle : StrictStraddle := by
  intro l S d A Z α ζ hl hA hZ hα hζ hfill
  filter_upwards [hfill, hA.eventually (gt_mem_nhds hα), hZ.eventually (lt_mem_nhds hζ),
    hl (eventually_gt_atTop 0)] with n hfilled hAn hZn hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn'] at hAn
  rw [lt_div_iff₀ hn'] at hZn
  exact hfilled n (by linarith) (by linarith) rfl

/-- **Reflection.** -/
theorem reflection : Reflection := by
  intro S n hn
  refine ⟨fun zs hzs hsum hmem => hn ?_, fun d hd hmem => hn ?_⟩
  · have hadd := S.add_mem hmem (S.list_sum_mem hzs)
    rwa [Nat.sub_add_cancel hsum] at hadd
  · have hmul := S.nsmul_mem hmem d
    rwa [smul_eq_mul, Nat.mul_div_cancel' hd] at hmul

/-- **Pair count.** -/
theorem pairCount : PairCount := by
  intro S n I hn hI
  classical
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro z hz hz'
    rw [Finset.mem_filter] at hz hz'
    apply hn
    have hadd := S.add_mem hz.2 hz'.2
    rwa [Nat.add_sub_of_le (hI z hz.1)] at hadd

open Classical in
/-- **Prefix form.** For cutoffs `a ≤ b ≤ n`, the members of `S` in `(a, b]` and in
`(n - b - 1, n - a - 1]` number at most `b - a`. -/
theorem pairCount_prefix {S : AddSubmonoid ℕ} {n a b : ℕ} (hn : n ∉ S) (hab : a ≤ b)
    (hbn : b ≤ n) :
    semigroupPrefixCard S b + semigroupPrefixCard S (n - a - 1) + a ≤
      b + semigroupPrefixCard S a + semigroupPrefixCard S (n - b - 1) := by
  have hpair := pairCount S n (Finset.Ioc a b) hn
    (fun z hz => (Finset.mem_Ioc.mp hz).2.trans hbn)
  have hfirst := semigroupPrefixCard_eq_add S hab
  -- The members `m` of the reflected interval are the reflections `n - z` of `z ∈ (a, b]`.
  have hsecond : semigroupPrefixCard S (n - a - 1) ≤ semigroupPrefixCard S (n - b - 1) +
      ((Finset.Ioc a b).filter (fun z => n - z ∈ S)).card := by
    have hle : n - b - 1 ≤ n - a - 1 := by omega
    rw [semigroupPrefixCard_eq_add S hle]
    refine Nat.add_le_add_left (Finset.card_le_card_of_injOn (fun m => n - m) ?_ ?_) _
    · intro m hm
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hm ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show n - (n - m) = m by omega]
      exact hm.2
    · intro m hm m' hm' h
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hm hm' h
      omega
  have hcard : (Finset.Ioc a b).card = b - a := Nat.card_Ioc a b
  omega

/-- **Limit form.** -/
theorem pairCountLimit : PairCountLimit := by
  intro l _ S P hP hS α β hα hαβ hβ
  have hcut : ∀ (c : ℝ) (Z : ℕ → ℕ), (∀ n, |(Z n : ℝ) - c * n| ≤ 2) →
      Tendsto (fun n => (semigroupPrefixCard (S n) (Z n) : ℝ) / n) l (𝓝 (P c)) :=
    fun c Z h => profileAlongCutoffs l S P hP Z c
      (tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall h))
  have hβ0 : 0 ≤ β := hα.trans hαβ
  have hlim := ((hcut β _ (abs_floor_sub_le hβ0)).add
      (hcut (1 - α) _ (abs_reflectedCutoff_sub_le hα (hαβ.trans hβ)))).sub
    ((hcut α _ (abs_floor_sub_le hα)).add (hcut (1 - β) _ (abs_reflectedCutoff_sub_le hβ0 hβ)))
  have hright : Tendsto (fun n : ℕ => β - α + 1 / (n : ℝ)) l (𝓝 (β - α)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop)
  have hbound := le_of_tendsto_of_tendsto hlim hright (by
    filter_upwards [hS, hP.le_atTop (eventually_gt_atTop 0)] with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have hab : ⌊α * n⌋₊ ≤ ⌊β * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right hαβ hn'.le)
    have hbn : ⌊β * n⌋₊ ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left hn'.le hβ)
    have hfin : ((semigroupPrefixCard (S n) ⌊β * n⌋₊ +
        semigroupPrefixCard (S n) (n - ⌊α * n⌋₊ - 1) + ⌊α * n⌋₊ : ℕ) : ℝ) ≤
        ((⌊β * n⌋₊ + semigroupPrefixCard (S n) ⌊α * n⌋₊ +
          semigroupPrefixCard (S n) (n - ⌊β * n⌋₊ - 1) : ℕ) : ℝ) := by
      exact_mod_cast pairCount_prefix hn hab hbn
    push_cast at hfin
    have hbβ : (⌊β * n⌋₊ : ℝ) ≤ β * n := Nat.floor_le (by positivity)
    have hαa := Nat.lt_floor_add_one (α * n)
    rw [← add_div, ← add_div, ← sub_div, show β - α + 1 / (n : ℝ) = (β * n - α * n + 1) / n by
      field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le)
  linarith

/-- **Exclusion.** -/
theorem exclusion : Exclusion := by
  intro U S P lo hi hP hS hhit
  -- A member at scale in `[c, c']` along `U` would converge to a scale that gives a hit.
  have hgap : ∀ c c' : ℝ, lo < c → c' < hi →
      ∀ᶠ n in U, ∀ z ∈ S n, ¬ (c * n ≤ z ∧ (z : ℝ) ≤ c' * n) := by
    intro c c' hc hc'
    by_contra hnot
    have hev := Ultrafilter.eventually_not.mpr hnot
    have hchoice : ∀ n, ∃ z : ℕ, (∃ w ∈ S n, c * n ≤ w ∧ (w : ℝ) ≤ c' * n) →
        z ∈ S n ∧ c * n ≤ z ∧ (z : ℝ) ≤ c' * n := by
      intro n
      by_cases h : ∃ w ∈ S n, c * n ≤ w ∧ (w : ℝ) ≤ c' * n
      · obtain ⟨w, hw, hw'⟩ := h
        exact ⟨w, fun _ => ⟨hw, hw'⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose z hz using hchoice
    have hzmem : ∀ᶠ n in U, z n ∈ S n ∧ c * n ≤ z n ∧ (z n : ℝ) ≤ c' * n := by
      filter_upwards [hev] with n hn
      push Not at hn
      exact hz n hn
    obtain ⟨ζ, hcζ, hζc', hζ⟩ := boundedTendsto U (fun n => (z n : ℝ) / n) c c' (by
      filter_upwards [hzmem, hP.le_atTop (eventually_gt_atTop 0)] with n h hpos
      have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
      exact ⟨(le_div_iff₀ hn').mpr h.2.1, (div_le_iff₀ hn').mpr h.2.2⟩)
    have hhits := hhit z ζ (hc.trans_le hcζ) (hζc'.trans_lt hc') (hzmem.mono fun _ h => h.1) hζ
    obtain ⟨n, hin, hout⟩ := (hhits.and hS).exists
    exact hout hin
  refine ⟨hgap, ?_⟩
  -- Between two scales in the range there are no members, so the counts agree.
  have hflat : ∀ z w : ℝ, lo < z → w < hi → z ≤ w → P z = P w := by
    intro z w hz hw hzw
    have heq : ∀ᶠ n in U, prefixDensity (S n) n z = prefixDensity (S n) n w := by
      filter_upwards [hgap z w hz hw] with n hn
      classical
      have hfloor : ⌊z * n⌋₊ ≤ ⌊w * n⌋₊ :=
        Nat.floor_le_floor (mul_le_mul_of_nonneg_right hzw (Nat.cast_nonneg n))
      have hempty : (Finset.Ioc ⌊z * n⌋₊ ⌊w * n⌋₊).filter (· ∈ S n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m hm hmS
        rw [Finset.mem_Ioc] at hm
        have hlow : z * n < m :=
          (Nat.lt_floor_add_one (z * n)).trans_le (by exact_mod_cast hm.1)
        have hw1 : (1 : ℝ) ≤ w * n := Nat.floor_pos.mp (by omega)
        have hup : (m : ℝ) ≤ w * n :=
          (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (by linarith))
        exact hn m hmS ⟨hlow.le, hup⟩
      rw [prefixDensity, prefixDensity, semigroupPrefixCard_eq_add (S n) hfloor, hempty,
        Finset.card_empty, Nat.add_zero]
    exact tendsto_nhds_unique ((hP.tendsto z).congr' heq) (hP.tendsto w)
  intro z w hz hz' hw hw'
  rcases le_total z w with h | h
  · exact hflat z w hz hw' h
  · exact (hflat w z hw hz' h).symm

end Erdos361.Shared
