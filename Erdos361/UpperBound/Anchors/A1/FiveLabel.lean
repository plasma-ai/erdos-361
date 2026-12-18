module

public import Erdos361.UpperBound.Anchors.A1.ShortPrefix
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The five-label count of anchor A1

In the surviving short-prefix bracket (step `5`, parameter `1`, `h = 10`) with `x_n` in a
nonzero residue `ρ` modulo `5`, label a member `z` by `r` when `z ≡ r ρ`. The prefix below
`b_* n` has label `1`, and so do `x_n` and `y_n = max X_n`. A sum
`h X_n + i x_n + j y_n + ℓ z ∋ n` with `h + i + j + ℓ r ≡ 0` is forbidden, which excludes an
interval of scales of each label. On the bracket polytope, whose excess is at most `1/4950`,
fifteen such exclusions leave each label one interval: none for label `0`, `[a, 0.1015]` for
label `1`, `[0.1328, 0.203]` for label `2`, `[0.1993, c]` for label `3` and `[0.2657, c]` for
label `4`. Counting a fifth of each length gives `P(c) ≤ (0.3158 - a)/5 < μ`. `linarith` checks
the rational endpoints on the bracket polytope. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A1

open Shared

/-- A label whose members in `[1, E]` lie in `[F, G]` has at most `(G - F)/e + 1` of them. -/
theorem mul_card_labelMembers_le_of_bounds {S : AddSubmonoid ℕ} {E e : ℕ} {r : ZMod e}
    (F G : ℝ) (hFG : ∀ z ∈ S, 1 ≤ z → z ≤ E → (z : ZMod e) = r → F ≤ z ∧ (z : ℝ) ≤ G) :
    (e : ℝ) * (labelMembers S E e r).card ≤ max 0 (G - F + e) := by
  have := mul_card_le_of_modEq (F := labelMembers S E e r) (A := ⌈F⌉) (B := ⌊G⌋)
    (fun z hz => by
      obtain ⟨⟨h1, hzE⟩, hzS, hzr⟩ := mem_labelMembers.mp hz
      obtain ⟨hF, hG⟩ := hFG z hzS h1 hzE hzr
      exact ⟨Int.ceil_le.mpr (by exact_mod_cast hF), Int.le_floor.mpr (by exact_mod_cast hG)⟩)
    fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
      ((mem_labelMembers.mp hz).2.2.trans (mem_labelMembers.mp hz').2.2.symm)
  have h₁ : (((e : ℤ) * (labelMembers S E e r).card : ℤ) : ℝ) ≤
      ((max 0 (⌊G⌋ - ⌈F⌉ + e) : ℤ) : ℝ) := by
    exact_mod_cast this
  push_cast at h₁
  refine h₁.trans (max_le_max le_rfl ?_)
  linarith [Int.le_ceil F, Int.floor_le G]

set_option maxHeartbeats 1600000 in
/-- **The five-label count.** -/
theorem fiveStep : FiveStep := by
  intro U S P a b y Γ ρ hP h420 ha ha' hp hwLo hwHi hbs hL10 hZ10 hL15 hρ hbLim hlab hblock hends
  classical
  have hl := hP.le_atTop
  set s : ℝ := 1 / 2 - 67 / 220 - 3 * a / 2 with hs
  set p : ℝ := P s with hpdef
  let E (n : ℕ) := ⌊67 / 220 * (n : ℝ)⌋₊
  have hxS (n : ℕ) : leastPositive (S n) ∈ S n := by
    by_cases h : ({z | 0 < z ∧ z ∈ S n} : Set ℕ).Nonempty
    · exact (Nat.sInf_mem h).2
    · simp [leastPositive, Set.not_nonempty_iff_eq_empty.mp h]
  have hn5 : ∀ᶠ n : ℕ in U, (n : ZMod 5) = 0 := by
    filter_upwards [h420] with n hn
    exact (ZMod.natCast_eq_zero_iff n 5).mpr ((by norm_num : 5 ∣ 420).trans hn)
  have hconst (κ : ℝ) : Tendsto (fun n : ℕ => κ * n / n) U (𝓝 κ) :=
    tendsto_div_of_abs_sub_le hl (K := 0) (Eventually.of_forall fun n => by simp)
  -- **Exclusion.** A member `z` of label `r` with `h + i + j + ℓ r ≡ 0` at scale strictly inside
  -- `((1 - Z_h - i a - j b)/ℓ, (1 - A_h - i a - j b)/ℓ)` completes `h X_n + i x_n + j y_n` to `n`.
  have hexcl (h i j ℓ : ℕ) (r : ZMod 5) (hh : 2 ≤ h)
      (hr : ((h + i + j : ℕ) : ZMod 5) + ℓ * r = 0) (lo hi : ℝ)
      (hlo : 1 < h * a + (h - 2) * (b - a) + 10 * p + i * a + j * b + ℓ * lo)
      (hhi : h * a + 2 * (b - a) - 10 * p + i * a + j * b + ℓ * hi < 1) :
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (z : ZMod 5) = r * ρ → (z : ℝ) < lo * n ∨ hi * n < z := by
    have h₁ : Tendsto (fun n => (((h * leastPositive (S n) + 5 * Γ n : ℕ) : ℝ) +
        i * leastPositive (S n) + j * y n + ℓ * hi * n) / n) U
        (𝓝 (h * a + 2 * (b - a) - 10 * p + i * a + j * b + ℓ * hi)) :=
      tendsto_add_div (tendsto_add_div (tendsto_add_div (hends h).1
        (tendsto_mul_div (i : ℝ) hP.scale)) (tendsto_mul_div (j : ℝ) hbLim)) (hconst _)
    have h₂ : Tendsto (fun n => (((h * y n : ℕ) : ℝ) - ((5 * Γ n : ℕ) : ℝ) +
        i * leastPositive (S n) + j * y n + ℓ * lo * n) / n) U
        (𝓝 (h * a + (h - 2) * (b - a) + 10 * p + i * a + j * b + ℓ * lo)) :=
      tendsto_add_div (tendsto_add_div (tendsto_add_div
        ((hends h).2.congr fun n => (sub_div _ _ _).symm) (tendsto_mul_div (i : ℝ) hP.scale))
        (tendsto_mul_div (j : ℝ) hbLim)) (hconst _)
    filter_upwards [h₁.eventually (gt_mem_nhds hhi), h₂.eventually (lt_mem_nhds hlo), hP.omits,
      hn5, hlab, hblock h hh, hl (eventually_gt_atTop 0)] with n hn₁ hn₂ hnS hn0 hlabn hblk hpos
      z hz hzr
    by_contra! hzlh
    obtain ⟨hzlo, hzhi⟩ := hzlh
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_lt_iff₀ hn', one_mul] at hn₁
    rw [lt_div_iff₀ hn', one_mul] at hn₂
    push_cast at hn₁ hn₂
    have hℓhi := mul_le_mul_of_nonneg_left hzhi (Nat.cast_nonneg (α := ℝ) ℓ)
    have hℓlo := mul_le_mul_of_nonneg_left hzlo (Nat.cast_nonneg (α := ℝ) ℓ)
    have hxS' := hxS n
    obtain ⟨hx5, hyS, hy5, -⟩ := hlabn
    set x := leastPositive (S n) with hx
    -- The summand `w = n - v` of `h X_n`, with `v = ℓ z + i x_n + j y_n`.
    set v := ℓ * z + i * x + j * y n with hv
    have hsum : h * x + 5 * Γ n + v ≤ n := by
      have : (h * x + 5 * Γ n + (ℓ * z + i * x + j * y n) : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hsum' : n + 5 * Γ n ≤ h * y n + v := by
      have : (n + 5 * Γ n : ℝ) ≤ h * y n + (ℓ * z + i * x + j * y n) := by linarith
      exact_mod_cast this
    have hwn : n - v + v = n := Nat.sub_add_cancel (by omega)
    have hwr : ((n - v : ℕ) : ZMod 5) = h * ρ := by
      have hc := congrArg (fun m : ℕ => (m : ZMod 5)) hwn
      rw [hv] at hc
      push_cast at hc hr
      rw [hn0, hzr, hx5, hy5] at hc
      linear_combination hc - ρ * hr
    have hwS := hblk _ hwr (by omega) (by omega)
    have hℓz : ℓ * z ∈ S n := by simpa using (S n).nsmul_mem hz ℓ
    have hix : i * x ∈ S n := by simpa using (S n).nsmul_mem hxS' i
    have hjy : j * y n ∈ S n := by simpa using (S n).nsmul_mem hyS j
    have hnS' := (S n).add_mem hwS ((S n).add_mem ((S n).add_mem hℓz hix) hjy)
    rw [← hv, hwn] at hnS'
    exact hnS hnS'
  -- Labels other than `1` have no members through `b_* n`.
  have hne (r : ZMod 5) (hr : r ≠ 1) : r * ρ ≠ ρ := by
    have key : ∀ r ρ : ZMod 5, ρ ≠ 0 → r ≠ 1 → r * ρ ≠ ρ := by decide
    exact key r ρ hρ hr
  have hhigh : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, 1 ≤ z → (z : ZMod 5) ≠ ρ → 9 / 100 * (n : ℝ) < z := by
    filter_upwards [hlab] with n hn z hz h1 hzr
    by_contra! hle
    have hs9 : 9 / 100 * (n : ℝ) ≤ s * n :=
      mul_le_mul_of_nonneg_right (by rw [hs]; linarith) (Nat.cast_nonneg n)
    exact hzr (hn.2.2.2 z hz h1 (Nat.le_floor (by linarith))).1
  have hcut (n z : ℕ) (hzE : z ≤ E n) : (z : ℝ) ≤ 67 / 220 * n :=
    (Nat.cast_le.mpr hzE).trans (Nat.floor_le (by positivity))
  -- The fifteen exclusions, by label.
  have e0 := hexcl 10 0 0 1 0 (by norm_num) (by decide) (139 / 2500) (1649 / 5000)
    (by norm_num; linarith) (by norm_num; linarith)
  have e1a := hexcl 2 0 0 8 1 (by norm_num) (by decide) (203 / 2000) (1079 / 10000)
    (by norm_num; linarith) (by norm_num; linarith)
  have e1b := hexcl 5 0 0 5 1 (by norm_num) (by decide) (66 / 625) (83 / 625)
    (by norm_num; linarith) (by norm_num; linarith)
  have e1c := hexcl 8 0 0 2 1 (by norm_num) (by decide) (1223 / 10000) (2319 / 10000)
    (by norm_num; linarith) (by norm_num; linarith)
  have e1d := hexcl 6 0 3 1 1 (by norm_num) (by decide) (1501 / 10000) (1553 / 5000)
    (by norm_num; linarith) (by norm_num; linarith)
  have e2a := hexcl 8 1 0 3 2 (by norm_num) (by decide) (593 / 10000) (661 / 5000)
    (by norm_num; linarith) (by norm_num; linarith)
  have e2b := hexcl 5 0 0 5 2 (by norm_num) (by decide) (66 / 625) (83 / 625)
    (by norm_num; linarith) (by norm_num; linarith)
  have e2c := hexcl 2 0 0 4 2 (by norm_num) (by decide) (203 / 1000) (2159 / 10000)
    (by norm_num; linarith) (by norm_num; linarith)
  have e2d := hexcl 4 0 0 3 2 (by norm_num) (by decide) (83 / 400) (609 / 2500)
    (by norm_num; linarith) (by norm_num; linarith)
  have e2e := hexcl 6 0 0 2 2 (by norm_num) (by decide) (2167 / 10000) (2989 / 10000)
    (by norm_num; linarith) (by norm_num; linarith)
  have e2f := hexcl 3 0 5 1 2 (by norm_num) (by decide) (489 / 2000) (199 / 625)
    (by norm_num; linarith) (by norm_num; linarith)
  have e3a := hexcl 5 7 0 1 3 (by norm_num) (by decide) (153 / 2500) (979 / 5000)
    (by norm_num; linarith) (by norm_num; linarith)
  have e3b := hexcl 3 0 0 4 3 (by norm_num) (by decide) (112 / 625) (1993 / 10000)
    (by norm_num; linarith) (by norm_num; linarith)
  have e4a := hexcl 8 3 0 1 4 (by norm_num) (by decide) (89 / 2000) (657 / 2500)
    (by norm_num; linarith) (by norm_num; linarith)
  have e4b := hexcl 3 0 0 3 4 (by norm_num) (by decide) (2389 / 10000) (2657 / 10000)
    (by norm_num; linarith) (by norm_num; linarith)
  -- The interval left to each label.
  let L (n : ℕ) (r : ZMod 5) := labelMembers (S n) (E n) 5 (r * ρ)
  have hL0 : ∀ᶠ n : ℕ in U, (5 : ℝ) * (L n 0).card ≤
      max 0 (67 / 220 * (n : ℝ) - 1649 / 5000 * n + 5) := by
    filter_upwards [hhigh, e0] with n hh₀ h₀
    refine mul_card_labelMembers_le_of_bounds _ _ fun z hz h1 hzE hzr => ?_
    have := hh₀ z hz h1 (hzr ▸ hne 0 (by decide))
    have := hcut n z hzE
    rcases h₀ z hz hzr with h₀ | h₀ <;> constructor <;> linarith
  have hL1 : ∀ᶠ n : ℕ in U, (5 : ℝ) * (L n 1).card ≤
      max 0 (203 / 2000 * (n : ℝ) - leastPositive (S n) + 5) := by
    filter_upwards [e1a, e1b, e1c, e1d] with n h₁ h₂ h₃ h₄
    refine mul_card_labelMembers_le_of_bounds _ _ fun z hz h1 hzE hzr => ?_
    have hxz : (leastPositive (S n) : ℝ) ≤ z := by
      exact_mod_cast (Nat.sInf_le ⟨h1, hz⟩ : leastPositive (S n) ≤ z)
    have := hcut n z hzE
    refine ⟨hxz, ?_⟩
    rcases h₁ z hz hzr with h₁ | h₁ <;> rcases h₂ z hz hzr with h₂ | h₂ <;>
      rcases h₃ z hz hzr with h₃ | h₃ <;> rcases h₄ z hz hzr with h₄ | h₄ <;> linarith
  have hL2 : ∀ᶠ n : ℕ in U, (5 : ℝ) * (L n 2).card ≤
      max 0 (203 / 1000 * (n : ℝ) - 83 / 625 * n + 5) := by
    filter_upwards [hhigh, e2a, e2b, e2c, e2d, e2e, e2f] with n hh₀ h₁ h₂ h₃ h₄ h₅ h₆
    refine mul_card_labelMembers_le_of_bounds _ _ fun z hz h1 hzE hzr => ?_
    have := hh₀ z hz h1 (hzr ▸ hne 2 (by decide))
    have := hcut n z hzE
    constructor
    · rcases h₁ z hz hzr with h₁ | h₁ <;> rcases h₂ z hz hzr with h₂ | h₂ <;> linarith
    · rcases h₃ z hz hzr with h₃ | h₃ <;> rcases h₄ z hz hzr with h₄ | h₄ <;>
        rcases h₅ z hz hzr with h₅ | h₅ <;> rcases h₆ z hz hzr with h₆ | h₆ <;> linarith
  have hL3 : ∀ᶠ n : ℕ in U, (5 : ℝ) * (L n 3).card ≤
      max 0 (67 / 220 * (n : ℝ) - 1993 / 10000 * n + 5) := by
    filter_upwards [hhigh, e3a, e3b] with n hh₀ h₁ h₂
    refine mul_card_labelMembers_le_of_bounds _ _ fun z hz h1 hzE hzr => ?_
    have := hh₀ z hz h1 (hzr ▸ hne 3 (by decide))
    have := hcut n z hzE
    rcases h₁ z hz hzr with h₁ | h₁ <;> rcases h₂ z hz hzr with h₂ | h₂ <;> constructor <;>
      linarith
  have hL4 : ∀ᶠ n : ℕ in U, (5 : ℝ) * (L n 4).card ≤
      max 0 (67 / 220 * (n : ℝ) - 2657 / 10000 * n + 5) := by
    filter_upwards [hhigh, e4a, e4b] with n hh₀ h₁ h₂
    refine mul_card_labelMembers_le_of_bounds _ _ fun z hz h1 hzE hzr => ?_
    have := hh₀ z hz h1 (hzr ▸ hne 4 (by decide))
    have := hcut n z hzE
    rcases h₁ z hz hzr with h₁ | h₁ <;> rcases h₂ z hz hzr with h₂ | h₂ <;> constructor <;>
      linarith
  -- Every member has one of the five labels.
  have hsplit (n : ℕ) : semigroupPrefixCard (S n) (E n) ≤
      (L n 0).card + (L n 1).card + (L n 2).card + (L n 3).card + (L n 4).card := by
    have hcov : ∀ t : ZMod 5, t = 0 * ρ ∨ t = 1 * ρ ∨ t = 2 * ρ ∨ t = 3 * ρ ∨ t = 4 * ρ := by
      have key : ∀ ρ t : ZMod 5, ρ ≠ 0 →
          t = 0 * ρ ∨ t = 1 * ρ ∨ t = 2 * ρ ∨ t = 3 * ρ ∨ t = 4 * ρ := by
        decide
      exact fun t => key ρ t hρ
    unfold semigroupPrefixCard
    refine (Finset.card_le_card (t := L n 0 ∪ L n 1 ∪ L n 2 ∪ L n 3 ∪ L n 4)
      fun z hz => ?_).trans ?_
    · obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
      have hmem (r : ZMod 5) (hr : (z : ZMod 5) = r * ρ) : z ∈ L n r :=
        mem_labelMembers.mpr ⟨Finset.mem_Icc.mp hzI, hzS, hr⟩
      simp only [Finset.mem_union]
      rcases hcov z with h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (hmem 0 h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (hmem 1 h))))
      · exact Or.inl (Or.inl (Or.inr (hmem 2 h)))
      · exact Or.inl (Or.inr (hmem 3 h))
      · exact Or.inr (hmem 4 h)
    · have h₁ := Finset.card_union_le (L n 0 ∪ L n 1 ∪ L n 2 ∪ L n 3) (L n 4)
      have h₂ := Finset.card_union_le (L n 0 ∪ L n 1 ∪ L n 2) (L n 3)
      have h₃ := Finset.card_union_le (L n 0 ∪ L n 1) (L n 2)
      have h₄ := Finset.card_union_le (L n 0) (L n 1)
      omega
  -- Pass to limits.
  have hbound : ∀ᶠ n : ℕ in U, 5 * (semigroupPrefixCard (S n) (E n) : ℝ) ≤
      max 0 (67 / 220 * (n : ℝ) - 1649 / 5000 * n + 5) +
        max 0 (203 / 2000 * (n : ℝ) - leastPositive (S n) + 5) +
        max 0 (203 / 1000 * (n : ℝ) - 83 / 625 * n + 5) +
        max 0 (67 / 220 * (n : ℝ) - 1993 / 10000 * n + 5) +
        max 0 (67 / 220 * (n : ℝ) - 2657 / 10000 * n + 5) := by
    filter_upwards [hL0, hL1, hL2, hL3, hL4] with n h₀ h₁ h₂ h₃ h₄
    have := hsplit n
    have h' : (semigroupPrefixCard (S n) (E n) : ℝ) ≤
        (L n 0).card + (L n 1).card + (L n 2).card + (L n 3).card + (L n 4).card := by
      exact_mod_cast this
    linarith
  have hPc : Tendsto (fun n => (semigroupPrefixCard (S n) (E n) : ℝ) / n) U
      (𝓝 (P (67 / 220))) :=
    hP.tendsto _
  have hpiece (α β : ℝ) :
      Tendsto (fun n : ℕ => max 0 (β * n - α * n + 5) / n) U (𝓝 (max 0 (β - α))) :=
    tendsto_max_div (f := fun _ => (0 : ℝ)) (x := 0) (by simp)
      (tendsto_div_of_abs_sub_le hl (K := 5) (Eventually.of_forall fun n => by
        rw [show β * (n : ℝ) - α * n + 5 - (β - α) * n = 5 by ring]
        norm_num))
  have hpiece1 : Tendsto (fun n : ℕ => max 0 (203 / 2000 * (n : ℝ) - leastPositive (S n) + 5) / n) U
      (𝓝 (max 0 (203 / 2000 - a))) :=
    tendsto_max_div (f := fun _ => (0 : ℝ)) (x := 0) (by simp)
      ((tendsto_sub_div (tendsto_div_of_abs_sub_le hl (K := 5) (c := 203 / 2000)
        (f := fun n : ℕ => 203 / 2000 * (n : ℝ) + 5) (Eventually.of_forall fun n => by
          rw [add_sub_cancel_left]
          norm_num)) hP.scale).congr fun n => by
        ring)
  have hlim := le_of_eventually_le_div (tendsto_mul_div 5 hPc)
    (tendsto_add_div (tendsto_add_div (tendsto_add_div (tendsto_add_div
      (hpiece (1649 / 5000) (67 / 220)) hpiece1) (hpiece (83 / 625) (203 / 1000)))
      (hpiece (1993 / 10000) (67 / 220))) (hpiece (2657 / 10000) (67 / 220))) hbound
  rw [max_eq_left (by norm_num), max_eq_right (by linarith), max_eq_right (by norm_num),
    max_eq_right (by norm_num), max_eq_right (by norm_num)] at hlim
  linarith

end Erdos361.A1
