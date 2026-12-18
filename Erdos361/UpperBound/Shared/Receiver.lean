module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The receiver inequality

Let labels `r₁, …, r_h` modulo `e` sum to the label of a target `τ ∉ S`, each present among the
members of `S` in `[1, E]`, and let the receiver label `r₁` have a full tail above `K`. The sums
of members of the other labels lie in `S`, so their complements `τ - s` of label `r₁` are not in
`S`. Those at least `x` lie in `[x, K]` beside the receiver's own members, and the sums above
`τ - x` lie in a residue class of `(τ - x, (h - 1) E]`. Sumset growth then bounds the label
counts. Dividing by `n` and comparing the least member of the receiver label with the least
positive member gives the limiting form. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Shared

open OpenMathAgents (sumFinset)

/-- Membership in the members of a label in `[1, E]`. -/
theorem mem_labelMembers {S : AddSubmonoid ℕ} {E e z : ℕ} {r : ZMod e} :
    z ∈ labelMembers S E e r ↔ (1 ≤ z ∧ z ≤ E) ∧ z ∈ S ∧ (z : ZMod e) = r := by
  unfold labelMembers
  simp

/-- Naturals in `[A, B]` that are pairwise congruent modulo `e` number at most
`max 0 (B - A + e) / e`. -/
theorem mul_card_le_of_modEq {F : Finset ℕ} {A B : ℤ} {e : ℕ}
    (hF : ∀ z ∈ F, A ≤ (z : ℤ) ∧ (z : ℤ) ≤ B) (hmod : ∀ z ∈ F, ∀ z' ∈ F, z ≡ z' [MOD e]) :
    (e : ℤ) * F.card ≤ max 0 (B - A + e) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  refine le_max_of_le_right ?_
  have hm := F.min'_mem hne
  have hM := F.max'_mem hne
  -- `z ↦ (z - m) / e` is injective on `F`, with values at most `(M - m) / e`.
  have hcard : F.card ≤ (F.max' hne - F.min' hne) / e + 1 := by
    refine (Finset.card_le_card_of_injOn (fun z => (z - F.min' hne) / e)
      (t := Finset.range ((F.max' hne - F.min' hne) / e + 1)) (fun z hz => ?_)
      fun z hz z' hz' h => ?_).trans (by simp)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.sub_le_sub_right (F.le_max' z hz) _)))
    · have h₁ := F.min'_le z hz
      have h₂ := F.min'_le z' hz'
      have d₁ := (Nat.modEq_iff_dvd' h₁).mp (hmod _ hm z hz)
      have d₂ := (Nat.modEq_iff_dvd' h₂).mp (hmod _ hm z' hz')
      have := congrArg (· * e) h
      simp only [Nat.div_mul_cancel d₁, Nat.div_mul_cancel d₂] at this
      omega
  have hdiv := Nat.div_mul_le_self (F.max' hne - F.min' hne) e
  have hmM := F.min'_le _ hM
  have h₁ : e * F.card ≤ F.max' hne - F.min' hne + e := by
    calc e * F.card ≤ e * ((F.max' hne - F.min' hne) / e + 1) := Nat.mul_le_mul_left _ hcard
      _ ≤ F.max' hne - F.min' hne + e := by rw [Nat.mul_add, Nat.mul_comm]; omega
  have h₂ := (hF _ hm).1
  have h₃ := (hF _ hM).2
  have : ((e * F.card : ℕ) : ℤ) ≤ ((F.max' hne - F.min' hne + e : ℕ) : ℤ) := by exact_mod_cast h₁
  push_cast [Nat.cast_sub hmM] at this
  linarith

/-- **Receiver inequality at a split point.** Let labels `r 0, …, r k` sum to the label of
`τ ∉ S`, let `r 1, …, r k` be present in `[1, E]`, and let `r 0` be full in `(K, τ)`. For any
split point `x ≤ K` of label `r 0` below the members of that label in `[1, E]`,
`e ∑ N_{r i} ≤ K - x + (k E - τ + x)₊ + k e`. With `x` the least member of label `r 0` this is
`ReceiverFinite`. With `x = 0` the receiver label need not be present. -/
theorem receiverSplit (S : AddSubmonoid ℕ) (τ E e K k : ℕ) (r : Fin (k + 1) → ZMod e)
    (hk : 1 ≤ k) (hτ : τ ∉ S) (hsum : ∑ i, r i = (τ : ZMod e))
    (hne : ∀ i : Fin k, (labelMembers S E e (r i.succ)).Nonempty) (hEK : E ≤ K)
    (htail : ∀ z : ℕ, K < z → z < τ → (z : ZMod e) = r 0 → z ∈ S) (x : ℕ) (hxK : x ≤ K)
    (hxr : (x : ZMod e) = r 0) (hxmin : ∀ x' ∈ labelMembers S E e (r 0), x ≤ x') :
    (e : ℤ) * ∑ i, ((labelMembers S E e (r i)).card : ℤ) ≤
      K - x + max 0 ((k : ℤ) * E - τ + x) + k * e := by
  classical
  -- The other labels and the sums of their members.
  set X : Fin k → Finset ℕ := fun i => labelMembers S E e (r i.succ) with hXdef
  have hgrow := sumsetGrowth k X hk hne
  have hsig (s : ℕ) (hs : s ∈ sumFinset X) :
      s ∈ S ∧ k ≤ s ∧ s ≤ k * E ∧ (s : ZMod e) + r 0 = τ := by
    obtain ⟨f, hf, rfl⟩ := (OpenMathAgents.mem_sumFinset_iff X s).mp hs
    have hmem (i : Fin k) := mem_labelMembers.mp (hf i)
    refine ⟨S.sum_mem fun i _ => (hmem i).2.1, ?_, ?_, ?_⟩
    · calc k = ∑ _i : Fin k, 1 := by simp
        _ ≤ ∑ i, f i := Finset.sum_le_sum fun i _ => (hmem i).1.1
    · calc ∑ i, f i ≤ ∑ _i : Fin k, E := Finset.sum_le_sum fun i _ => (hmem i).1.2
        _ = k * E := by simp
    · rw [← hsum, Fin.sum_univ_succ, add_comm, Nat.cast_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (hmem i).2.2
  -- The sums up to `τ - x` have complements of the receiver label outside `S`, in `[x, K]`.
  set F₁ := (sumFinset X).filter (fun s => s + x ≤ τ) with hF₁
  set F₂ := (sumFinset X).filter (fun s => ¬ s + x ≤ τ) with hF₂
  have hsplit : F₁.card + F₂.card = (sumFinset X).card :=
    Finset.card_filter_add_card_filter_not _
  set Z := (Finset.Icc x K).filter (fun z : ℕ => (z : ZMod e) = r 0) with hZ
  set G := (Finset.Icc x K).filter (fun z : ℕ => (z : ZMod e) = r 0 ∧ z ∉ S) with hG
  have hF₁G : F₁.card ≤ G.card := by
    refine Finset.card_le_card_of_injOn (fun s => τ - s) (fun s hs => ?_)
      fun s hs s' hs' hss' => ?_
    · have hsX : s ∈ sumFinset X := (Finset.mem_filter.mp hs).1
      have hsx : s + x ≤ τ := (Finset.mem_filter.mp hs).2
      obtain ⟨hsS, hks, -, hlab⟩ := hsig s hsX
      have hlab' : ((τ - s : ℕ) : ZMod e) = r 0 := by
        rw [Nat.cast_sub (by omega), ← hlab]
        ring
      have hnot : τ - s ∉ S := fun hmem => hτ (by
        have := S.add_mem hsS hmem
        rwa [Nat.add_sub_cancel' (by omega)] at this)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨show x ≤ τ - s by omega, ?_⟩, hlab', hnot⟩
      show τ - s ≤ K
      by_contra hK
      exact hnot (htail (τ - s) (by omega) (by omega) hlab')
    · have h₁ : s + x ≤ τ := (Finset.mem_filter.mp hs).2
      have h₂ : s' + x ≤ τ := (Finset.mem_filter.mp hs').2
      simp only at hss'
      omega
  -- The receiver's own members lie in `[x, K]` too, and in `S`.
  have hGZ : G.card + (labelMembers S E e (r 0)).card ≤ Z.card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨hzI, hzr, -⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzI, hzr⟩
      · obtain ⟨⟨-, hzE⟩, -, hzr⟩ := mem_labelMembers.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxmin z hz, by omega⟩, hzr⟩
    · rw [Finset.disjoint_left]
      intro z hzG hzL
      exact (Finset.mem_filter.mp hzG).2.2 (mem_labelMembers.mp hzL).2.1
  have hZcard := mul_card_le_of_modEq (F := Z) (A := x) (B := K)
    (fun z hz => by
      obtain ⟨hzI, -⟩ := Finset.mem_filter.mp hz
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hzI
      exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩)
    fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
      ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm)
  -- The sums above `τ - x` lie in one class of `(τ - x, k E]`.
  have hF₂card := mul_card_le_of_modEq (F := F₂) (A := τ + e - x) (B := k * E)
    (fun s hs => by
      have hsX : s ∈ sumFinset X := (Finset.mem_filter.mp hs).1
      have hsx : ¬ s + x ≤ τ := (Finset.mem_filter.mp hs).2
      obtain ⟨-, -, hsE, hlab⟩ := hsig s hsX
      refine ⟨?_, by exact_mod_cast hsE⟩
      have hdvd : (e : ℤ) ∣ (s + x : ℕ) - (τ : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        push_cast
        rw [hxr, hlab]
      have := Int.le_of_dvd (by push_cast; omega) hdvd
      push_cast at this
      linarith)
    fun s hs s' hs' => (ZMod.natCast_eq_natCast_iff s s' e).mp (by
      have h₁ := (hsig s (Finset.mem_filter.mp hs).1).2.2.2
      have h₂ := (hsig s' (Finset.mem_filter.mp hs').1).2.2.2
      exact add_right_cancel (h₁.trans h₂.symm))
  -- Combine.
  rw [Fin.sum_univ_succ]
  rw [max_eq_right (by omega)] at hZcard
  have hsum' : (∑ i : Fin k, ((labelMembers S E e (r i.succ)).card : ℤ)) + 1 ≤
      F₁.card + F₂.card + k := by
    have hXsum : ∑ i, (X i).card = ∑ i : Fin k, (labelMembers S E e (r i.succ)).card := rfl
    have : ∑ i : Fin k, (labelMembers S E e (r i.succ)).card + 1 ≤ F₁.card + F₂.card + k := by
      omega
    exact_mod_cast this
  have hGZ' : (G.card : ℤ) + (labelMembers S E e (r 0)).card ≤ Z.card := by exact_mod_cast hGZ
  have hF₁G' : (F₁.card : ℤ) ≤ G.card := by exact_mod_cast hF₁G
  have he' : (0 : ℤ) ≤ e := by positivity
  have key := mul_le_mul_of_nonneg_left (show ((labelMembers S E e (r 0)).card : ℤ) +
      ∑ i : Fin k, ((labelMembers S E e (r i.succ)).card : ℤ) + 1 ≤ Z.card + F₂.card + k by
    linarith) he'
  have hF₂' : (e : ℤ) * F₂.card ≤ max 0 ((k : ℤ) * E - τ + x) :=
    hF₂card.trans (le_of_eq (by congr 1; ring))
  linarith

/-- **Receiver inequality, finite form.** -/
theorem receiverFinite : ReceiverFinite := by
  intro S τ E e K h r hh hτ _ _ hsum hne hEK htail x hx hxmin
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have h0 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
  rw [h0] at htail hx hxmin
  obtain ⟨⟨-, hxE⟩, -, hxr⟩ := mem_labelMembers.mp hx
  have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = k := by push_cast; ring
  rw [hk1]
  exact receiverSplit S τ E e K k r (by omega) hτ hsum (fun i => hne i.succ) hEK htail x
    (hxE.trans hEK) hxr hxmin

/-- **Receiver inequality, limiting form.** -/
theorem receiverLimit : ReceiverLimit := by
  intro U S P a τ τ₀ e h r hh E σ C μ θ hP hτS hτ _ hsum hE hσ hμ hμpos hθ htail
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have h0 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
  rw [h0] at htail
  have hl := hP.le_atTop
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  -- Eventually every label is present.
  have hpresent : ∀ᶠ n : ℕ in (U : Filter ℕ), ∀ i,
      (labelMembers (S n) (E n) e (r i)).Nonempty := by
    rw [eventually_all]
    intro i
    filter_upwards [(hμ (r i)).eventually (lt_mem_nhds (hμpos i))] with n hn
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div] at hn
    exact lt_irrefl 0 hn
  -- The finite form at each target, with `K = max(E, ⌈C n + θ n⌉)`.
  have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ),
      ∑ i, ((e * (labelMembers (S n) (E n) e (r i)).card : ℝ)) ≤
        max (E n : ℝ) (max (C * n + θ n) 0 + 1) +
          max (-(leastPositive (S n) : ℝ)) (k * E n - τ n) + k * e := by
    filter_upwards [hpresent, hτS, hsum, htail] with n hpr hτn hsumn htailn
    set K := max (E n) ⌈C * n + θ n⌉₊ with hKdef
    set L := labelMembers (S n) (E n) e (r 0) with hLdef
    have hx := L.min'_mem (hpr 0)
    obtain ⟨⟨h1, hxE⟩, hxS, hxr⟩ := mem_labelMembers.mp hx
    have key := receiverSplit (S n) (τ n) (E n) e K k r (by omega) hτn hsumn
      (fun i => hpr i.succ) (le_max_left _ _)
      (fun z hKz hzτ hzr => htailn z (by
        have h₁ := Nat.le_ceil (C * n + θ n)
        have h₂ : (⌈C * n + θ n⌉₊ : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
        have h₃ : (K : ℝ) < z := by exact_mod_cast hKz
        linarith) hzτ hzr)
      (L.min' (hpr 0)) (hxE.trans (le_max_left _ _)) hxr fun x' hx' => L.min'_le x' hx'
    have keyR : (e : ℝ) * ∑ i, ((labelMembers (S n) (E n) e (r i)).card : ℝ) ≤
        K - L.min' (hpr 0) + max 0 ((k : ℝ) * E n - τ n + L.min' (hpr 0)) + k * e := by
      exact_mod_cast key
    -- `K` is at most `max(E, max(C n + θ n, 0) + 1)`.
    have hK : (K : ℝ) ≤ max (E n : ℝ) (max (C * n + θ n) 0 + 1) := by
      rw [hKdef, Nat.cast_max]
      refine max_le_max le_rfl ?_
      rcases le_total (C * n + θ n) 0 with hc | hc
      · rw [Nat.ceil_eq_zero.mpr hc, Nat.cast_zero]
        linarith [le_max_right (C * n + θ n) 0]
      · linarith [Nat.ceil_lt_add_one hc, le_max_left (C * n + θ n) 0]
    -- The receiver's least member is at least the least positive member.
    have hlp : (leastPositive (S n) : ℝ) ≤ L.min' (hpr 0) := by
      have : leastPositive (S n) ≤ L.min' (hpr 0) := Nat.sInf_le ⟨h1, hxS⟩
      exact_mod_cast this
    have hmax : -(L.min' (hpr 0) : ℝ) + max 0 ((k : ℝ) * E n - τ n + L.min' (hpr 0)) ≤
        max (-(leastPositive (S n) : ℝ)) (k * E n - τ n) := by
      rcases le_total 0 ((k : ℝ) * E n - τ n + L.min' (hpr 0)) with hc | hc
      · rw [max_eq_right hc]
        linarith [le_max_right (-(leastPositive (S n) : ℝ)) (k * E n - τ n)]
      · rw [max_eq_left hc]
        linarith [le_max_left (-(leastPositive (S n) : ℝ)) (k * E n - τ n)]
    rw [← Finset.mul_sum]
    linarith
  -- Pass to the limit.
  have hlim := le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ => hμ (r i))
    ((((hE.max (((tendsto_const_nhds.add hθ).max tendsto_const_nhds).add h1n)).add
      (hP.scale.neg.max ((hE.const_mul (k : ℝ)).sub hτ))).add
        (h1n.const_mul ((k : ℝ) * e)))) (by
    filter_upwards [hbound, hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [← Finset.sum_div]
    refine (div_le_div_of_nonneg_right hn hn'.le).trans (le_of_eq ?_)
    rw [add_div, add_div, ← max_div_div_right hn'.le, add_div, ← max_div_div_right hn'.le,
      zero_div, add_div, mul_div_assoc, div_self hn'.ne', mul_one, ← max_div_div_right hn'.le,
      neg_div, sub_div, mul_div_assoc, mul_one_div])
  simp only [add_zero, mul_zero] at hlim
  have m₁ : max σ (max C 0) ≤ σ + max 0 (C - σ) := by
    refine max_le (by linarith [le_max_left 0 (C - σ)]) (max_le ?_ ?_)
    · linarith [le_max_right 0 (C - σ)]
    · linarith [le_max_left 0 (C - σ)]
  have m₂ : max (-a) ((k : ℝ) * σ - τ₀) ≤ (k : ℝ) * σ - τ₀ + max 0 (τ₀ - k * σ - a) :=
    max_le (by linarith [le_max_right 0 (τ₀ - k * σ - a)])
      (by linarith [le_max_left 0 (τ₀ - k * σ - a)])
  have hk1 : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
  rw [hk1]
  push_cast
  linarith

end Erdos361.Shared
