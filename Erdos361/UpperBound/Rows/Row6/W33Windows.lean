module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.ConsecutiveTriple
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.RepeatedSlots
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # Row 6 on `[1/8, 17/133]`: the three windows ending at `37/84`

At the cutoff `s = 37/84`, for least members of scale `a ∈ [1/8, 17/133]`, the windows of period
`x_n` are `z₀ = Z_a(s)`, `z₁ = Z_a(s - a)` and the short prefix `p = P(s - 2a)`, since
`s - 3a < a`. The triples `(s, s, s - 2a)` and `(s, s - a, s - a)` fit the budget `1 + a`, and
purity bounds both: `V = 2 z₀ + p ≤ a` and, under excess `P(s) > 3/28`, `U = z₀ + 2 z₁ ≤ a`.

A saturation `V = a + Δ` gives an order `e ≥ 8`. The short slot has a nonzero label by the
half-word bound, its zero label lies in `[a, s - 2a]` and its nonzero label above the purity
height `H = 1 - 3s + 4a + eΔ`, so the vacancy gives `2eΔ ≤ 5s - 1 - 10a < 0`. A saturation
`U = a + Δ` has a nonzero middle label, since otherwise `U ≤ a/2 + 2a/e`. Its two middle fibers
put `H` below `s - 3a/2`, and the short prefix lies in the middle support, of rank at most
`(e + 1)/3`, so `e p ≤ (s - 3a) + ((e - 2)/3)(s - 2a - H)₊`. Both signs of `s - 2a - H`
contradict the excess. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Two fibers of a period `y n` modulo `e`, with no members of their labels in `(0, L i n]`,
miss together at least `(min(Y, l₁ - t₁ + Y) + min(Y, l₂ - t₂ + Y))/e` of their windows in the
limit. -/
theorem two_fibers_le (hl : (U : Filter ℕ) ≤ atTop) {e : ℕ} (he : 0 < e) {y T₁ T₂ : ℕ → ℕ}
    {L₁ L₂ H : ℕ → ℝ} {Y t₁ t₂ l₁ l₂ h : ℝ} (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y))
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t₁))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 t₂))
    (hL₁ : Tendsto (fun n => L₁ n / n) U (𝓝 l₁)) (hL₂ : Tendsto (fun n => L₂ n / n) U (𝓝 l₂))
    (hH : Tendsto (fun n => H n / n) U (𝓝 h)) (hey : ∀ᶠ n in U, e ∣ y n)
    (hle : ∀ᶠ n in U, (min ((y n / e : ℕ) : ℝ) ((L₁ n - T₁ n + y n) / e - 1) - 1) +
      (min ((y n / e : ℕ) : ℝ) ((L₂ n - T₂ n + y n) / e - 1) - 1) ≤ H n) :
    min Y (l₁ - t₁ + Y) + min Y (l₂ - t₂ + Y) ≤ e * h := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  have hφ : Tendsto (fun n => ((y n / e : ℕ) : ℝ) / n) U (𝓝 (Y / e)) := by
    refine (hy.div_const (e : ℝ)).congr' ?_
    filter_upwards [hey] with n hn
    rw [Nat.cast_div hn he'.ne']
    ring
  have hB (L : ℕ → ℝ) (T : ℕ → ℕ) (l t : ℝ) (hL : Tendsto (fun n => L n / n) U (𝓝 l))
      (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) :
      Tendsto (fun n => ((L n - T n + y n) / e - 1) / n) U (𝓝 ((l - t + Y) / e - 0)) := by
    refine ((((hL.sub hT).add hy).div_const (e : ℝ)).sub h1n).congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hlim := le_of_tendsto_of_tendsto (((hφ.min (hB L₁ T₁ l₁ t₁ hL₁ hT₁)).sub h1n).add
    ((hφ.min (hB L₂ T₂ l₂ t₂ hL₂ hT₂)).sub h1n)) hH (by
      filter_upwards [hle, hl (eventually_gt_atTop 0)] with n hn hn0
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [min_div_div_right hn'.le, min_div_div_right hn'.le, ← sub_div, ← sub_div, ← add_div]
      exact div_le_div_of_nonneg_right hn hn'.le)
  rw [sub_zero, sub_zero, sub_zero, sub_zero, min_div_div_right he'.le,
    min_div_div_right he'.le, ← add_div, div_le_iff₀ he'] at hlim
  linarith

/-- The word `(s, s, s - 2a)` is bounded by one period under the two short-slot gates. -/
theorem twoTop_le_of_gates (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {s : ℝ} (ha0 : 0 < a) (_hs : s ≤ 1) (hsa : 3 * a ≤ s) (has : s ≤ 4 * a)
    (hbudget : 3 * s - 3 * a ≤ 1) (hshort : 5 * s - 1 ≤ 10 * a) :
    2 * windowMass P a s + P (s - 2 * a) ≤ a := by
  classical
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha0
  set x : ℕ → ℕ := fun n => leastPositive (S n) with hxdef
  have hp : windowMass P a (s - 2 * a) = P (s - 2 * a) := by
    rw [windowMass, profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
      (s - 2 * a - a) (by linarith), sub_zero]
  by_contra! hgt
  set Δ := 2 * windowMass P a s + P (s - 2 * a) - a with hΔdef
  have hΔ0 : 0 < Δ := by linarith
  let t : Fin 3 → ℝ := ![s, s, s - 2 * a]
  have ht0 : t 0 = s := rfl
  have ht1 : t 1 = s := rfl
  have ht2 : t 2 = s - 2 * a := rfl
  have hsumt : ∑ i, t i = 3 * s - 2 * a := by
    rw [Fin.sum_univ_three, ht0, ht1, ht2]
    ring
  obtain ⟨T, hTle, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P x a (fun n => n) 1 3 t
    hP.toIsProfile hx (tendsto_natCast_div_self hl) (by linarith)
    (fun i => by fin_cases i <;> simp [t] <;> linarith) (by rw [hsumt]; linarith)
  have hsum : ∑ i, windowMass P a (t i) = a + Δ := by
    rw [Fin.sum_univ_three, ht0, ht1, ht2, hp]
    linarith
  obtain ⟨e, b, A, θ, he0, -, hθ, hev, ⟨-, he8⟩, ⟨hA0, hAcard, hsumA, hnestA⟩, ⟨hholes, -⟩, -,
      hpure⟩ := saturatedTriple U S P a x a Δ t T hP h420 hx hTlim hTbud
    (fun i j hij => Eventually.of_forall (hTnest i j hij)) hsum hΔ0
  have : NeZero e := ⟨he0.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  rw [hsumt] at hpure
  rw [sumFinset_three] at hsumA
  have hA01 : A 0 = A 1 := (hnestA 0 1 le_rfl).antisymm (hnestA 1 0 le_rfl)
  have hcard : 2 * (A 0).card + (A 2).card = e + 1 := by
    rw [Fin.sum_univ_three, ← hA01] at hAcard
    omega
  -- The short slot has a nonzero label: otherwise `A 0` has half the labels and misses the
  -- even target in its double.
  obtain ⟨α, hαA, hα0⟩ : ∃ α ∈ A 2, α ≠ 0 := by
    by_contra! hall
    have hA2 : A 2 = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hA0 2, hall⟩
    have hc : 2 * (A 0).card = e := by
      rw [hA2, Finset.card_singleton] at hcard
      omega
    obtain ⟨n, hn420, hnb⟩ := (h420.and hev).exists
    have hmiss : (n : ZMod e) ∉ A 0 + A 0 := by
      rw [hnb.2.1]
      intro hb
      refine (hsumA b).mp ?_ rfl
      rw [← hA01, hA2]
      exact Finset.mem_add.mpr ⟨b, hb, 0, Finset.mem_singleton_self 0, add_zero b⟩
    have hhw := halfWordZMod e n (A 0) hmiss
    rcases Nat.even_or_odd e with he2 | he2
    · have := hhw.2 he2 (even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans hn420))
      omega
    · have := hhw.1 he2
      omega
  -- The zero label lies in `[x_n, T 2 n]` and the label `α` above the purity height.
  have hT2 (n : ℕ) : T 2 n ≤ n := by
    have h₁ := hTle 2 n
    rw [ht2] at h₁
    have h₂ : (s - 2 * a) * n ≤ n := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show s - 2 * a ≤ 1 by linarith) (Nat.cast_nonneg n)
    exact_mod_cast h₁.trans h₂
  have hle : ∀ᶠ n in U,
      (min ((x n / e : ℕ) : ℝ) ((((x n : ℝ) - 1) - T 2 n + x n) / e - 1) - 1) +
        (min ((x n / e : ℕ) : ℝ)
          (((1 - (3 * s - 2 * a) + 2 * a + e * Δ) * n - θ n - T 2 n + x n) / e - 1) - 1)
        ≤ ∑ i, ∑ β ∈ A i, (windowHoles (S n) (x n) e (T i n) β : ℝ) := by
    filter_upwards [hev, hpure] with n hevn hpn
    have h₀ := le_windowHoles (S := S n) (T := T 2 n) (α := 0) (L := (x n : ℝ) - 1) he0 hevn.1
      fun z hzS _ _ => by
        rcases Nat.eq_zero_or_pos z with rfl | hz
        · exact Or.inl rfl
        · refine Or.inr ?_
          have : x n ≤ z := Nat.sInf_le (show z ∈ {w | 0 < w ∧ w ∈ S n} from ⟨hz, hzS⟩)
          have : (x n : ℝ) ≤ z := by exact_mod_cast this
          linarith
    have h₁ := le_windowHoles (S := S n) (T := T 2 n) (α := α) he0 hevn.1
      fun z hzS hzT hzα => Or.inr (hpn z hzS (hzT.trans (hT2 n)) (by rw [hzα]; exact hα0))
    have hpair : (windowHoles (S n) (x n) e (T 2 n) 0 : ℝ) + windowHoles (S n) (x n) e (T 2 n) α ≤
        ∑ i, ∑ β ∈ A i, (windowHoles (S n) (x n) e (T i n) β : ℝ) := by
      rw [Fin.sum_univ_three]
      have h2 : (windowHoles (S n) (x n) e (T 2 n) 0 : ℝ) + windowHoles (S n) (x n) e (T 2 n) α ≤
          ∑ β ∈ A 2, (windowHoles (S n) (x n) e (T 2 n) β : ℝ) := by
        rw [← Finset.sum_pair (f := fun β => (windowHoles (S n) (x n) e (T 2 n) β : ℝ))
          hα0.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.insert_subset (hA0 2) (Finset.singleton_subset_iff.mpr hαA))
          fun _ _ _ => Nat.cast_nonneg _
      have h₃ := Finset.sum_nonneg fun β (_ : β ∈ A 0) =>
        (Nat.cast_nonneg (windowHoles (S n) (x n) e (T 0 n) β) : (0 : ℝ) ≤ _)
      have h₄ := Finset.sum_nonneg fun β (_ : β ∈ A 1) =>
        (Nat.cast_nonneg (windowHoles (S n) (x n) e (T 1 n) β) : (0 : ℝ) ≤ _)
      linarith
    linarith
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  have hL₁ : Tendsto (fun n => ((x n : ℝ) - 1) / n) U (𝓝 (a - 0)) :=
    (hx.tendsto.sub h1n).congr fun n => (sub_div _ _ _).symm
  have hL₂ : Tendsto (fun n => ((1 - (3 * s - 2 * a) + 2 * a + e * Δ) * n - θ n) / n) U
      (𝓝 ((1 - (3 * s - 2 * a) + 2 * a + e * Δ) - 0)) := by
    refine (tendsto_const_nhds.sub hθ).congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have key := two_fibers_le hl he0 hx.tendsto (hTlim 2) (hTlim 2) hL₁ hL₂ hholes
    (hev.mono fun n hn => hn.1) hle
  rw [ht2, sub_zero, sub_zero, min_eq_right (show a - (s - 2 * a) + a ≤ a by linarith),
    show (e : ℝ) * (a / e - Δ) = a - e * Δ by field_simp] at key
  have heΔ : 0 < (e : ℝ) * Δ := by positivity
  rcases min_cases a (1 - (3 * s - 2 * a) + 2 * a + e * Δ - (s - 2 * a) + a) with
    ⟨hmin, -⟩ | ⟨hmin, -⟩ <;> rw [hmin] at key <;> linarith

/-- The two top slots and the short slot at the Row 6 cutoff. -/
theorem twoTop_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 8 ≤ a)
    (ha' : a ≤ 17 / 133) : 2 * windowMass P a (37 / 84) + P (37 / 84 - 2 * a) ≤ a :=
  twoTop_le_of_gates hP h420 (s := 37 / 84) (by linarith) (by norm_num) (by linarith) (by linarith)
    (by linarith) (by linarith)

/-- The word `(s, s - a, s - a)` is bounded by one period under the purity-height gates. -/
theorem topMid_le_of_gates (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {s r : ℝ} (ha0 : 0 < a) (hs : s ≤ 1) (hsa : 3 * a ≤ s)
    (hbudget : 3 * s - 3 * a ≤ 1) (_hpair : 2 * s ≤ 1 + a)
    (hV : 2 * windowMass P a s + P (s - 2 * a) ≤ a) (hex : r < P s)
    (hhigh : s - a - a / 2 ≤ 1 - 3 * s + 4 * a + 8 * (2 * r - 3 * a / 2) - 3 * (s - 3 * a) / 2)
    (hlow : 0 < 4 * s - 1 - 6 * a → (4 * s - 1 - 6 * a) / 3 ≤ 4 * r / 3 - a ∧
      (s - 3 * a) / 8 + (4 * s - 1 - 6 * a) / 4 ≤ 4 * r / 3 - a) :
    windowMass P a s + 2 * windowMass P a (s - a) ≤ a := by
  classical
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha0
  set x : ℕ → ℕ := fun n => leastPositive (S n) with hxdef
  have hm : P s = windowMass P a s + windowMass P a (s - a) +
      P (s - 2 * a) := by
    rw [windowMass, windowMass, show (s : ℝ) - a - a = s - 2 * a by ring]
    ring
  have hp0 : 0 ≤ P (s - 2 * a) := profile_nonneg hP.toIsProfile _
  by_contra! hgt
  set Δ := windowMass P a s + 2 * windowMass P a (s - a) - a with hΔdef
  have hΔ0 : 0 < Δ := by linarith
  let t : Fin 3 → ℝ := ![s, s - a, s - a]
  have ht0 : t 0 = s := rfl
  have ht1 : t 1 = s - a := rfl
  have ht2 : t 2 = s - a := rfl
  have hsumt : ∑ i, t i = 3 * s - 2 * a := by
    rw [Fin.sum_univ_three, ht0, ht1, ht2]
    ring
  obtain ⟨T, hTle, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P x a (fun n => n) 1 3 t
    hP.toIsProfile hx (tendsto_natCast_div_self hl) (by linarith)
    (fun i => by fin_cases i <;> simp [t] <;> linarith) (by rw [hsumt]; linarith)
  have hsum : ∑ i, windowMass P a (t i) = a + Δ := by
    rw [Fin.sum_univ_three, ht0, ht1, ht2]
    linarith
  obtain ⟨e, b, A, θ, he0, -, hθ, hev, ⟨-, he8⟩, ⟨hA0, hAcard, -, hnestA⟩, ⟨hholes, hZ⟩, -,
      hpure⟩ := saturatedTriple U S P a x a Δ t T hP h420 hx hTlim hTbud
    (fun i j hij => Eventually.of_forall (hTnest i j hij)) hsum hΔ0
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  have he8' : (8 : ℝ) ≤ e := by exact_mod_cast he8
  rw [hsumt] at hpure
  have hA12 : A 1 = A 2 := (hnestA 1 2 le_rfl).antisymm (hnestA 2 1 le_rfl)
  have hA10 : A 1 ⊆ A 0 := hnestA 1 0 (by rw [ht0, ht1]; linarith)
  have hk : 3 * (A 1).card ≤ e + 1 := by
    rw [Fin.sum_univ_three, ← hA12] at hAcard
    have := Finset.card_le_card hA10
    omega
  -- The middle support has a nonzero label: otherwise `U ≤ a/2 + 2a/e < a`.
  obtain ⟨α, hαA, hα0⟩ : ∃ α ∈ A 1, α ≠ 0 := by
    by_contra! hall
    have hA1 : A 1 = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hA0 1, hall⟩
    have hZ1 := hZ 1
    rw [hA1, Finset.card_singleton, Nat.cast_one, one_mul, ht1] at hZ1
    have h2 := twoSlots (U : Filter ℕ) S P a x a hP hx s s (by linarith) (by linarith)
      (by linarith)
    have h8 : a / e ≤ a / 8 := div_le_div_of_nonneg_left ha0.le (by norm_num) he8'
    linarith
  -- The two middle fibers of `α` put the purity height below `s - 3a/2`.
  set η := 1 - (3 * s - 2 * a) + 2 * a + e * Δ with hηdef
  have hTn (i : Fin 3) (hi : i ≠ 0) (n : ℕ) : T i n ≤ n := by
    have h₁ := hTle i n
    have hti : t i = s - a := by fin_cases i <;> simp_all [t]
    rw [hti] at h₁
    have h₂ : (s - a) * n ≤ n := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show s - a ≤ 1 by linarith) (Nat.cast_nonneg n)
    exact_mod_cast h₁.trans h₂
  have hle : ∀ᶠ n in U,
      (min ((x n / e : ℕ) : ℝ) ((η * n - θ n - T 1 n + x n) / e - 1) - 1) +
        (min ((x n / e : ℕ) : ℝ) ((η * n - θ n - T 2 n + x n) / e - 1) - 1)
        ≤ ∑ i, ∑ β ∈ A i, (windowHoles (S n) (x n) e (T i n) β : ℝ) := by
    filter_upwards [hev, hpure] with n hevn hpn
    have hfib (i : Fin 3) (hi : i ≠ 0) :=
      le_windowHoles (S := S n) (T := T i n) (α := α) (L := η * n - θ n) he0 hevn.1
        fun z hzS hzT hzα => Or.inr (hpn z hzS (hzT.trans (hTn i hi n)) (by rw [hzα]; exact hα0))
    have hone (i : Fin 3) (hαi : α ∈ A i) : (windowHoles (S n) (x n) e (T i n) α : ℝ) ≤
        ∑ β ∈ A i, (windowHoles (S n) (x n) e (T i n) β : ℝ) :=
      Finset.single_le_sum (f := fun β => (windowHoles (S n) (x n) e (T i n) β : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hαi
    have h₀ := Finset.sum_nonneg fun β (_ : β ∈ A 0) =>
      (Nat.cast_nonneg (windowHoles (S n) (x n) e (T 0 n) β) : (0 : ℝ) ≤ _)
    rw [Fin.sum_univ_three]
    linarith [hfib 1 (by decide), hfib 2 (by decide), hone 1 hαA, hone 2 (hA12 ▸ hαA)]
  have hL : Tendsto (fun n => (η * n - θ n) / n) U (𝓝 (η - 0)) := by
    refine (tendsto_const_nhds.sub hθ).congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have key := two_fibers_le hl he0 hx.tendsto (hTlim 1) (hTlim 2) hL hL hholes
    (hev.mono fun n hn => hn.1) hle
  rw [ht1, ht2, sub_zero, show (e : ℝ) * (a / e - Δ) = a - e * Δ by field_simp] at key
  have heΔ : 0 < (e : ℝ) * Δ := by positivity
  have hη : 2 * (η - (s - a) + a) ≤ a - e * Δ := by
    rcases min_cases a (η - (s - a) + a) with ⟨hmin, -⟩ | ⟨hmin, -⟩ <;>
      rw [hmin] at key <;> linarith
  -- The short prefix lies in the middle support.
  have hpre := mul_profile_le_of_support hP he0 (hA0 1) (hTlim 1) (t := s - 2 * a)
    (by linarith) (by rw [ht1]; linarith) (by linarith) hθ
    (hev.mono fun n hn => ⟨hn.1, hn.2.2.1 1⟩) hpure
  rw [max_eq_right (show (0 : ℝ) ≤ s - 2 * a - a by linarith)] at hpre
  rw [hηdef] at hpre hη
  have hk' : 3 * ((A 1).card : ℝ) ≤ e + 1 := by exact_mod_cast hk
  have h8Δ : 8 * Δ ≤ e * Δ := mul_le_mul_of_nonneg_right he8' hΔ0.le
  have h8p : 8 * P (s - 2 * a) ≤ e * P (s - 2 * a) :=
    mul_le_mul_of_nonneg_right he8' hp0
  rcases le_or_gt (s - 2 * a - (1 - (3 * s - 2 * a) + 2 * a + e * Δ)) 0 with
    hneg | hpos
  · -- No nonzero label below `s - 2a`.
    rw [max_eq_left hneg, mul_zero, add_zero] at hpre
    have hmass : 2 * r - 3 * a / 2 < Δ + 3 * P (s - 2 * a) / 2 := by
      linarith only [hV, hm, hex, hΔdef]
    linarith only [hη, heΔ, h8Δ, h8p, hpre, hmass, hhigh]
  · rw [max_eq_right hpos.le] at hpre
    have h₁ : 0 ≤ ((e : ℝ) - 2 - 3 * ((A 1).card - 1)) *
        (s - 2 * a - (1 - (3 * s - 2 * a) + 2 * a + e * Δ)) :=
      mul_nonneg (by linarith) hpos.le
    have h₂ : 0 ≤ (e : ℝ) * Δ * ((e : ℝ) - 4) := mul_nonneg heΔ.le (by linarith)
    obtain ⟨hlo, hdens⟩ := hlow (by linarith only [hpos, heΔ])
    have h₃ : 0 ≤ ((e : ℝ) - 8) * (3 * (4 * r / 3 - a) - (4 * s - 1 - 6 * a)) :=
      mul_nonneg (by linarith) (by linarith only [hlo])
    have h₄ : 0 < (e : ℝ) * (3 * P (s - 2 * a) + 2 * Δ - 3 * (4 * r / 3 - a)) :=
      mul_pos he' (by linarith only [hV, hm, hex, hΔdef])
    nlinarith only [hpre, h₁, h₂, h₃, h₄, hdens]

/-- The top slot and the two middle slots at the Row 6 cutoff. -/
theorem topMid_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 8 ≤ a)
    (ha' : a ≤ 17 / 133) (hex : 3 / 28 < P (37 / 84)) :
    windowMass P a (37 / 84) + 2 * windowMass P a (37 / 84 - a) ≤ a :=
  topMid_le_of_gates hP h420 (s := 37 / 84) (r := 3 / 28)
    (by linarith) (by norm_num) (by linarith) (by linarith) (by linarith)
    (twoTop_le hP h420 ha ha') hex (by linarith) (fun _ => ⟨by linarith, by linarith⟩)

end Erdos361.Row6
