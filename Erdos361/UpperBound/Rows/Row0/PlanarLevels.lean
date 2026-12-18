module

public import Erdos361.Certificates.Row0Planes.Cover
public import Erdos361.UpperBound.Rows.Row0.PlanarRows
public import Erdos361.UpperBound.Rows.Row0.TwoLines
public import Erdos361.UpperBound.Rows.Row0.ZeroLevel
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Bool.Count
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Monoid

/-! # Two to five lines at the row-zero cutoff

A planar model of the prefix with two to five lines, the zero line in the lower half, has
limiting line masses, zero-line defects and holes that satisfy every row of its planar system:
the monotone paths through the doubled cap, the extents of the lines, and the zero-line rows.
The kernel-checked duals then bound the mass by `1/30`, against strict excess. Two lines with a
zero line of large doubling are excluded by `two_lines_large` instead.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0

open Certificates.Row0Planes

/-- The form of an appended list of terms. -/
theorem form_append (ts ts' : List (ℕ × Certificates.NQ)) (x : ℕ → ℝ) :
    form (ts ++ ts') x = form ts x + form ts' x := by
  simp [form, List.map_append, List.sum_append]

/-- The form of the terms of the cells of a path is the sum of the cell forms. -/
theorem form_flatMap (L : List (ℕ × ℕ)) (f : ℕ × ℕ → List (ℕ × Certificates.NQ))
    (x : ℕ → ℝ) : form (L.flatMap f) x = (L.map fun c => form (f c) x).sum := by
  induction L with
  | nil => simp [form]
  | cons c L ih => rw [List.flatMap_cons, form_append, ih, List.map_cons, List.sum_cons]

/-- The form of one cell. -/
theorem form_cellTerms (q z : ℕ) (c : ℕ × ℕ) (x : ℕ → ℝ) :
    form (cellTerms q z c) x = x c.1 + x c.2 +
      (if c.1 = z then x (q + c.2) else if c.2 = z then x (q + c.1) else 0) := by
  have h1 : (Certificates.NQ.ofNat 1).val = 1 := by
    rw [Certificates.NQ.val_ofNat]
    norm_num
  by_cases hc₁ : c.1 = z
  · simp [cellTerms, form, hc₁, h1]
    ring
  · have hb : Nat.beq c.1 z = false := by
      cases h : Nat.beq c.1 z
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) hc₁
    by_cases hc₂ : c.2 = z
    · simp [cellTerms, form, hb, hc₁, hc₂, h1]
      ring
    · have hb' : Nat.beq c.2 z = false := by
        cases h : Nat.beq c.2 z
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hc₂
      simp [cellTerms, form, hb, hb', hc₁, hc₂, h1]

/-- The cells of a path stay within the steps it takes in each coordinate. -/
theorem cells_le {i j : ℕ} {bs : List Bool} {c : ℕ × ℕ} (hc : c ∈ cells i j bs) :
    c.1 ≤ i + bs.count true ∧ c.2 ≤ j + bs.count false := by
  induction bs generalizing i j with
  | nil =>
    simp only [cells, List.mem_singleton] at hc
    subst hc
    simp
  | cons b bs ih =>
    simp only [cells, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · have := ih hc
      cases b <;> simp only [Bool.cond_false, Bool.cond_true, List.count_cons] at this ⊢ <;>
        simp <;> omega

/-- The number of sites per minimum class is positive. -/
theorem multiplicity_pos {q z k i : ℕ} (hi : i < q) :
    0 < Certificates.Row0Planes.multiplicity q z k i := by
  have key (v : ℕ) (hv : 1 ≤ v) : 0 < ((k + 1) * v + v) / (v + 1) :=
    Nat.div_pos (by nlinarith) (Nat.succ_pos v)
  unfold Certificates.Row0Planes.multiplicity
  cases Nat.blt z i <;> simp only [Bool.cond_false, Bool.cond_true] <;> exact key _ (by omega)

/-- A list sum of normalized counts is the normalized list sum. -/
theorem list_sum_div_cast (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (n : ℕ) :
    (L.map fun c => (f c : ℝ) / n).sum = ((L.map f).sum : ℝ) / n := by
  induction L with
  | nil => simp
  | cons c L ih => simp [ih, add_div]

/-- Negating a Freiman function gives a Freiman function. -/
theorem FreimanFunctionOn.neg {B : Finset ℕ} {w : ℕ → ℚ} (hw : FreimanFunctionOn B w) :
    FreimanFunctionOn B (fun y => -w y) := by
  intro a b c d ha hb hc hd h
  have := hw ha hb hc hd h
  linarith

/-- **Two to five lines are excluded.** Along `U`, let `B n` be the prefix of `S n` up to
`⌊7 n / 30⌋`, with mass `m > 1/30` and doubled mass `D ≤ 56/459`, and let `x n` be the least
positive member, of scale `a` in the central range. A Freiman function `w n` on `B n` with
two to five occupied lines at heights `H n 0 < ⋯`, whose zero line, at position `z` in the
lower half, contains `0` and `x n`, cannot exist. -/
theorem planar_lines_excluded {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcessP : 1 / 30 < P (7 / 30)) (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45)
    {B : ℕ → Finset ℕ} {x : ℕ → ℕ} {m D : ℝ}
    (hB : ∀ᶠ n in U, ∀ y, y ∈ B n ↔ y ≤ ⌊(7 / 30 : ℝ) * n⌋₊ ∧ y ∈ S n)
    (hx : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n ∧ ∀ y ∈ S n, 0 < y → x n ≤ y)
    (hxa : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a))
    (hm : Tendsto (fun n => ((B n).card : ℝ) / n) U (𝓝 m)) (hexcess : 1 / 30 < m)
    (hD : Tendsto (fun n => ((B n + B n).card : ℝ) / n) U (𝓝 D)) (hcap : D ≤ 56 / 459)
    {q z : ℕ} (hq₂ : 2 ≤ q) (hq₅ : q ≤ 5) (hz : 2 * z < q) {w H : ℕ → ℕ → ℚ}
    (hmodel : ∀ᶠ n in U, FreimanFunctionOn (B n) (w n) ∧ StrictMono (H n) ∧
      (∀ y ∈ B n, ∃ i < q, w n y = H n i) ∧ (∀ i < q, ∃ y ∈ B n, w n y = H n i) ∧
      w n 0 = H n z ∧ w n (x n) = H n z) : False := by
  classical
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).mono_left hP.le_atTop
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ → ℕ, E = fun n : ℕ => ⌊(7 / 30 : ℝ) * n⌋₊ := ⟨_, rfl⟩
  have hEle (n : ℕ) : (E n : ℝ) ≤ 7 / 30 * n := by
    rw [hEdef]
    exact Nat.floor_le (by positivity)
  have hEge (n : ℕ) : 7 / 30 * (n : ℝ) - 1 ≤ E n := by
    have := Nat.lt_floor_add_one ((7 / 30 : ℝ) * n)
    rw [hEdef]
    linarith
  replace hB : ∀ᶠ n in U, ∀ y, y ∈ B n ↔ y ≤ E n ∧ y ∈ S n := by rw [hEdef]; exact hB
  -- The scale index `K = ⌊E / x⌋`.
  have hxlow : ∀ᶠ n : ℕ in U, (n : ℝ) < 100 * x n := by
    have h := hxa.eventually (lt_mem_nhds (show (1 / 100 : ℝ) < a by linarith))
    filter_upwards [h, hpos] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ hn'] at h
    linarith
  obtain ⟨K, -, hK⟩ := Shared.boundedEventuallyConst U (fun n => E n / x n) 24 (by
    filter_upwards [hxlow] with n h
    apply Nat.div_le_of_le_mul
    have : (E n : ℝ) ≤ x n * 24 := by linarith [hEle n]
    exact_mod_cast this)
  have hKx : ∀ᶠ n in U, K * x n ≤ E n ∧ E n < (K + 1) * x n := by
    filter_upwards [hK, hx] with n hn ⟨hx0, _⟩
    have h₁ := Nat.div_mul_le_self (E n) (x n)
    have h₂ := Nat.lt_div_mul_add (a := E n) hx0
    rw [hn] at h₁ h₂
    exact ⟨h₁, by rw [Nat.add_mul, Nat.one_mul]; exact h₂⟩
  have hK₁ : (K : ℝ) * a ≤ 7 / 30 := by
    refine le_of_tendsto_of_tendsto (hxa.const_mul (K : ℝ)) tendsto_const_nhds ?_
    filter_upwards [hKx, hpos] with n ⟨h, _⟩ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : ((K * x n : ℕ) : ℝ) ≤ E n := by exact_mod_cast h
    push_cast at hc
    rw [← mul_div_assoc, div_le_iff₀ hn']
    linarith [hEle n]
  have hK₂ : 7 / 30 ≤ ((K : ℝ) + 1) * a := by
    have hlim : Tendsto (fun n : ℕ => 7 / 30 - 1 / (n : ℝ)) U (𝓝 (7 / 30 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hlim
    refine le_of_tendsto_of_tendsto hlim (hxa.const_mul ((K : ℝ) + 1)) ?_
    filter_upwards [hKx, hpos] with n ⟨_, h⟩ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : (E n : ℝ) ≤ ((K + 1) * x n : ℕ) := by exact_mod_cast h.le
    push_cast at hc
    have h3 : 7 / 30 - 1 / (n : ℝ) = (7 / 30 * n - 1) / n := by field_simp
    rw [h3, show ((K : ℝ) + 1) * (x n / n) = ((K + 1) * x n) / n by ring]
    exact div_le_div_of_nonneg_right (by linarith [hEge n]) hn'.le
  have hK₅ : 5 ≤ K := by
    by_contra h
    have : (K : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp h)
    nlinarith
  have hK₂₁ : K ≤ 21 := by
    by_contra h
    have : (22 : ℝ) ≤ K := by exact_mod_cast not_le.mp h
    nlinarith
  -- Lines, their masses and their defects with the zero line.
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℕ → Finset ℕ, F = fun n i => (B n).filter (w n · = H n i) :=
    ⟨_, rfl⟩
  have hFmem {n i y : ℕ} : y ∈ F n i ↔ y ∈ B n ∧ w n y = H n i := by
    rw [hFdef]
    exact Finset.mem_filter
  have hBcard : ∀ᶠ n in U, (B n).card ≤ 2 * n ∧ ∀ s ∈ B n + B n, s ≤ 2 * n := by
    filter_upwards [hB, hpos] with n hBn hn
    have hE : E n ≤ n := by
      have : (E n : ℝ) ≤ n := by linarith [hEle n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact_mod_cast this
    refine ⟨?_, fun s hs => ?_⟩
    · have hsub : B n ⊆ Finset.range (E n + 1) := fun y hy =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((hBn y).mp hy).1)
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    · obtain ⟨y, hy, y', hy', rfl⟩ := Finset.mem_add.mp hs
      have := ((hBn y).mp hy).1
      have := ((hBn y').mp hy').1
      omega
  have hsumcard {n i j : ℕ} (h : (B n).card ≤ 2 * n ∧ ∀ s ∈ B n + B n, s ≤ 2 * n) :
      (F n i + F n j).card ≤ 2 * n + 1 := by
    have hsub : F n i + F n j ⊆ Finset.range (2 * n + 1) := by
      intro s hs
      obtain ⟨y, hy, y', hy', rfl⟩ := Finset.mem_add.mp hs
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h.2 _ (Finset.add_mem_add
        (hFmem.mp hy).1 (hFmem.mp hy').1)))
    simpa using Finset.card_le_card hsub
  have hlinecard {n i : ℕ} : (F n i).card ≤ (B n).card := by
    apply Finset.card_le_card
    intro y hy
    exact (hFmem.mp hy).1
  choose u hu₀ hu₂ hu using fun i => Shared.boundedTendsto U
    (fun n => ((F n i).card : ℝ) / n) 0 2 (by
      filter_upwards [hBcard, hpos] with n h hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hc : ((F n i).card : ℝ) ≤ 2 * n := by exact_mod_cast hlinecard.trans h.1
      exact ⟨by positivity, (div_le_iff₀ hn').mpr hc⟩)
  choose δ hδlo hδhi hδ using fun i => Shared.boundedTendsto U
    (fun n => ((F n z + F n i).card : ℝ) / n - ((F n z).card : ℝ) / n - ((F n i).card : ℝ) / n)
      (-4) 4 (by
      filter_upwards [hBcard, hpos] with n h hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h₁ : ((F n z + F n i).card : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hsumcard h
      have h₂ : ((F n z).card : ℝ) ≤ 2 * n := by exact_mod_cast hlinecard.trans h.1
      have h₃ : ((F n i).card : ℝ) ≤ 2 * n := by exact_mod_cast hlinecard.trans h.1
      have e : ((F n z + F n i).card : ℝ) / n - ((F n z).card : ℝ) / n - ((F n i).card : ℝ) / n
          = (((F n z + F n i).card : ℝ) - (F n z).card - (F n i).card) / n := by ring
      rw [e, le_div_iff₀ hn', div_le_iff₀ hn']
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (F n z + F n i).card,
        Nat.cast_nonneg (α := ℝ) (F n z).card, Nat.cast_nonneg (α := ℝ) (F n i).card])
  have hocc' : ∀ᶠ n in U, ∀ i < q, (F n i).Nonempty := by
    filter_upwards [hmodel] with n ⟨_, _, _, hocc, _⟩ i hi
    obtain ⟨y, hy, hyi⟩ := hocc i hi
    exact ⟨y, hFmem.mpr ⟨hy, hyi⟩⟩
  have hzq : z < q := by omega
  have hδ₀ (i : ℕ) (hi : i < q) : 0 ≤ δ i := by
    have hneg : Tendsto (fun n : ℕ => -(1 / (n : ℝ))) U (𝓝 0) := by simpa using hinv.neg
    refine le_of_tendsto_of_tendsto hneg (hδ i) ?_
    filter_upwards [hocc'] with n hne
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (hne z hzq) (hne i hi)
    have hc : ((F n z).card : ℝ) + (F n i).card ≤ (F n z + F n i).card + 1 := by
      exact_mod_cast (by omega : (F n z).card + (F n i).card ≤ (F n z + F n i).card + 1)
    have e : ((F n z + F n i).card : ℝ) / n - ((F n z).card : ℝ) / n - ((F n i).card : ℝ) / n
        = (((F n z + F n i).card : ℝ) - (F n z).card - (F n i).card) / n := by ring
    rw [e, show -(1 / (n : ℝ)) = (-1) / n by ring]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  -- The lines partition the prefix, so their masses add to `m`.
  have hmass : ∑ i ∈ Finset.range q, u i = m := by
    have hsum := tendsto_finsetSum (Finset.range q) fun i _ => hu i
    refine tendsto_nhds_unique (hsum.congr' ?_) hm
    filter_upwards [hmodel] with n ⟨_, hH, hcov, _⟩
    rw [← Finset.sum_div]
    congr 1
    have hBU : B n = (Finset.range q).biUnion (F n) := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_range, hFmem]
      constructor
      · intro hy
        obtain ⟨i, hi, hyi⟩ := hcov y hy
        exact ⟨i, hi, hy, hyi⟩
      · rintro ⟨i, -, hy, -⟩
        exact hy
    rw [hBU, Finset.card_biUnion]
    · push_cast
      rfl
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro y hyi hyj
      exact hij (hH.injective ((hFmem.mp hyi).2.symm.trans (hFmem.mp hyj).2))
  -- The zero line.
  have hDz : Tendsto (fun n => ((F n z + F n z).card : ℝ) / n) U (𝓝 (2 * u z + δ z)) := by
    have h := (hδ z).add ((hu z).const_mul 2)
    rw [show δ z + 2 * u z = 2 * u z + δ z by ring] at h
    exact h.congr fun n => by ring
  have hEn (n : ℕ) : E n = ⌊(7 / 30 : ℝ) * n⌋₊ := by rw [hEdef]
  have hzl := zeroLevel_defect hP hdiv hexcessP (A := fun n => F n z) (x := x) (K := (K : ℝ))
    (by
      filter_upwards [hB, hx, hmodel, hKx] with n hBn ⟨hx0, hxS, hxmin⟩ ⟨_, _, _, _, hw0, hwx⟩
        ⟨hKxE, _⟩
      have hxE : x n ≤ E n := (Nat.le_mul_of_pos_left _ (by omega)).trans hKxE
      refine ⟨hFmem.mpr ⟨(hBn 0).mpr ⟨Nat.zero_le _, (S n).zero_mem⟩, hw0⟩,
        hFmem.mpr ⟨(hBn _).mpr ⟨hxE, hxS⟩, hwx⟩, hx0, fun y hy => ?_⟩
      obtain ⟨hyE, hyS⟩ := (hBn y).mp (hFmem.mp hy).1
      refine ⟨hyS, hEn n ▸ hyE, ?_⟩
      rcases Nat.eq_zero_or_pos y with h | h
      · exact Or.inl h
      · exact Or.inr (hxmin y hyS h))
    hxa (hu z) hDz hK₂
  -- The monotone path rows.
  have hpathval (steps : List Bool) (hlen : steps.length = 2 * q - 2)
      (hcnt : steps.count true = q - 1) :
      ((cells 0 0 steps).map fun c => u c.1 + u c.2 +
        (if c.1 = z then δ c.2 else if c.2 = z then δ c.1 else 0)).sum ≤ 56 / 459 := by
    have hfalse : steps.count false = q - 1 := by
      have := List.count_false_add_count_true steps
      omega
    have hin (c : ℕ × ℕ) (hc : c ∈ cells 0 0 steps) : c.1 < q ∧ c.2 < q := by
      have := cells_le hc
      omega
    let ℓ : ℕ × ℕ → ℕ → ℝ := fun c n =>
      if c.1 = z then ((F n z + F n c.2).card : ℝ) / n
      else if c.2 = z then ((F n z + F n c.1).card : ℝ) / n
      else ((F n c.1).card : ℝ) / n + ((F n c.2).card : ℝ) / n - 1 / n
    have hℓ (c : ℕ × ℕ) (_ : c ∈ cells 0 0 steps) : Tendsto (ℓ c) U
        (𝓝 (u c.1 + u c.2 + (if c.1 = z then δ c.2 else if c.2 = z then δ c.1 else 0))) := by
      by_cases h₁ : c.1 = z
      · simp only [ℓ, h₁, ite_true]
        have h := ((hδ c.2).add (hu z)).add (hu c.2)
        rw [show δ c.2 + u z + u c.2 = u z + u c.2 + δ c.2 by ring] at h
        exact h.congr fun n => by ring
      · by_cases h₂ : c.2 = z
        · simp only [ℓ, h₁, h₂, ite_true, ite_false]
          have h := ((hδ c.1).add (hu z)).add (hu c.1)
          rw [show δ c.1 + u z + u c.1 = u c.1 + u z + δ c.1 by ring] at h
          exact h.congr fun n => by ring
        · simp only [ℓ, h₁, h₂, ite_false]
          have h := ((hu c.1).add (hu c.2)).sub hinv
          rw [sub_zero, ← add_zero (u c.1 + u c.2)] at h
          exact h
    refine le_trans ?_ hcap
    refine le_of_tendsto_of_tendsto (tendsto_list_sum _ hℓ) hD ?_
    filter_upwards [hmodel, hocc'] with n ⟨hw, hH, _⟩ hne
    have hcell : ∀ c ∈ cells 0 0 steps, ℓ c n ≤ ((F n c.1 + F n c.2).card : ℝ) / n := by
      intro c hc
      by_cases h₁ : c.1 = z
      · simp only [ℓ, h₁, ite_true, le_refl]
      · by_cases h₂ : c.2 = z
        · simp only [ℓ, h₁, h₂, ite_true, ite_false, add_comm (F n z), le_refl]
        · simp only [ℓ, h₁, h₂, ite_false]
          have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (hne c.1 (hin c hc).1)
            (hne c.2 (hin c hc).2)
          have hc' : ((F n c.1).card : ℝ) + (F n c.2).card - 1 ≤ (F n c.1 + F n c.2).card := by
            have : (F n c.1).card + (F n c.2).card ≤ (F n c.1 + F n c.2).card + 1 := by omega
            have : ((F n c.1).card : ℝ) + (F n c.2).card ≤ (F n c.1 + F n c.2).card + 1 := by
              exact_mod_cast this
            linarith
          rw [← add_div, ← sub_div]
          exact div_le_div_of_nonneg_right hc' (Nat.cast_nonneg n)
    calc
      ((cells 0 0 steps).map fun c => ℓ c n).sum
          ≤ ((cells 0 0 steps).map fun c => ((F n c.1 + F n c.2).card : ℝ) / n).sum :=
        List.sum_le_sum hcell
      _ = (((cells 0 0 steps).map fun c => (F n c.1 + F n c.2).card).sum : ℝ) / n :=
        list_sum_div_cast _ _ n
      _ ≤ ((B n + B n).card : ℝ) / n := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        have h₁ := path_card_le_sumsAbove hw hH (F := F n) (fun i y hy => hFmem.mp hy) steps 0 0
        have h₂ := sumsAbove_card_le (B n) (w n) (H n 0 + H n 0)
        exact_mod_cast h₁.trans h₂
  -- The extent rows.
  have hext (i : ℕ) (hi : i < q) (hiz : i ≠ z) :
      (K : ℝ) * u i ≤ (Certificates.Row0Planes.multiplicity q z K i : ℝ) * (u z + δ i) := by
    set v := if z < i then q - i else i + 1 with hv
    have hmul : Certificates.Row0Planes.multiplicity q z K i = ((K + 1) * v + v) / (v + 1) := by
      by_cases h : z < i
      · have hb : Nat.blt z i = true := Nat.blt_eq.mpr h
        simp only [Certificates.Row0Planes.multiplicity, hb, Bool.cond_true, hv, h, ite_true]
      · have hb : Nat.blt z i = false := by
          cases hb : Nat.blt z i
          · rfl
          · exact absurd (Nat.blt_eq.mp hb) h
        simp only [Certificates.Row0Planes.multiplicity, hb, Bool.cond_false, hv, h, ite_false]
    have hfin : ∀ᶠ n in U, K * (F n i).card ≤
        Certificates.Row0Planes.multiplicity q z K i * ((F n z + F n i).card - (F n i).card) := by
      filter_upwards [hB, hx, hmodel, hKx] with n hBn ⟨hx0, hxS, _⟩ ⟨hw, hH, hcov, _, hw0, hwx⟩
        ⟨hKxE, hEK⟩
      have h0B : 0 ∈ B n := (hBn 0).mpr ⟨Nat.zero_le _, (S n).zero_mem⟩
      have hclosed : ∀ s ∈ B n, ∀ t ∈ B n, s + t ≤ E n → s + t ∈ B n := fun s hs t ht hst =>
        (hBn _).mpr ⟨hst, (S n).add_mem ((hBn s).mp hs).2 ((hBn t).mp ht).2⟩
      have hA : ∀ y ∈ F n i, E n < (v + 1) * y ∧ y ≤ E n := by
        intro y hy
        obtain ⟨hyB, hyH⟩ := hFmem.mp hy
        refine ⟨?_, ((hBn y).mp hyB).1⟩
        by_contra hle
        push Not at hle
        by_cases h : z < i
        · have hup : w n 0 < w n y := by rw [hw0, hyH]; exact hH h
          have hcount := lines_above_of_le hw h0B hclosed hyB hup hle
          have hsub : ((B n).image (w n)).filter (w n y ≤ ·) ⊆
              (Finset.Ico i q).image (H n) := by
            intro r hr
            obtain ⟨hr, hyr⟩ := Finset.mem_filter.mp hr
            obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hr
            obtain ⟨j, hj, hjH⟩ := hcov y' hy'
            rw [hyH, hjH] at hyr
            exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hH.le_iff_le.mp hyr, hj⟩, hjH.symm⟩
          have := (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [Nat.card_Ico] at this
          simp only [hv, h, ite_true] at hcount
          omega
        · have hiz' : i < z := by omega
          have hup : -w n 0 < -w n y := by rw [hw0, hyH]; exact neg_lt_neg (hH hiz')
          have hcount := lines_above_of_le hw.neg h0B hclosed hyB hup hle
          have hsub : ((B n).image fun y => -w n y).filter (-w n y ≤ ·) ⊆
              (Finset.range (i + 1)).image fun j => -H n j := by
            intro r hr
            obtain ⟨hr, hyr⟩ := Finset.mem_filter.mp hr
            obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hr
            obtain ⟨j, hj, hjH⟩ := hcov y' hy'
            rw [hyH, hjH, neg_le_neg_iff] at hyr
            exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr
              (Nat.lt_succ_of_le (hH.le_iff_le.mp hyr)), by rw [hjH]⟩
          have := (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [Finset.card_range] at this
          simp only [hv, h, ite_false] at hcount
          omega
      have hZ : ∀ j ≤ K, j * x n ∈ F n z := by
        intro j hj
        have hchain : ∀ j' ≤ j, j' * x n ∈ B n := fun j' hj' =>
          (hBn _).mpr ⟨(Nat.mul_le_mul_right _ (hj'.trans hj)).trans hKxE,
            by simpa [smul_eq_mul] using (S n).nsmul_mem hxS j'⟩
        refine hFmem.mpr ⟨hchain j le_rfl, ?_⟩
        rw [freiman_multiple hw hchain, hwx, hw0, sub_self, mul_zero, add_zero]
      rw [hmul]
      exact extent_card hx0 hA hEK hZ
    have hHpos : (0 : ℝ) < Certificates.Row0Planes.multiplicity q z K i := by
      rw [hmul]
      have hv1 : 1 ≤ v := by rw [hv]; split_ifs <;> omega
      have : 1 ≤ ((K + 1) * v + v) / (v + 1) := by
        rw [Nat.le_div_iff_mul_le (Nat.succ_pos v)]
        nlinarith
      exact_mod_cast this
    have hlim : Tendsto (fun n => ((F n z + F n i).card : ℝ) / n - ((F n i).card : ℝ) / n) U
        (𝓝 (u z + δ i)) := by
      have h := (hδ i).add (hu z)
      rw [add_comm] at h
      exact h.congr fun n => by ring
    refine le_of_tendsto_of_tendsto ((hu i).const_mul (K : ℝ))
      (hlim.const_mul (Certificates.Row0Planes.multiplicity q z K i : ℝ)) ?_
    filter_upwards [hfin, hocc'] with n h hne
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (hne z hzq) (hne i hi)
    have hz1 : 1 ≤ (F n z).card := Finset.card_pos.mpr (hne z hzq)
    have hle : (F n i).card ≤ (F n z + F n i).card := by omega
    have hc : ((K * (F n i).card : ℕ) : ℝ) ≤
        ((Certificates.Row0Planes.multiplicity q z K i *
          ((F n z + F n i).card - (F n i).card) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [hle] at hc
    rw [← mul_div_assoc, ← sub_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)
  -- The variables of the planar system and its rows.
  have hq₀ : 0 < q := by omega
  let X : ℝ → ℕ → ℝ := fun g j => if j < q then u j else if j < 2 * q then δ (j - q) else g
  have hXu (g : ℝ) {j : ℕ} (hj : j < q) : X g j = u j := by simp [X, hj]
  have hXδ (g : ℝ) {i : ℕ} (hi : i < q) : X g (q + i) = δ i := by
    simp [X, show ¬q + i < q by omega, show q + i < 2 * q by omega]
  have hXg (g : ℝ) : X g (2 * q) = g := by simp [X, show ¬2 * q < q by omega]
  have hRows (g : ℝ) (d : ℕ) (hlarge : d = 0 → u z ≤ δ z) (hvac : d ≠ 0 → g ≤ δ z)
      (hhost : d ≠ 0 → u z + g ≤ 7 / (30 * d)) (hgrowth : d = 32 → u z ≤ K * g)
      (hscale : d ≠ 0 → d ≠ 32 → 7 / (30 * ((K + 1) * d)) ≤ g)
      (hceil : d ≠ 0 → d ≠ 32 → ((rayCeiling d).val : ℝ) / (2 * d) ≤ g) :
      RowsHold q z K d (X g) := by
    have h56 : ((⟨56, 458⟩ : Certificates.NQ).val : ℝ) = 56 / 459 := by
      norm_num [Certificates.NQ.val, Certificates.NQ.den]
    have hofNat (k : ℕ) : ((Certificates.NQ.ofNat k).val : ℝ) = k := by
      rw [Certificates.NQ.val_ofNat]
      push_cast
      rfl
    have hofFrac (a b : ℕ) (hb : 0 < b) : ((Certificates.NQ.ofFrac a b).val : ℝ) = a / b := by
      rw [Certificates.NQ.val_ofFrac a hb]
      push_cast
      rfl
    have hform (ts : List (ℕ × Certificates.NQ)) (t : ℕ × Certificates.NQ) (y : ℕ → ℝ) :
        form (t :: ts) y = (t.2.val : ℝ) * y t.1 + form ts y := by
      simp [form]
    have hnil (y : ℕ → ℝ) : form [] y = 0 := by simp [form]
    have hbf {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := fun e => by
      subst e
      have := Nat.beq_refl a
      rw [h] at this
      exact Bool.false_ne_true this
    intro sp hok
    cases sp with
    | path bs =>
      simp only [Spec.ok, Bool.and_eq_true, Nat.beq_eq] at hok
      simp only [Spec.row, LinRow.Holds, form_flatMap, form_cellTerms, h56, hofNat,
        Nat.cast_zero, hnil, sub_zero]
      have hfalse : bs.count false = q - 1 := by
        have := List.count_false_add_count_true bs
        omega
      refine le_of_eq_of_le (congrArg List.sum (List.map_congr_left fun c hc => ?_))
        (hpathval bs hok.1 hok.2)
      have := cells_le hc
      simp only [zero_add] at this
      have h₁ : c.1 < q := by omega
      have h₂ : c.2 < q := by omega
      rw [hXu g h₁, hXu g h₂]
      split_ifs <;> simp [hXδ g h₁, hXδ g h₂]
    | extent i =>
      simp [Spec.ok] at hok
      have hm := multiplicity_pos (z := z) (k := K) hok.1
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, hofFrac K _ hm, Nat.cast_one,
        Nat.cast_zero, one_mul, add_zero, sub_self]
      rw [hXu g hok.1, hXu g hzq, hXδ g hok.1]
      have hmR : (0 : ℝ) < multiplicity q z K i := by exact_mod_cast hm
      have := hext i hok.1 (hbf hok.2)
      rw [div_mul_eq_mul_div, sub_nonpos, div_le_iff₀ hmR]
      linarith
    | large =>
      simp [Spec.ok] at hok
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, Nat.cast_one, Nat.cast_zero, one_mul,
        add_zero, sub_self]
      rw [hXu g hzq, hXδ g hzq]
      linarith [hlarge hok]
    | vacancy =>
      simp [Spec.ok] at hok
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, Nat.cast_one, Nat.cast_zero, one_mul,
        add_zero, sub_self]
      rw [hXg, hXδ g hzq]
      linarith [hvac (hbf hok)]
    | host =>
      simp [Spec.ok] at hok
      have hd0 := hbf hok
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, Nat.cast_one, Nat.cast_zero, one_mul,
        add_zero, sub_zero, hofFrac 7 (30 * d) (by omega)]
      rw [hXu g hzq, hXg]
      push_cast
      linarith [hhost hd0]
    | growth =>
      simp [Spec.ok] at hok
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, Nat.cast_one, Nat.cast_zero, one_mul,
        add_zero, sub_self]
      rw [hXu g hzq, hXg]
      linarith [hgrowth hok]
    | scale =>
      simp [Spec.ok] at hok
      have hd0 := hbf hok.1
      have hpos : 0 < 30 * ((K + 1) * d) := by positivity
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, Nat.cast_one, Nat.cast_zero, one_mul,
        add_zero, zero_sub, hofFrac 7 _ hpos]
      rw [hXg]
      push_cast
      linarith [hscale hd0 (hbf hok.2)]
    | ceiling =>
      simp [Spec.ok] at hok
      simp only [Spec.row, LinRow.Holds, hform, hnil, hofNat, Nat.cast_one, Nat.cast_zero, one_mul,
        add_zero, zero_sub, Certificates.NQ.val_divNat]
      rw [hXg]
      push_cast
      linarith [hceil (hbf hok.1) (hbf hok.2)]
  -- The kernel-checked duals bound the mass by `1/30`.
  have hfinal (g : ℝ) (d : ℕ) (hg : 0 ≤ g) (hd : d ∈ steps) (htwo : q = 2 → d ≠ 0)
      (hrows : RowsHold q z K d (X g)) : False := by
    have hnonneg : ∀ j < 2 * q + 1, 0 ≤ X g j := by
      intro j hj
      by_cases h₁ : j < q
      · rw [hXu g h₁]
        exact hu₀ j
      · by_cases h₂ : j < 2 * q
        · have h := hXδ g (show j - q < q by omega)
          rw [show q + (j - q) = j by omega] at h
          rw [h]
          exact hδ₀ _ (by omega)
        · rw [show j = 2 * q by omega, hXg]
          exact hg
    have h := planes_bound hq₂ hq₅ hz hd htwo hK₅ hK₂₁ hnonneg hrows
    rw [Finset.sum_congr rfl fun j hj => hXu g (Finset.mem_range.mp hj), hmass] at h
    linarith
  rcases hzl with ⟨hlarge, hL⟩ | ⟨g, hg₀, hgD, ⟨d, hd, hhost, hscale, hceil⟩ | ⟨hhost, hgrowth⟩⟩
  · by_cases hq2 : q = 2
    · subst hq2
      obtain rfl : z = 0 := by omega
      refine two_lines_large hP hdiv hexcessP (A := fun n => F n 0) (V := fun n => F n 1) (x := x)
        (by rw [hEdef] at hB; exact hB) hm hexcess hD hcap hK₅ ?_ hlarge
      filter_upwards [hB, hx, hmodel, hKx, hocc'] with n hBn ⟨hx0, hxS, _⟩
        ⟨hw, hH, hcov, _, hw0, hwx⟩ ⟨hKxE, _⟩ hne
      have h0B : 0 ∈ B n := (hBn 0).mpr ⟨Nat.zero_le _, (S n).zero_mem⟩
      have hclosed : ∀ s ∈ B n, ∀ t ∈ B n, s + t ≤ E n → s + t ∈ B n := fun s hs t ht hst =>
        (hBn _).mpr ⟨hst, (S n).add_mem ((hBn s).mp hs).2 ((hBn t).mp ht).2⟩
      have hxB : x n ∈ B n :=
        (hBn _).mpr ⟨(Nat.le_mul_of_pos_left _ (by omega)).trans hKxE, hxS⟩
      rw [← hEn n]
      refine ⟨?_, ?_, ?_, hx0, hxS, fun j hj => ?_, hne 1 (by norm_num),
        fun y hy => ⟨?_, fun hyx => ?_⟩⟩
      · rw [Finset.disjoint_left]
        intro y hy₀ hy₁
        exact absurd (hH.injective ((hFmem.mp hy₀).2.symm.trans (hFmem.mp hy₁).2)) (by norm_num)
      · ext y
        simp only [Finset.mem_union, hFmem]
        constructor
        · rintro (⟨hy, -⟩ | ⟨hy, -⟩) <;> exact hy
        · intro hy
          obtain ⟨i, hi, hyi⟩ := hcov y hy
          interval_cases i
          · exact Or.inl ⟨hy, hyi⟩
          · exact Or.inr ⟨hy, hyi⟩
      · show (F n 0 + F n 0).card + (F n 0 + F n 1).card + (F n 1 + F n 1).card ≤ (B n + B n).card
        have h₁ := path_card_le_sumsAbove hw hH (F := F n) (fun i y hy => hFmem.mp hy)
          [true, false] 0 0
        have h₂ := sumsAbove_card_le (B n) (w n) (H n 0 + H n 0)
        have hc : (F n 1 + F n 0).card = (F n 0 + F n 1).card := by rw [add_comm]
        simp [Certificates.Row0Planes.cells] at h₁
        omega
      · have hchain : ∀ j' ≤ j, j' * x n ∈ B n := fun j' hj' =>
          (hBn _).mpr ⟨(Nat.mul_le_mul_right _ (hj'.trans hj)).trans hKxE,
            by simpa [smul_eq_mul] using (S n).nsmul_mem hxS j'⟩
        refine hFmem.mpr ⟨hchain j le_rfl, ?_⟩
        rw [freiman_multiple hw hchain, hwx, hw0, sub_self, mul_zero, add_zero]
      · obtain ⟨hyB, hyH⟩ := hFmem.mp hy
        by_contra hle
        push Not at hle
        have hup : w n 0 < w n y := by rw [hw0, hyH]; exact hH (by norm_num)
        have hcount := lines_above_of_le (v := 1) hw h0B hclosed hyB hup (by omega)
        have hsub : ((B n).image (w n)).filter (w n y ≤ ·) ⊆ {H n 1} := by
          intro r hr
          obtain ⟨hr, hyr⟩ := Finset.mem_filter.mp hr
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨j, hj, hjH⟩ := hcov y' hy'
          rw [hyH, hjH] at hyr
          rw [hjH, Finset.mem_singleton]
          interval_cases j
          · exact absurd (hH.le_iff_le.mp hyr) (by norm_num)
          · rfl
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        omega
      · obtain ⟨hyB, hyH⟩ := hFmem.mp hy
        refine hFmem.mpr ⟨hclosed _ hyB _ hxB hyx, ?_⟩
        have := hw (hclosed _ hyB _ hxB hyx) h0B hyB hxB (add_zero _)
        rw [hwx, hw0, hyH] at this
        linarith
    · exact hfinal 0 0 le_rfl (by decide) (fun h => absurd h hq2) (hRows 0 0
        (fun _ => by linarith) (fun h => absurd rfl h) (fun h => absurd rfl h)
        (fun h => absurd h (by norm_num)) (fun h => absurd rfl h) (fun h => absurd rfl h))
  · have key : ∀ d ∈ ({8, 9, 16, 17, 18, 19, 23, 24, 25, 27, 29, 31} : Finset ℕ),
        d ∈ steps ∧ d ≠ 0 ∧ d ≠ 32 := by decide
    obtain ⟨hds, hd0, hd32⟩ := key d hd
    exact hfinal g d hg₀ hds (fun _ => hd0) (hRows g d (fun h => absurd h hd0)
      (fun _ => by linarith) (fun _ => hhost) (fun h => absurd h hd32) (fun _ _ => hscale)
      (fun _ _ => hceil))
  · exact hfinal g 32 hg₀ (by decide) (fun _ => by norm_num) (hRows g 32
      (fun h => absurd h (by norm_num)) (fun _ => by linarith) (fun _ => by push_cast; exact hhost)
      (fun _ => hgrowth) (fun _ h => absurd rfl h) (fun _ h => absurd rfl h))

end Erdos361.Row0
