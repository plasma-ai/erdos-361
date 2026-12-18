module

public import Erdos361.UpperBound.General.LeastWindows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # The pure triple with a defect

`Shared.pureTriple` bounds `Z_Y(t)` by `Y/3` when `Y ≤ 6 c` for `c = 1 - 4 t + 3 Y`. Without
that gate the same argument gives `Z_Y(t) ≤ Y/3 + (Y - 6 c)₊/168`. If the triple `(t, t, t)`
exceeds `Y` by `Δ > 0`, the saturated triple gives an order `e ≥ 8` and one support of rank
`(e + 1)/3`, so two nonzero labels. Purity puts every nonzero label above `1 - 3 t + 2 Y + e Δ`,
so each of the six nonzero fibers of the three windows misses at least `min(Y, c + e Δ)/e`. The
total vacancy is `Y/e - Δ`, so `7 e Δ ≤ Y - 6 c` and `56 Δ ≤ Y - 6 c`. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

/-- **The defective pure triple.** On multiples of `420`, an actual period of scale `Y` and a
cutoff `t` with `Y ≤ t` and `3 t ≤ 1 + Y` give `Z_Y(t) ≤ Y/3 + (Y - 6 c)₊/168` for
`c = 1 - 4 t + 3 Y`. -/
theorem defectivePureTriple {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {y : ℕ → ℕ} {Y t : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hy : IsActualPeriod U S y Y) (hYt : Y ≤ t) (h3t : 3 * t ≤ 1 + Y) :
    windowMass P Y t ≤ Y / 3 + max 0 (Y - 6 * (1 - 4 * t + 3 * Y)) / 168 := by
  have hl := hP.le_atTop
  have hY := hy.pos
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, 3 * windowMass P Y t - Y = Δ := ⟨_, rfl⟩
  have hmax := le_max_left 0 (Y - 6 * (1 - 4 * t + 3 * Y))
  have hΔ0 : 0 < Δ := by linarith
  have hsum3 : ∑ _i : Fin 3, t = 3 * t := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have h1n : Tendsto (fun n : ℕ => 1 / (n : ℝ)) U (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  -- Equal integer cutoffs within the budget.
  obtain ⟨T, hTle, hTlim, hbudget, hnestT, -⟩ := inwardTrim U S P y Y (fun n => n) 1 3
    (fun _ => t) hP.toIsProfile hy hone (by linarith) (fun _ => by linarith)
    (by rw [hsum3]; linarith)
  have hTeq (i : Fin 3) (n : ℕ) : T i n = T 0 n :=
    le_antisymm (hnestT i 0 le_rfl n) (hnestT 0 i le_rfl n)
  obtain ⟨e, b, A, θ, he0, -, hθ, hev, ⟨-, he8⟩, ⟨hA0, hAcard, -, hnestA⟩, ⟨hholes, -⟩, -,
      hpure⟩ := saturatedTriple U S P a y Y Δ (fun _ => t) T hP h420 hy hTlim hbudget
    (fun i j hij => Eventually.of_forall (hnestT i j hij))
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      linarith) hΔ0
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  have he8' : (8 : ℝ) ≤ e := by exact_mod_cast he8
  -- The supports coincide and have at least two nonzero labels.
  have hA (i : Fin 3) : A i = A 0 := (hnestA i 0 le_rfl).antisymm (hnestA 0 i le_rfl)
  have hcard3 : 3 * (A 0).card = e + 1 := by
    rw [Fin.sum_univ_three, hA 1, hA 2] at hAcard
    omega
  have h2 : 1 < ((A 0).erase 0).card := by
    rw [Finset.card_erase_of_mem (hA0 0)]
    omega
  obtain ⟨α₁, hα₁, α₂, hα₂, hne⟩ := Finset.one_lt_card.mp h2
  obtain ⟨hα₁0, hα₁A⟩ := Finset.mem_erase.mp hα₁
  obtain ⟨hα₂0, hα₂A⟩ := Finset.mem_erase.mp hα₂
  -- Each nonzero label lies above the purity height, so it has many holes.
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ → ℝ, (fun n => (1 - 3 * t + 2 * Y + e * Δ) * n - θ n) = L :=
    ⟨_, rfl⟩
  have hholes6 : ∀ᶠ n : ℕ in (U : Filter ℕ),
      6 * (min ((y n / e : ℕ) : ℝ) ((L n - T 0 n + y n) / e - 1) - 1) ≤
        ∑ i, ∑ α ∈ A i, (windowHoles (S n) (y n) e (T i n) α : ℝ) := by
    filter_upwards [hev, hpure] with n hevn hpn
    have hT0n : T 0 n ≤ n := by
      have h₁ := hTle 0 n
      have h₂ : t * n ≤ n := by
        have : t ≤ 1 := by linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact_mod_cast h₁.trans h₂
    have hbound (α : ZMod e) (hα : α ≠ 0) :
        min ((y n / e : ℕ) : ℝ) ((L n - T 0 n + y n) / e - 1) - 1 ≤
          (windowHoles (S n) (y n) e (T 0 n) α : ℝ) := by
      refine le_windowHoles he0 hevn.1 fun z hzS hzT hzα => Or.inr ?_
      have := hpn z hzS (hzT.trans hT0n) (by rw [hzα]; exact hα)
      rw [hsum3] at this
      rw [← hLdef]
      linarith
    have hpair : (windowHoles (S n) (y n) e (T 0 n) α₁ : ℝ) +
        windowHoles (S n) (y n) e (T 0 n) α₂ ≤
          ∑ α ∈ A 0, (windowHoles (S n) (y n) e (T 0 n) α : ℝ) := by
      rw [← Finset.sum_pair (f := fun α => (windowHoles (S n) (y n) e (T 0 n) α : ℝ)) hne]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
        fun _ _ _ => Nat.cast_nonneg _
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hα₁A
      · rw [Finset.mem_singleton.mp hx]
        exact hα₂A
    rw [Fin.sum_univ_three, hA 1, hA 2, hTeq 1, hTeq 2]
    linarith [hbound α₁ hα₁0, hbound α₂ hα₂0]
  -- Normalize and pass to the limit.
  have hφlim : Tendsto (fun n => ((y n / e : ℕ) : ℝ) / n) U (𝓝 (Y / e)) := by
    refine (hy.tendsto.div_const (e : ℝ)).congr' ?_
    filter_upwards [hev] with n hevn
    rw [Nat.cast_div hevn.1 he'.ne']
    ring
  have hBlim : Tendsto (fun n => ((L n - T 0 n + y n) / e - 1) / n) U
      (𝓝 (((1 - 3 * t + 2 * Y + e * Δ) - 0 - t + Y) / e - 0)) := by
    refine (((((tendsto_const_nhds.sub hθ).sub (hTlim 0)).add hy.tendsto).div_const
      (e : ℝ)).sub h1n).congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [← hLdef]
    field_simp
  have hlim := le_of_tendsto_of_tendsto (((hφlim.min hBlim).sub h1n).const_mul 6) hholes (by
    filter_upwards [hholes6, hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [min_div_div_right hn'.le, ← sub_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hn hn'.le)
  rw [sub_zero, sub_zero, sub_zero, min_div_div_right he'.le] at hlim
  have key := mul_le_mul_of_nonneg_left hlim he'.le
  rw [show (e : ℝ) * (6 * (min Y (1 - 3 * t + 2 * Y + e * Δ - t + Y) / e)) =
      6 * min Y (1 - 3 * t + 2 * Y + e * Δ - t + Y) by field_simp,
    show (e : ℝ) * (Y / e - Δ) = Y - e * Δ by field_simp] at key
  have heΔ : 0 < (e : ℝ) * Δ := by positivity
  -- The arm with minimum `Y` is empty, and the other gives `56 Δ ≤ 7 e Δ ≤ Y - 6 c`.
  have h56 := mul_le_mul_of_nonneg_right he8' hΔ0.le
  have hmax' := le_max_right 0 (Y - 6 * (1 - 4 * t + 3 * Y))
  rcases min_cases Y (1 - 3 * t + 2 * Y + e * Δ - t + Y) with ⟨hmin, -⟩ | ⟨hmin, -⟩ <;>
    rw [hmin] at key <;> linarith

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The defective pure triple at the second least window.** With `c = 1 - 4 s + 7 a`, the
defective pure triple bounds `z₁` by `a/3 + (a - 6 c)₊/168` when `2 a ≤ s` and
`3 (s - a) ≤ 1 + a`. -/
theorem leastWindow_one_le_of_defectivePureTriple (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a) {s : ℝ} (h2a : 2 * a ≤ s)
    (hbudget : 3 * (s - a) ≤ 1 + a) :
    leastWindow P s a 1 ≤ a / 3 + max 0 (a - 6 * (1 - 4 * s + 7 * a)) / 168 := by
  have h := defectivePureTriple (t := s - a) hP h420 (leastPositive_actualPeriod hP ha)
    (by linarith) hbudget
  rw [show 1 - 4 * (s - a) + 3 * a = 1 - 4 * s + 7 * a by ring] at h
  simpa [leastWindow, leastWindowTop] using h

end Erdos361
