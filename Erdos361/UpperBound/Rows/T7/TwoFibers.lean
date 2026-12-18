module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.T7.FourfoldFill
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two-fiber filling of a saturated top triple

Suppose the triple
`(t, t, t)` at a period `y` of scale `Y`, within the budget `3 t ≤ 1 + Y`, is saturated: its
window mass exceeds `Y/3`. Then every member through `T n ~ t n` has a label in a support `A`
of an order `e`, with `3 |A| = e + 1`, and the fibers of `A` in the window `(T - y, T]` miss
about `(Y/e - δ) n / 3` of their `y/e` positions in all.

Any two of these fibers then miss fewer than `y/e` positions together, so their pair sums, with
the period `y` added as needed, fill the label of the pair at every height above
`(2 t - 4 Y/3) n` (`mem_of_twoFibers`). Since `2 A` is aperiodic, Kneser's theorem makes every
label outside `A` the target's label minus a pair of labels of `A` (`exists_two_of_not_mem`).
So a member up to `(1 - 2 t + 4 Y/3) n` with a label outside `A` would leave the target filled:
every member up to there has a label in `A`, and the physical fourfold filling applies to that
longer prefix (`topTriple_le_of_cover`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.T7

open Shared
open OpenMathAgents (sumFinset)

/-- **Run of two fibers modulo the period.** Two subsets of `[0, φ)` that miss `D < φ` values
in all reach every integer `D + r` with `r < φ`, possibly after one period `φ`. Below `φ` the
pairs summing to `D + r` outnumber the holes. From `φ` on, the pairs summing to `D + r` and to
`D + r - φ` number `φ` together, and each hole spoils at most one of them. -/
theorem run_two_mod {G₀ G₁ : Finset ℕ} {φ r : ℕ} (h₀ : G₀ ⊆ Finset.range φ)
    (h₁ : G₁ ⊆ Finset.range φ) (hD : φ - G₀.card + (φ - G₁.card) < φ) (hr : r < φ) :
    ∃ i ∈ G₀, ∃ j ∈ G₁, i + j = φ - G₀.card + (φ - G₁.card) + r ∨
      i + j + φ = φ - G₀.card + (φ - G₁.card) + r := by
  classical
  set D := φ - G₀.card + (φ - G₁.card) with hDdef
  by_cases hg : D + r < φ
  · obtain ⟨i, hi, j, hj, hij⟩ := exists_add_eq_of_holes (g := D + r) h₀ h₁ hD hD (by omega)
      (by omega)
    exact ⟨i, hi, j, hj, Or.inl hij⟩
  -- Pair each `i < φ` with the partner `f i` that brings it to `D + r` or `D + r - φ`.
  set g := D + r
  let f : ℕ → ℕ := fun i => if i ≤ g - φ then g - φ - i else g - i
  have hf (i : ℕ) (hi : i < φ) : f i < φ ∧ (i + f i = g ∨ i + f i + φ = g) := by
    simp only [f]
    split_ifs with h
    · exact ⟨by omega, Or.inr (by omega)⟩
    · exact ⟨by omega, Or.inl (by omega)⟩
  have h₀c : (Finset.range φ \ G₀).card = φ - G₀.card := by
    rw [Finset.card_sdiff_of_subset h₀, Finset.card_range]
  have h₁c : (Finset.range φ \ G₁).card = φ - G₁.card := by
    rw [Finset.card_sdiff_of_subset h₁, Finset.card_range]
  have hbad₀ : ((Finset.range φ).filter (· ∉ G₀)).card ≤ φ - G₀.card := by
    rw [← h₀c]
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter] at hi
    exact Finset.mem_sdiff.mpr hi
  have hbad₁ : ((Finset.range φ).filter (fun i => f i ∉ G₁)).card ≤ φ - G₁.card := by
    rw [← h₁c]
    refine Finset.card_le_card_of_injOn f (fun i hi => ?_) (fun i hi i' hi' hii' => ?_)
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (hf i hi.1).1, hi.2⟩
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hi'
      simp only [f] at hii'
      split_ifs at hii' <;> omega
  obtain ⟨i, hiI, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (Finset.range φ).filter (· ∉ G₀) ∪ (Finset.range φ).filter (fun i => f i ∉ G₁))
    (t := Finset.range φ) (by
      have := Finset.card_union_le ((Finset.range φ).filter (· ∉ G₀))
        ((Finset.range φ).filter (fun i => f i ∉ G₁))
      rw [Finset.card_range]
      omega)
  simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and, not_not] at hi
  exact ⟨i, hi.1 hiI, f i, hi.2 hiI, (hf i (Finset.mem_range.mp hiI)).2⟩

/-- **Two fibers fill a tail.** Let `e ∣ y` with `y ∈ S`, and let two labels `α₀, α₁` miss
`d₀ + d₁ < y / e` of their positions in the window `(T - y, T]`. Then every `z ≡ α₀ + α₁`
modulo `e` with `z ≥ 2 (T - y + e) + e (d₀ + d₁)` is in `S`. -/
theorem mem_of_twoFibers {S : AddSubmonoid ℕ} {y e T : ℕ} {α₀ α₁ : ZMod e} (hy : y ∈ S)
    (he : 0 < e) (hey : e ∣ y)
    (hholes : windowHoles S y e T α₀ + windowHoles S y e T α₁ < y / e) {z : ℕ}
    (hz : (z : ZMod e) = α₀ + α₁)
    (hzT : 2 * ((T : ℤ) - y + e) +
      e * ((windowHoles S y e T α₀ + windowHoles S y e T α₁ : ℕ) : ℤ) ≤ z) : z ∈ S := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ, y / e = φ := ⟨_, rfl⟩
  have hyφ : e * φ = y := hφ ▸ Nat.mul_div_cancel' hey
  obtain ⟨w₀, hw₀⟩ := exists_windowStart he T y α₀
  obtain ⟨w₁, hw₁⟩ := exists_windowStart he T y α₁
  -- The offsets of the members of each fiber.
  let G (w : ℤ) : Finset ℕ :=
    (Finset.range φ).filter (fun g : ℕ => ∃ m ∈ S, (m : ℤ) = w + e * g)
  have hGsub (w : ℤ) : G w ⊆ Finset.range φ := Finset.filter_subset _ _
  have hGholes {α : ZMod e} {w : ℤ}
      (hw : ((w : ℤ) : ZMod e) = α ∧ (T : ℤ) - y < w ∧ w ≤ (T : ℤ) - y + e) :
      φ - (G w).card ≤ windowHoles S y e T α := by
    have := card_windowFiber_le (S := S) (T := T) (G := G w) he hey hw
      fun g hg hm => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hφ ▸ hg), hm⟩
    unfold windowHoles
    omega
  have hmem {w : ℤ} {g : ℕ} (hg : g ∈ G w) : ∃ m ∈ S, (m : ℤ) = w + e * g :=
    (Finset.mem_filter.mp hg).2
  have hd₀ := hGholes hw₀
  have hd₁ := hGholes hw₁
  rw [hφ] at hholes
  have hφ0 : 0 < φ := by omega
  have hdvd : (e : ℤ) ∣ (z : ℤ) - (w₀ + w₁) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, hz, Int.cast_add, hw₀.1,
      hw₁.1]
  refine mem_of_run hy hyφ hφ0 he (W := w₀ + w₁) (D := φ - (G w₀).card + (φ - (G w₁).card))
    (fun r hr => ?_) hdvd ?_
  · obtain ⟨i, hi, j, hj, hij⟩ := run_two_mod (hGsub w₀) (hGsub w₁) (by omega) hr
    obtain ⟨m₀, hm₀S, hm₀⟩ := hmem hi
    obtain ⟨m₁, hm₁S, hm₁⟩ := hmem hj
    rcases hij with hij | hij
    · refine ⟨m₀ + m₁, S.add_mem hm₀S hm₁S, ?_⟩
      have hij' : (i : ℤ) + j = ((φ - (G w₀).card + (φ - (G w₁).card) + r : ℕ) : ℤ) := by
        exact_mod_cast hij
      push_cast at hij' ⊢
      linear_combination hm₀ + hm₁ + e * hij'
    · -- One period `y = e φ` completes the sum.
      refine ⟨m₀ + m₁ + y, S.add_mem (S.add_mem hm₀S hm₁S) hy, ?_⟩
      have hij' : (i : ℤ) + j + φ = ((φ - (G w₀).card + (φ - (G w₁).card) + r : ℕ) : ℤ) := by
        exact_mod_cast hij
      have hyφ' : (e : ℤ) * φ = y := by exact_mod_cast hyφ
      push_cast at hij' ⊢
      linear_combination hm₀ + hm₁ - hyφ' + e * hij'
  · have hD : ((φ - (G w₀).card + (φ - (G w₁).card) : ℕ) : ℤ) ≤
        ((windowHoles S y e T α₀ + windowHoles S y e T α₁ : ℕ) : ℤ) := by
      exact_mod_cast (by omega : φ - (G w₀).card + (φ - (G w₁).card) ≤
        windowHoles S y e T α₀ + windowHoles S y e T α₁)
    have he' : (0 : ℤ) ≤ e := by positivity
    have := mul_le_mul_of_nonneg_left hD he'
    linarith [hw₀.2.2, hw₁.2.2]

/-- **Labels outside a third.** If `3 A` is all of `ℤ/e` but `b`, and `3 |A| = e + 1`, then every
label outside `A` is `b` minus a sum of two labels of `A`. A period of `2 A` would be a period of
`3 A`, so `2 A` is aperiodic, and Kneser's theorem gives `|2 A| ≥ 2 |A| - 1 = e - |A|`. Since
`b - 2 A` avoids `A`, it is the whole complement of `A`. -/
theorem exists_two_of_not_mem {e : ℕ} [NeZero e] {A : Finset (ZMod e)} {b : ZMod e}
    (h3 : ∀ x, x ∈ sumFinset (fun _ : Fin 3 => A) ↔ x ≠ b) (hcard : 3 * A.card = e + 1)
    {c : ZMod e} (hc : c ∉ A) : ∃ α₀ ∈ A, ∃ α₁ ∈ A, c + (α₀ + α₁) = b := by
  classical
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have h32 : sumFinset (fun _ : Fin 3 => A) = sumFinset (fun _ : Fin 2 => A) + A := rfl
  -- `3 A` misses one point, so it is aperiodic, and so is `2 A`.
  have hap3 : Aperiodic (sumFinset (fun _ : Fin 3 => A)) := by
    intro g hg
    by_contra hg0
    have hmem : b - g ∈ sumFinset (fun _ : Fin 3 => A) :=
      (h3 _).mpr fun h => hg0 (by linear_combination -h)
    have hb := Finset.vadd_mem_vadd_finset (a := g) hmem
    rw [hg, vadd_eq_add, add_sub_cancel] at hb
    exact (h3 b).mp hb rfl
  rw [h32] at hap3
  have hkn := sum_card_le_of_aperiodic (k := 2) (by norm_num) (fun _ => A) (fun _ => hA)
    (Aperiodic.of_add hap3)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hkn
  -- The reflection `b - 2 A` avoids `A`.
  set R := (sumFinset (fun _ : Fin 2 => A)).image (fun x => b - x)
  have hRcard : R.card = (sumFinset (fun _ : Fin 2 => A)).card :=
    Finset.card_image_of_injective _ sub_right_injective
  have hdisj : Disjoint R A := by
    rw [Finset.disjoint_left]
    intro w hwR hwA
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hwR
    have hsum := Finset.add_mem_add hx hwA
    rw [add_sub_cancel, ← h32] at hsum
    exact (h3 b).mp hsum rfl
  have hunion : (R ∪ A).card = e := by
    have hle : (R ∪ A).card ≤ e := by simpa [ZMod.card] using Finset.card_le_univ (R ∪ A)
    rw [Finset.card_union_of_disjoint hdisj] at hle ⊢
    omega
  have huniv : R ∪ A = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [ZMod.card] using hunion)
  have hcR : c ∈ R := by
    have hc' := Finset.mem_univ c
    rw [← huniv] at hc'
    exact (Finset.mem_union.mp hc').resolve_right hc
  obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp hcR
  change x ∈ (0 + A) + A at hx
  rw [zero_add] at hx
  obtain ⟨α₀, h₀, α₁, h₁, rfl⟩ := Finset.mem_add.mp hx
  exact ⟨α₀, h₀, α₁, h₁, by rw [← hxc]; ring⟩

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The saturated top triple below a longer prefix.** On multiples of 420, let `y` be an actual
period of scale `Y` and `t` a cutoff with `3 t ≤ 1 + Y`. If a cutoff `c ≥ t` has
`2 t - 4 Y/3 < 1 - c`, `P(c) > (c - a)/3` and `8 a + 4 c ≤ 3 ≤ 8 c + 4 a`, then
`3 Z_Y(t) ≤ Y`. -/
theorem topTriple_le_of_cover (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y) {t c : ℝ} (hbudget : 3 * t ≤ 1 + Y)
    (htc : t ≤ c) (hcover : 2 * t - 4 * Y / 3 < 1 - c) (hmass : (c - a) / 3 < P c)
    (hlo : 8 * a + 4 * c ≤ 3) (hhi : 3 ≤ 8 * c + 4 * a) : 3 * windowMass P Y t ≤ Y := by
  classical
  by_contra! hsat
  have hl := hP.le_atTop
  have hY := hy.pos
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun n => by positivity
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  have hat : a < t := by
    by_contra! h
    rw [windowMass, hzero t h, hzero (t - Y) (by linarith)] at hsat
    linarith
  set tt : Fin 3 → ℝ := fun _ => t with httdef
  have htsum : ∑ i, tt i = 3 * t := by
    simp only [tt, Fin.sum_const, nsmul_eq_mul]
    norm_num
  obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P y Y (fun n => n) 1 3 tt
    hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun _ => by simp only [tt]; linarith) (by rw [htsum]; exact hbudget)
  set δ := 3 * windowMass P Y t - Y with hδdef
  have hδ : 0 < δ := by linarith
  have hsum : ∑ i, windowMass P Y (tt i) = Y + δ := by
    simp only [tt, Fin.sum_const, nsmul_eq_mul, δ]
    push_cast
    ring
  obtain ⟨e, b, A, θ, he, -, -, hev, -, ⟨h0, hcardA, h3A, hnest⟩, ⟨hholes, -⟩, -, -⟩ :=
    saturatedTriple U S P a y Y δ tt T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum hδ
  have : NeZero e := ⟨he.ne'⟩
  have hA (i : Fin 3) : A i = A 0 :=
    Finset.Subset.antisymm (hnest i 0 le_rfl) (hnest 0 i le_rfl)
  have hT (i : Fin 3) (n : ℕ) : T i n = T 0 n :=
    le_antisymm (hTnest i 0 le_rfl n) (hTnest 0 i le_rfl n)
  rw [show A = fun _ => A 0 from funext hA] at h3A
  rw [Fin.sum_univ_three, hA 1, hA 2] at hcardA
  have hcard3 : 3 * (A 0).card = e + 1 := by omega
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  -- The holes of one window, a third of the holes of the three.
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ → ℕ,
      ∀ n, H n = ∑ α ∈ A 0, windowHoles (S n) (y n) e (T 0 n) α := ⟨_, fun _ => rfl⟩
  have hH : Tendsto (fun n => (H n : ℝ) / n) U (𝓝 ((Y / e - δ) / 3)) := by
    refine (hholes.div_const 3).congr fun n => ?_
    simp only [hHdef, hT, hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hzero' (k : ℝ) : Tendsto (fun n : ℕ => k / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat k).mono_left hl
  -- Two fibers miss fewer than `y / e` positions together.
  have hE₁ : ∀ᶠ n in U, 2 * (H n : ℝ) + 1 < (y n : ℝ) / e := by
    have h := ((hy.tendsto.div_const (e : ℝ)).sub ((hH.const_mul 2).add (hzero' 1)))
    have hpos : 0 < Y / e - (2 * ((Y / e - δ) / 3) + 0) := by
      have : 0 < Y / e := div_pos hY he'
      linarith
    filter_upwards [h.eventually (lt_mem_nhds hpos), hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hq : (y n : ℝ) / n / e - (2 * ((H n : ℝ) / n) + 1 / n) =
        ((y n : ℝ) / e - (2 * H n + 1)) / n := by
      field_simp
    rw [hq] at hn
    linarith [(div_pos_iff_of_pos_right hn').mp hn]
  -- Their pair sums reach every height above `(2 t - 4 Y/3) n`, below `(1 - c) n`.
  have hE₂ : ∀ᶠ n in U, 2 * ((T 0 n : ℝ) - y n + e) + e * (2 * H n) < (1 - c) * n := by
    have h := ((((hTlim 0).sub hy.tendsto).add (hzero' e)).const_mul 2).add
      ((hH.const_mul 2).const_mul (e : ℝ))
    have hval : 2 * (tt 0 - Y + 0) + e * (2 * ((Y / e - δ) / 3)) < 1 - c := by
      have : (e : ℝ) * (2 * ((Y / e - δ) / 3)) = 2 * Y / 3 - 2 * e * δ / 3 := by
        field_simp
      simp only [tt]
      nlinarith
    filter_upwards [h.eventually (gt_mem_nhds hval), hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hq : 2 * ((T 0 n : ℝ) / n - (y n : ℝ) / n + (e : ℝ) / n) + e * (2 * ((H n : ℝ) / n)) =
        (2 * ((T 0 n : ℝ) - y n + e) + e * (2 * H n)) / n := by
      field_simp
    rw [hq, div_lt_iff₀ hn'] at hn
    linarith
  -- Every member through `c n` has a label in `A`.
  have hc1 : c ≤ 1 := by linarith
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ ⌊c * n⌋₊ → (z : ZMod e) ∈ A 0 := by
    filter_upwards [hev, hE₁, hE₂, hP.omits, hy.mem] with n hn hn₁ hn₂ hnS hyS z hz _ hzc
    by_contra hzA
    obtain ⟨hey, hnb, -, -⟩ := hn
    obtain ⟨α₀, h₀, α₁, h₁, hα⟩ := exists_two_of_not_mem h3A hcard3 hzA
    have hzn' : (z : ℝ) ≤ c * n := (Nat.cast_le.mpr hzc).trans
      (Nat.floor_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
    have hzn : z ≤ n := by
      have : (z : ℝ) ≤ n := hzn'.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      exact_mod_cast this
    have hle₀ : windowHoles (S n) (y n) e (T 0 n) α₀ ≤ H n :=
      hHdef n ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) h₀
    have hle₁ : windowHoles (S n) (y n) e (T 0 n) α₁ ≤ H n :=
      hHdef n ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) h₁
    have hyq : ((y n / e : ℕ) : ℝ) = (y n : ℝ) / e := Nat.cast_div hey he'.ne'
    have hholes' : windowHoles (S n) (y n) e (T 0 n) α₀ +
        windowHoles (S n) (y n) e (T 0 n) α₁ < y n / e := by
      have : (2 * H n + 1 : ℝ) < ((y n / e : ℕ) : ℝ) := hyq ▸ hn₁
      have : 2 * H n + 1 < y n / e := by exact_mod_cast this
      omega
    have hmem := mem_of_twoFibers (z := n - z) hyS he hey hholes' (by
      rw [Nat.cast_sub hzn, hnb]
      linear_combination -hα) (by
      have hle : (windowHoles (S n) (y n) e (T 0 n) α₀ : ℝ) +
          windowHoles (S n) (y n) e (T 0 n) α₁ ≤ 2 * H n := by
        have h₀' : (windowHoles (S n) (y n) e (T 0 n) α₀ : ℝ) ≤ H n := by exact_mod_cast hle₀
        have h₁' : (windowHoles (S n) (y n) e (T 0 n) α₁ : ℝ) ≤ H n := by exact_mod_cast hle₁
        linarith
      have h' : ((2 * ((T 0 n : ℤ) - y n + e) + e * ((windowHoles (S n) (y n) e (T 0 n) α₀ +
          windowHoles (S n) (y n) e (T 0 n) α₁ : ℕ) : ℤ) : ℤ) : ℝ) ≤
          (((n - z : ℕ) : ℤ) : ℝ) := by
        push_cast
        rw [Nat.cast_sub hzn]
        nlinarith [mul_le_mul_of_nonneg_left hle he'.le]
      exact_mod_cast h')
    apply hnS
    have := (S n).add_mem hz hmem
    rwa [Nat.add_sub_cancel' hzn] at this
  -- The target's label is a sum of four labels of the support.
  obtain ⟨n₀, hn₀, h420₀⟩ := (hev.and h420).exists
  obtain ⟨r, hr, hb⟩ := exists_four_of_three (h0 0) (by omega) (b := b) fun q hq hq6 => by
    rw [← hn₀.2.1, ZMod.cast_natCast hq, ZMod.natCast_eq_zero_iff]
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq he
    exact Nat.dvd_trans (by interval_cases q <;> decide) h420₀
  have hcard' : 3 * ((A 0).card : ℝ) = e + 1 := by exact_mod_cast hcard3
  -- The missing count is below a third of the width.
  have hD : max 0 (((A 0).card : ℝ) * (c - a) - e * P c) < (c - a) / 3 := by
    refine max_lt (by linarith) ?_
    nlinarith
  have hfloor : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) U (𝓝 c) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left
      hl
  exact fourfold_false hP hr (hev.mono fun n hn => hn.2.1.trans hb) hfloor hlab
    (by linarith) (by linarith)

end Erdos361.T7
