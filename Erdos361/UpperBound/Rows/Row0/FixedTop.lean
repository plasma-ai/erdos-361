module

public import Erdos361.UpperBound.Rows.Row0.OrderFloor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0.HallMixedRanks
import Erdos361.UpperBound.Rows.Row0.MixedWindow
import Erdos361.UpperBound.Rows.Row0.TopPair
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # The fourfold top window of the Hall route

The fourfold word of the full prefix has an actual stabilizer quotient. If its order grows or
its support `D` has density at most `1/4`, counting the last window proves the cap `a / 4`.
Otherwise the order `e` is eventually fixed and `4 * |D| > e`. Each label of `D` starts at the
limit of its least member, and the count of labels started before `t` lies in the early
support at `t`. Short slots bound that count below `H = a + 1/15` by Kneser and the half word,
the pair cap bounds complementary cutoffs, and integration over `[a, 7/30]` contradicts
excess.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row0

/-- The iterated sumset of a family is its finite sum. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- Every multiple of a set containing zero contains zero. -/
private theorem zero_mem_nsmul {G : Type} [AddCommGroup G] [DecidableEq G]
    {C : Finset G} (hC : (0 : G) ∈ C) (m : ℕ) : (0 : G) ∈ m • C := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul]
    exact Finset.mem_add.mpr ⟨0, ih, 0, hC, zero_add 0⟩

/-- The fourfold sumset in its doubled form. -/
private theorem four_nsmul {G : Type} [AddCommMonoid G] [DecidableEq G] (C : Finset G) :
    (4 : ℕ) • C = (C + C) + (C + C) := by
  change (2 + 2 : ℕ) • C = _
  rw [add_nsmul, two_nsmul]

/-- A member of the semigroup through the cutoff gives its residue in the row. -/
private theorem natCast_mem_rowResidues {S : AddSubmonoid ℕ} {e E z : ℕ} (hz : z ≤ E)
    (hzS : z ∈ S) : (z : ZMod e) ∈ rowResidues S e E := by
  classical
  unfold rowResidues
  exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hz), hzS⟩, rfl⟩

/-- Clearing the order `d` from a quotient bound and a rank ratio. -/
private theorem le_of_quotient {L R d e c c' : ℕ} (hd : 0 < d) (hLR : L * d ≤ R * e)
    (hR : c * R ≤ c' * d) : c * L ≤ c' * e := by
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    c * L * d = c * (L * d) := by ring
    _ ≤ c * (R * e) := Nat.mul_le_mul_left c hLR
    _ = c * R * e := by ring
    _ ≤ c' * d * e := Nat.mul_le_mul_right e hR
    _ = c' * e * d := by ring

/-- The fourfold word of the full prefix has an actual stabilizer quotient of order dividing the
minimum. Its image word is aperiodic, Kneser bounds its rank, the full prefix has at most its
rank times `x / e` residues, and every padded word with extra slots omits the target. -/
theorem topWord_quotient {S : AddSubmonoid ℕ} {n x E : ℕ} (hxS : x ∈ S) (hx : 0 < x)
    (hn : n ∉ S) (hbudget : 4 * E + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧ Aperiodic ((4 : ℕ) • rowResidues S e E) ∧
      4 * (rowResidues S e E).card ≤ e + 2 ∧
      (rowResidues S x E).card * e ≤ (rowResidues S e E).card * x ∧
      ∀ k T : ℕ, 4 * E + k * T + 1 ≤ n + x →
        (n : ZMod e) ∉ (4 : ℕ) • rowResidues S e E + k • rowResidues S e T := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  let R : Fin 4 → Finset (ZMod x) := fun _ => rowResidues S x E
  have hmiss := Shared.wordOmission S n x 4 (fun _ => E) hn hxS hx (by simp; omega)
  obtain ⟨e, hex, he, hpre, haper, -, hrank, hsize⟩ :=
    Shared.kneserZModQuotient x 4 R (by norm_num) (fun _ => ⟨0, zero_mem_rowResidues S x E⟩)
  have hword : sumFinset (fun i => (R i).image (ZMod.cast : ZMod x → ZMod e)) =
      (4 : ℕ) • rowResidues S e E := by
    simp [sumFinset_eq_sum, R, image_cast_rowResidues hex]
  have hwordx : sumFinset R = (4 : ℕ) • rowResidues S x E := by
    simp [sumFinset_eq_sum, R]
  have hrank₄ := hrank _ hmiss
  simp only [R, image_cast_rowResidues hex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hrank₄
  have hsize₀ := hsize 0
  simp only [R, image_cast_rowResidues hex] at hsize₀
  refine ⟨e, he, hex, hword ▸ haper, by omega, hsize₀, ?_⟩
  intro k T hkT hmem
  obtain ⟨w, hw, c, hc, hwc⟩ := Finset.mem_add.mp hmem
  have himg : (k • rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e) =
      k • rowResidues S e T := by
    rw [← image_cast_rowResidues hex T]
    exact Finset.image_nsmul (ZMod.castHom hex (ZMod e)) _ k
  rw [← himg] at hc
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  have hy : ((n : ZMod x) - c') ∈ sumFinset R := by
    rw [hpre, hword, ZMod.cast_sub hex, ZMod.cast_natCast hex, ← hwc, add_sub_cancel_right]
    exact hw
  let T' : Fin (4 + k) → ℕ := Fin.append (fun _ : Fin 4 => E) (fun _ : Fin k => T)
  have hT' : ∑ i, T' i = 4 * E + k * T := by
    simp [T', Fin.sum_univ_add]
  have hfull := Shared.wordOmission S n x _ T' hn hxS hx (by rw [hT']; exact hkT)
  apply hfull
  have hsplit : sumFinset (fun i => rowResidues S x (T' i)) =
      (4 : ℕ) • rowResidues S x E + k • rowResidues S x T := by
    rw [sumFinset_eq_sum, Fin.sum_univ_add]
    simp [T', Fin.append_left, Fin.append_right]
  rw [hsplit]
  rw [hwordx] at hy
  exact Finset.mem_add.mpr ⟨_, hy, c', hc', sub_add_cancel _ _⟩

/-- A word of four copies of the fixed top support `D` and `k` copies of an early support
`B ⊆ D` containing zero, omitting a target divisible by `60060`, bounds the two densities
through its actual quotient. With one short slot `4 * z + ρ ≤ 67/64`, and with two short slots
the half word gives `4 * z + 2 * ρ ≤ 70/67`. Quotient orders at most `63` are excluded by the
supplied floor. -/
theorem short_word_bound {e n k : ℕ} [NeZero e] {D B : Finset (ZMod e)} (hk : 1 ≤ k)
    (h0 : (0 : ZMod e) ∈ B) (hBD : B ⊆ D) (hn : 60060 ∣ n)
    (hmiss : (n : ZMod e) ∉ (4 : ℕ) • D + k • B)
    (hfloor : ∀ d : ℕ, d ∣ e → 0 < d → d ≤ 63 →
      Aperiodic ((4 : ℕ) • D.image (ZMod.cast : ZMod e → ZMod d)) →
      (n : ZMod d) ∉ (4 : ℕ) • D.image (ZMod.cast : ZMod e → ZMod d) → False) :
    (k = 1 → 64 * (4 * D.card + B.card) ≤ 67 * e) ∧
      (k = 2 → 67 * (4 * D.card + 2 * B.card) ≤ 70 * e) := by
  classical
  let F : Fin (4 + k) → Finset (ZMod e) := Fin.append (fun _ : Fin 4 => D) (fun _ : Fin k => B)
  have hF0 (i : Fin (4 + k)) : (0 : ZMod e) ∈ F i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [F, Fin.append_left]
      exact hBD h0
    · simp only [F, Fin.append_right]
      exact h0
  have hFsum : sumFinset F = (4 : ℕ) • D + k • B := by
    rw [sumFinset_eq_sum, Fin.sum_univ_add]
    simp [F, Fin.append_left, Fin.append_right]
  obtain ⟨d, hde, hd, hpre, haper, -, hrank, hsize⟩ :=
    Shared.kneserZModQuotient e (4 + k) F (by omega) (fun i => ⟨0, hF0 i⟩)
  let _ : NeZero d := ⟨hd.ne'⟩
  set D' := D.image (ZMod.cast : ZMod e → ZMod d)
  set B' := B.image (ZMod.cast : ZMod e → ZMod d)
  have hword : sumFinset (fun i => (F i).image (ZMod.cast : ZMod e → ZMod d)) =
      (4 : ℕ) • D' + k • B' := by
    rw [sumFinset_eq_sum, Fin.sum_univ_add]
    simp [F, Fin.append_left, Fin.append_right, D', B']
  have hcards : ∑ i, ((F i).image (ZMod.cast : ZMod e → ZMod d)).card =
      4 * D'.card + k * B'.card := by
    rw [Fin.sum_univ_add]
    simp [F, Fin.append_left, Fin.append_right, D', B']
  have hmissF : (n : ZMod e) ∉ sumFinset F := by rwa [hFsum]
  have hmiss' : (n : ZMod d) ∉ (4 : ℕ) • D' + k • B' := by
    rw [← hword, ← ZMod.cast_natCast hde n]
    exact fun h' => hmissF ((hpre _).mpr h')
  have hap' : Aperiodic ((4 : ℕ) • D' + k • B') := hword ▸ haper
  have hsum := hrank _ hmissF
  rw [hcards] at hsum
  have hD := hsize (Fin.castAdd k 0)
  have hB := hsize (Fin.natAdd 4 ⟨0, hk⟩)
  simp only [F, Fin.append_left, Fin.append_right] at hD hB
  have hzD : (0 : ZMod d) ∈ D' := Finset.mem_image.mpr ⟨0, hBD h0, ZMod.cast_zero⟩
  have hzB : (0 : ZMod d) ∈ B' := Finset.mem_image.mpr ⟨0, h0, ZMod.cast_zero⟩
  have hBD' : B' ⊆ D' := Finset.image_subset_image hBD
  have hzero : (0 : ZMod d) ∈ (4 : ℕ) • D' + k • B' :=
    Finset.mem_add.mpr ⟨0, zero_mem_nsmul hzD 4, 0, zero_mem_nsmul hzB k, add_zero 0⟩
  have hndvd : ¬ d ∣ 60060 := fun h' =>
    hmiss' (by rwa [(ZMod.natCast_eq_zero_iff n d).mpr (h'.trans hn)])
  have h65 : d ≠ 65 := fun h' => hndvd (by rw [h']; norm_num)
  have hd64 : 64 ≤ d := by
    by_contra hlt
    exact hfloor d hde hd (by omega) (Shared.Aperiodic.of_add hap')
      (fun h' => hmiss' (Finset.mem_add.mpr ⟨_, h', 0, zero_mem_nsmul hzB k, add_zero _⟩))
  have hLR : (4 * D.card + k * B.card) * d ≤ (4 * D'.card + k * B'.card) * e := by
    calc
      _ = 4 * (D.card * d) + k * (B.card * d) := by ring
      _ ≤ 4 * (D'.card * e) + k * (B'.card * e) :=
        Nat.add_le_add (Nat.mul_le_mul_left 4 hD) (Nat.mul_le_mul_left k hB)
      _ = _ := by ring
  refine ⟨fun hk1 => ?_, fun hk2 => ?_⟩
  · subst hk1
    simp only [one_mul] at hLR hsum
    exact le_of_quotient hd hLR (by omega)
  · subst hk2
    have hEven : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 60060).trans hn)
    obtain ⟨-, -, -, -, heven, -⟩ := mixed_ranks hEven hzB hBD' hap' hmiss'
    have hhalf := heven even_two
    exact le_of_quotient hd hLR (by omega)

/-- The remaining widths of labels starting in `[a, s]` integrate the count of labels started
before each cutoff. -/
theorem sum_width_le_integral {ι : Type*} (D : Finset ι) (o : ι → ℝ) {a s : ℝ}
    (ho : ∀ r ∈ D, a ≤ o r ∧ o r ≤ s) :
    ∑ r ∈ D, (s - o r) ≤ ∫ t in a..s, ((D.filter (fun r => o r < t)).card : ℝ) := by
  have hcount (t : ℝ) : ((D.filter (fun r => o r < t)).card : ℝ) =
      ∑ r ∈ D, if o r < t then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]
    push_cast
    rfl
  simp_rw [hcount]
  have hmono (r : ι) : Monotone (fun t : ℝ => if o r < t then (1 : ℝ) else 0) := by
    intro t₁ t₂ h
    dsimp only
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact absurd (h₁.trans_le h) h₂ | norm_num
  rw [intervalIntegral.integral_finsetSum fun r _ => (hmono r).intervalIntegrable]
  apply Finset.sum_le_sum
  intro r hr
  obtain ⟨har, hrs⟩ := ho r hr
  rw [← intervalIntegral.integral_add_adjacent_intervals (hmono r).intervalIntegrable
    (hmono r).intervalIntegrable (b := o r)]
  have hlow : 0 ≤ ∫ t in a..o r, if o r < t then (1 : ℝ) else 0 :=
    intervalIntegral.integral_nonneg har fun t _ => by split_ifs <;> norm_num
  have hhigh : ∫ _ in o r..s, (1 : ℝ) ≤ ∫ t in o r..s, if o r < t then (1 : ℝ) else 0 :=
    intervalIntegral.integral_mono_on_of_le_Ioo hrs intervalIntegrable_const
      (hmono r).intervalIntegrable fun t ht => by simp [ht.1]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hhigh
  linarith

/-- A monotone count bounded on the two short intervals, in complementary pairs on the middle
and by `z` on the terminal interval integrates to the sum of the four rectangles. -/
theorem integral_count_le {N : ℝ → ℝ} (hN : Monotone N) {a s H c₁ c₂ c z : ℝ}
    (haH : a ≤ H / 2) (hHs : H ≤ s / 2) (hH : 0 ≤ H)
    (h₂ : ∀ t ∈ Set.Ioo a (H / 2), N t ≤ c₂) (h₁ : ∀ t ∈ Set.Ioo (H / 2) H, N t ≤ c₁)
    (hpair : ∀ t ∈ Set.Ioo H (s / 2), N t + N (s - t) ≤ c) (hz : ∀ t, N t ≤ z) :
    ∫ t in a..s, N t ≤ (H / 2 - a) * c₂ + H / 2 * c₁ + (s / 2 - H) * c + H * z := by
  have hi (u v : ℝ) : IntervalIntegrable N volume u v := hN.intervalIntegrable
  have hrev : Antitone fun t => N (s - t) := fun _ _ h => hN (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a (H / 2)) (hi (H / 2) s),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (H / 2) H) (hi H s),
    ← intervalIntegral.integral_add_adjacent_intervals (hi H (s / 2)) (hi (s / 2) s),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (s / 2) (s - H)) (hi (s - H) s)]
  have hI₁ := intervalIntegral.integral_mono_on_of_le_Ioo haH (hi _ _)
    intervalIntegrable_const h₂
  have hI₂ := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : H / 2 ≤ H) (hi _ _)
    intervalIntegrable_const h₁
  have hreflect : ∫ t in H..s / 2, N (s - t) = ∫ t in s / 2..s - H, N t := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => N t) s, show s - s / 2 = s / 2 by ring]
  have hI₃ := intervalIntegral.integral_mono_on_of_le_Ioo hHs
    ((hi _ _).add hrev.intervalIntegrable) intervalIntegrable_const hpair
  rw [intervalIntegral.integral_add (hi _ _) hrev.intervalIntegrable, hreflect] at hI₃
  have hI₄ := intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : s - H ≤ s) (hi _ _)
    intervalIntegrable_const fun t _ => hz t
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hI₁ hI₂ hI₃ hI₄
  nlinarith

/-- **Fixed-top cap.** Under excess on the central scale range, the last window of the full
prefix has mass at most `a / 4`. -/
theorem fixed_top_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45) :
    windowMass P a (7 / 30) ≤ a / 4 := by
  classical
  have ha : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha
  let x := fun n => leastPositive (S n)
  let E₀ := fun n : ℕ => ⌊(7 / 30 : ℝ) * n⌋₊
  have hE₀le (n : ℕ) : 4 * E₀ n ≤ n := by
    have hfl := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 30) (Nat.cast_nonneg n))
    have hcast : ((4 * E₀ n : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast hcast
  have hE₀lim : Tendsto (fun n => (E₀ n : ℝ) / n) U (𝓝 (7 / 30)) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall fun n => Shared.abs_floor_sub_le (by norm_num) n)
  have hmass₀ := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hy E₀ _ hE₀lim
  have hxpos : ∀ᶠ n in U, 0 < x n := by
    filter_upwards [hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hxn
    change 0 < (x n : ℝ) / n at hxn
    by_contra h'
    rw [Nat.eq_zero_of_not_pos h', Nat.cast_zero, zero_div] at hxn
    exact lt_irrefl _ hxn
  let Good := fun (e n : ℕ) => 0 < x n ∧ 0 < e ∧ e ∣ x n ∧
    Aperiodic ((4 : ℕ) • rowResidues (S n) e (E₀ n)) ∧
    4 * (rowResidues (S n) e (E₀ n)).card ≤ e + 2 ∧
    (rowResidues (S n) (x n) (E₀ n)).card * e ≤ (rowResidues (S n) e (E₀ n)).card * x n ∧
    ∀ k T : ℕ, 4 * E₀ n + k * T + 1 ≤ n + x n →
      (n : ZMod e) ∉ (4 : ℕ) • rowResidues (S n) e (E₀ n) + k • rowResidues (S n) e T
  have hgood : ∀ᶠ n in U, ∃ e, Good e n := by
    filter_upwards [hP.omits, hy.mem, hxpos] with n hno hxn hx0
    have := hE₀le n
    obtain ⟨e, h⟩ := topWord_quotient (x := x n) (E := E₀ n) hxn hx0 hno (by omega)
    exact ⟨e, hx0, h⟩
  by_cases hsmall : ∃ K : ℕ, ∀ᶠ n in U, ∃ e ∈ Set.Iio K,
    Good e n ∧ e < 4 * (rowResidues (S n) e (E₀ n)).card
  swap
  · -- A growing order or a sparse top support packs the last window.
    push Not at hsmall
    have hK (K : ℕ) (hK : 0 < K) :
        4 * windowMass P a (7 / 30) ≤ (1 + 2 / (K : ℝ)) * a := by
      apply le_of_tendsto_of_tendsto (hmass₀.const_mul 4) (hy.tendsto.const_mul _)
      filter_upwards [hgood, hsmall K, hP.le_atTop (eventually_gt_atTop 0)] with n ⟨e, hg⟩ hn hn0
      have hcase : K ≤ e ∨ 4 * (rowResidues (S n) e (E₀ n)).card ≤ e := by
        rcases le_or_gt K e with h' | h'
        · exact Or.inl h'
        · exact Or.inr (hn e (Set.mem_Iio.mpr h') hg)
      obtain ⟨-, he, -, -, hrank, hc, -⟩ := hg
      set c := (rowResidues (S n) (x n) (E₀ n)).card
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have he' : (0 : ℝ) < e := by exact_mod_cast he
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      have hcx : 4 * (c : ℝ) ≤ (1 + 2 / (K : ℝ)) * x n := by
        have hx' : (0 : ℝ) ≤ x n := Nat.cast_nonneg _
        have h2K : (0 : ℝ) ≤ 2 / K * x n := by positivity
        rcases hcase with hKe | hsparse
        · have hnat : 4 * c * e ≤ (e + 2) * x n := by
            calc
              4 * c * e = 4 * (c * e) := by ring
              _ ≤ 4 * ((rowResidues (S n) e (E₀ n)).card * x n) := Nat.mul_le_mul_left 4 hc
              _ = 4 * (rowResidues (S n) e (E₀ n)).card * x n := by ring
              _ ≤ (e + 2) * x n := Nat.mul_le_mul_right _ hrank
          have hreal : 4 * (c : ℝ) * e ≤ (e + 2) * x n := by exact_mod_cast hnat
          have hKe' : (K : ℝ) ≤ e := by exact_mod_cast hKe
          have hdiv' : 2 / (e : ℝ) * x n ≤ 2 / K * x n :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hK' hKe') hx'
          have hfe : 4 * (c : ℝ) ≤ x n + 2 / (e : ℝ) * x n := by
            rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ he']
            nlinarith
          nlinarith
        · have hnat : 4 * c * e ≤ e * x n := by
            calc
              4 * c * e = 4 * (c * e) := by ring
              _ ≤ 4 * ((rowResidues (S n) e (E₀ n)).card * x n) := Nat.mul_le_mul_left 4 hc
              _ = 4 * (rowResidues (S n) e (E₀ n)).card * x n := by ring
              _ ≤ e * x n := Nat.mul_le_mul_right _ hsparse
          have hreal : 4 * (c : ℝ) * e ≤ e * x n := by exact_mod_cast hnat
          have h4 : 4 * (c : ℝ) ≤ x n := le_of_mul_le_mul_right (by linarith) he'
          nlinarith
      calc
        4 * ((c : ℝ) / n) = 4 * c / n := by ring
        _ ≤ (1 + 2 / (K : ℝ)) * x n / n := div_le_div_of_nonneg_right hcx hn'.le
        _ = _ := by ring
    by_contra hgt
    push Not at hgt
    obtain ⟨K, hKgt⟩ := exists_nat_gt (2 * a / (4 * windowMass P a (7 / 30) - a))
    have hgap : 0 < 4 * windowMass P a (7 / 30) - a := by linarith
    have hKpos : (0 : ℝ) < K := (div_pos (by linarith) hgap).trans hKgt
    have hbound := hK K (by exact_mod_cast hKpos)
    rw [div_lt_iff₀ hgap] at hKgt
    have hsplit : (1 + 2 / (K : ℝ)) * a = a + 2 * a / K := by ring
    rw [hsplit] at hbound
    have hsmallK : 2 * a / K < 4 * windowMass P a (7 / 30) - a := by
      rw [div_lt_iff₀ hKpos]
      linarith
    linarith
  -- A fixed order with a dense top support.
  exfalso
  obtain ⟨K, hsmallK⟩ := hsmall
  obtain ⟨e, -, hfix⟩ :=
    (Ultrafilter.eventually_exists_mem_iff (f := U) (Set.finite_Iio K)).mp hsmallK
  obtain ⟨n₀, hn₀⟩ := hfix.exists
  let _ : NeZero e := ⟨hn₀.1.2.1.ne'⟩
  have he0 : 0 < e := hn₀.1.2.1
  obtain ⟨D, hD⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp
    (Eventually.of_forall fun n => ⟨rowResidues (S n) e (E₀ n), rfl⟩ :
      ∀ᶠ n in U, ∃ D : Finset (ZMod e), rowResidues (S n) e (E₀ n) = D)
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  obtain ⟨n₁, hfix₁, hD₁, hb₁, hdiv₁⟩ := (hfix.and (hD.and (hb.and hdiv))).exists
  obtain ⟨⟨hx₁, -, -, hap₁, -, -, homit₁⟩, hdense₁⟩ := hfix₁
  rw [hD₁] at hap₁ hdense₁
  have hmiss₁ : (n₁ : ZMod e) ∉ (4 : ℕ) • D := by
    have h := homit₁ 0 0 (by have := hE₀le n₁; omega)
    rwa [zero_nsmul, add_zero, hD₁] at h
  have hzD : (0 : ZMod e) ∈ D := hD₁ ▸ zero_mem_rowResidues (S n₁) e (E₀ n₁)
  -- The finite-order floor at every divisor of `e` up to `63`.
  have hfloorAt (d : ℕ) (hde : d ∣ e) (hd : 0 < d) (hd63 : d ≤ 63)
      (hap : Aperiodic ((4 : ℕ) • D.image (ZMod.cast : ZMod e → ZMod d)))
      (hmiss : (ZMod.cast b : ZMod d) ∉ (4 : ℕ) • D.image (ZMod.cast : ZMod e → ZMod d)) :
      False := by
    let _ : NeZero d := ⟨hd.ne'⟩
    have hcap := orderFloor (A := D.image (ZMod.cast : ZMod e → ZMod d)) (b := ZMod.cast b) hP hdiv
      (by linarith) (by linarith) hd63
      (by
        filter_upwards [hfix, hD, hb] with n hg hDn hbn
        refine ⟨hde.trans hg.1.2.2.1, ?_, ?_⟩
        · rw [← hbn, ZMod.cast_natCast hde]
        · rw [← image_cast_rowResidues hde, hDn])
      (by rwa [← four_nsmul]) (by rwa [← four_nsmul])
    linarith
  have he64 : 64 ≤ e := by
    by_contra hlt
    apply hfloorAt e dvd_rfl he0 (by omega) <;> simp only [ZMod.cast_id', Finset.image_id]
    · exact hap₁
    · rw [← hb₁]
      exact hmiss₁
  -- Labels of the fixed top and their starts.
  obtain ⟨μ, lam, hl⟩ := exists_labelProfile U (s := 7 / 30) (by norm_num) e
  let o : ZMod e → ℝ := fun r => if 0 < μ r then lam r else 7 / 30
  have ho (r : ZMod e) : a ≤ o r ∧ o r ≤ 7 / 30 := by
    by_cases hr : 0 < μ r
    · obtain ⟨hpack, hleast⟩ := labelPacking he0 hP (by norm_num) hl hr
      simp only [o, hr, ite_true]
      exact ⟨hleast, by linarith⟩
    · simp only [o, hr, ite_false]
      exact ⟨by linarith, le_rfl⟩
  have hμ (r : ZMod e) : μ r ≤ 7 / 30 - o r := by
    by_cases hr : 0 < μ r
    · obtain ⟨hpack, -⟩ := labelPacking he0 hP (by norm_num) hl hr
      simp only [o, hr, ite_true]
      linarith
    · simp only [o, hr, ite_false]
      linarith
  have hzero (r : ZMod e) (hr : r ∉ D) : μ r = 0 := by
    have hz : ∀ᶠ n : ℕ in U,
        (e * (labelMembers (S n) ⌊(7 / 30 : ℝ) * n⌋₊ e r).card : ℝ) / n = 0 :=
      hD.mono fun n hDn => by
        have hf : labelMembers (S n) ⌊(7 / 30 : ℝ) * n⌋₊ e r = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro z hz
          obtain ⟨_, hzt, hzS, hzr⟩ := mem_labelMembers.mp hz
          exact hr (hzr ▸ hDn ▸ natCast_mem_rowResidues hzt hzS)
        simp [hf]
    exact tendsto_nhds_unique (hl.mass r) (tendsto_const_nhds.congr' (hz.mono fun n hn => hn.symm))
  have hmassD : (e : ℝ) * P (7 / 30) ≤ ∑ r ∈ D, (7 / 30 - o r) := by
    rw [← sum_labelMass hP.toIsProfile hl,
      ← Finset.sum_subset (Finset.subset_univ D) (fun r _ hr => hzero r hr)]
    exact Finset.sum_le_sum fun r _ => hμ r
  -- Labels started before `t` have members below `t * n`.
  let F := fun t : ℝ => D.filter (fun r => o r < t)
  have hrep (t : ℝ) (ht : 0 ≤ t) (hts : t ≤ 7 / 30) : ∀ᶠ n in U, ∀ w ∈ insert 0 (F t),
      ∃ z : ℕ, z ∈ S n ∧ (z : ZMod e) = w ∧ (z : ℝ) ≤ t * n := by
    have hearly : ∀ᶠ n in U, ∀ r : ZMod e, o r < t →
        ∃ z : ℕ, z ∈ S n ∧ (z : ZMod e) = r ∧ (z : ℝ) ≤ t * n := by
      refine Filter.eventually_all.mpr fun r => ?_
      by_cases hr : 0 < μ r
      · by_cases hor : o r < t
        · have hlam : lam r < t := by simpa [o, hr] using hor
          obtain ⟨m, hm, hlim⟩ := hl.least r hr
          filter_upwards [hm, hlim.eventually (gt_mem_nhds hlam),
            hP.le_atTop (eventually_gt_atTop 0)] with n hmn hlt hn _
          obtain ⟨_, _, hS, hres⟩ := mem_labelMembers.mp hmn.1
          have hn' : (0 : ℝ) < n := by exact_mod_cast hn
          exact ⟨m n, hS, hres, ((div_lt_iff₀ hn').mp hlt).le⟩
        · exact Eventually.of_forall fun n h => absurd h hor
      · refine Eventually.of_forall fun n h => absurd h ?_
        simp only [o, hr, ite_false]
        linarith
    filter_upwards [hearly] with n hn w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨0, (S n).zero_mem, Nat.cast_zero, by simp only [Nat.cast_zero]; positivity⟩
    · exact hn w (Finset.mem_filter.mp hw).2
  -- Short slots below `H / k` keep a strict budget with padding by the minimum.
  have hbudget (k : ℕ) (t : ℝ) (ht : 0 ≤ t) (hkt : (k : ℝ) * t < a + 1 / 15) :
      ∀ᶠ n in U, 4 * E₀ n + k * ⌊t * n⌋₊ + 1 ≤ n + x n := by
    obtain ⟨δ, hδ, hδk⟩ : ∃ δ : ℝ, 0 < δ ∧ (k : ℝ) * t = a + 1 / 15 - 2 * δ :=
      ⟨(a + 1 / 15 - k * t) / 2, by linarith, by ring⟩
    filter_upwards [hy.tendsto.eventually (lt_mem_nhds (by linarith : a - δ < a)),
      hP.le_atTop (eventually_gt_atTop ⌈1 / δ⌉₊)] with n hxn hn
    change a - δ < (x n : ℝ) / n at hxn
    have hn' : (1 / δ : ℝ) < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < n := (div_pos one_pos hδ).trans hn'
    have hδn : 1 < δ * n := by
      rw [div_lt_iff₀ hδ] at hn'
      linarith
    rw [lt_div_iff₀ hn0] at hxn
    have hE : (E₀ n : ℝ) ≤ 7 / 30 * n := Nat.floor_le (by positivity)
    have hT : (k : ℝ) * ⌊t * n⌋₊ ≤ k * (t * n) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg k)
    have hkn : (k : ℝ) * (t * n) = (a + 1 / 15 - 2 * δ) * n := by rw [← mul_assoc, hδk]
    have hreal : ((4 * E₀ n + k * ⌊t * n⌋₊ + 1 : ℕ) : ℝ) ≤ n + x n := by
      push_cast
      nlinarith
    exact_mod_cast hreal
  -- The two short-slot bounds on the count of started labels.
  have hshort (k : ℕ) (t : ℝ) (hk : 1 ≤ k) (ht : 0 ≤ t) (hkt : (k : ℝ) * t < a + 1 / 15) :
      (k = 1 → 64 * (4 * D.card + (F t).card) ≤ 67 * e) ∧
        (k = 2 → 67 * (4 * D.card + 2 * (F t).card) ≤ 70 * e) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hts : t ≤ 7 / 30 := by nlinarith
    obtain ⟨n, hfixn, hDn, hbn, hdivn, hrepn, hbudn⟩ :=
      (hfix.and (hD.and (hb.and (hdiv.and ((hrep t ht hts).and (hbudget k t ht hkt)))))).exists
    have hB : insert 0 (F t) ⊆ rowResidues (S n) e ⌊t * n⌋₊ := fun w hw => by
      obtain ⟨z, hzS, hzw, hzt⟩ := hrepn w hw
      rw [← hzw]
      exact natCast_mem_rowResidues (Nat.le_floor hzt) hzS
    have hmiss : (n : ZMod e) ∉ (4 : ℕ) • D + k • insert 0 (F t) := fun hm => by
      apply hfixn.1.2.2.2.2.2.2 k _ hbudn
      rw [hDn]
      exact Finset.add_subset_add subset_rfl (Finset.nsmul_subset_nsmul_left hB) hm
    have hBD : insert 0 (F t) ⊆ D :=
      Finset.insert_subset_iff.mpr ⟨hzD, Finset.filter_subset _ _⟩
    obtain ⟨h₁, h₂⟩ := short_word_bound hk (Finset.mem_insert_self 0 _) hBD hdivn hmiss
      (fun d hde hd hd63 hap hm => hfloorAt d hde hd hd63 hap
        (by rwa [← hbn, ZMod.cast_natCast hde]))
    have hcard := Finset.card_le_card (Finset.subset_insert (0 : ZMod e) (F t))
    exact ⟨fun hk1 => by have := h₁ hk1; omega, fun hk2 => by have := h₂ hk2; omega⟩
  -- Complementary cutoffs add into the top support, so the pair cap applies.
  have hpair (t : ℝ) (ht : 0 ≤ t) (hts : t ≤ 7 / 30) :
      17 * ((F t).card + (F (7 / 30 - t)).card) ≤ 5 * e := by
    obtain ⟨n, hDn, hrt, hru⟩ :=
      (hD.and ((hrep t ht hts).and (hrep (7 / 30 - t) (by linarith) (by linarith)))).exists
    have hXY : insert 0 (F t) + insert 0 (F (7 / 30 - t)) ⊆ D := by
      intro w hw
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Finset.mem_add.mp hw
      obtain ⟨z₁, hz₁S, hz₁, hz₁t⟩ := hrt y₁ hy₁
      obtain ⟨z₂, hz₂S, hz₂, hz₂t⟩ := hru y₂ hy₂
      rw [← hDn, ← hz₁, ← hz₂, ← Nat.cast_add]
      exact natCast_mem_rowResidues (Nat.le_floor (by push_cast; linarith))
        ((S n).add_mem hz₁S hz₂S)
    have h := fixedTop_pair_card (by omega) hdiv₁ (Finset.mem_insert_self 0 _)
      (Finset.mem_insert_self 0 _) hXY (by rwa [← four_nsmul]) (by rwa [← four_nsmul])
    have h₁ := Finset.card_le_card (Finset.subset_insert (0 : ZMod e) (F t))
    have h₂ := Finset.card_le_card (Finset.subset_insert (0 : ZMod e) (F (7 / 30 - t)))
    omega
  -- Integrate the count of started labels over `[a, 7/30]`.
  let N := fun t : ℝ => ((F t).card : ℝ)
  have hN : Monotone N := fun t₁ t₂ h => by
    have hsub : F t₁ ⊆ F t₂ := fun r hr => by
      simp only [F, Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, hr.2.trans_le h⟩
    change ((F t₁).card : ℝ) ≤ (F t₂).card
    exact_mod_cast Finset.card_le_card hsub
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  have hint := integral_count_le hN (a := a) (s := 7 / 30) (H := a + 1 / 15)
    (c₂ := 35 / 67 * e - 2 * D.card) (c₁ := 67 / 64 * e - 4 * D.card) (c := 5 / 17 * e)
    (z := D.card) (by linarith) (by linarith) (by linarith)
    (fun t ht => by
      have h := (hshort 2 t (by norm_num) (by linarith [ht.1]) (by push_cast; linarith [ht.2])).2
        rfl
      have h' : (67 * (4 * D.card + 2 * (F t).card) : ℝ) ≤ 70 * e := by exact_mod_cast h
      change ((F t).card : ℝ) ≤ _
      linarith)
    (fun t ht => by
      have h := (hshort 1 t le_rfl (by linarith [ht.1]) (by push_cast; linarith [ht.2])).1 rfl
      have h' : (64 * (4 * D.card + (F t).card) : ℝ) ≤ 67 * e := by exact_mod_cast h
      change ((F t).card : ℝ) ≤ _
      linarith)
    (fun t ht => by
      have h := hpair t (by linarith [ht.1]) (by linarith [ht.2])
      have h' : (17 * ((F t).card + (F (7 / 30 - t)).card) : ℝ) ≤ 5 * e := by exact_mod_cast h
      change ((F t).card : ℝ) + ((F (7 / 30 - t)).card : ℝ) ≤ _
      linarith)
    (fun t => by
      change ((F t).card : ℝ) ≤ D.card
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ D))
  change ∫ t in a..7 / 30, ((D.filter fun r => o r < t).card : ℝ) ≤ _ at hint
  have hwidth := sum_width_le_integral D o (a := a) (s := 7 / 30) fun r _ => ho r
  have hdense : (e : ℝ) < 4 * D.card := by exact_mod_cast hdense₁
  have hEP : (e : ℝ) * (1 / 30) < e * P (7 / 30) := mul_lt_mul_of_pos_left hexcess he'
  nlinarith [mul_nonneg he'.le (sub_nonneg.mpr ha₁), mul_nonneg he'.le (sub_nonneg.mpr ha₂)]

end Erdos361.Row0
