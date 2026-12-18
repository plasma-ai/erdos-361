module

public import Erdos361.UpperBound.Rows.Row19.Cutoffs
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row19.TopRank
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The sixfold bound for row 19

For `2/9 ≤ s ≤ 5/22 - 11/7500` and minimum scales `49/500 ≤ a ≤ 1/10` the profile at `s` is at
most `1/30`. Only the windows at `s` and `s - a` can carry mass. The fourfold word at `s` caps
the top window at `3a/11`. The word with three top and three short slots has an actual quotient
of order `e` whose long and short ranks `i ≥ j` satisfy `3 (i + j) ≤ e + 4`. At a large order
counting `x/e` members per label gives at most `x/3` up to `4x/(3e)`. Otherwise the short
prefix lies in `[x, s n - x]` and packs at most `j/e` of its length, and the top window holds
at most `min (3/11, i/e)` of a period; the twenty rank pairs at orders 8, 9, 11 and 13 and
the bound `(i + j)/e ≤ 5/12` at orders from 16 leave a margin below `1/30`. -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row19

/-- The length `5/22 - 11/7500 - 2 (49/500)` of the short prefix at the sixfold corner. -/
noncomputable def sixfoldWidth : ℝ := 2459 / 82500

/-- **Rank pairs.** At the orders 8, 9, 11 and 13, every pair of sixfold ranks keeps the
sixfold envelope at the corner below `1/30` by at least `97/151250`. -/
theorem sixfold_small {e i j : ℕ} (he : e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13) (hj : 1 ≤ j)
    (hji : j ≤ i) (hrank : 3 * (i + j) ≤ e + 4) :
    1 / 10 * min (3 / 11) ((i : ℝ) / e) + sixfoldWidth * ((j : ℝ) / e) ≤
      1 / 30 - 97 / 151250 := by
  have hi : i ≤ 4 := by omega
  have hi₁ : 1 ≤ i := by omega
  unfold sixfoldWidth
  rcases he with rfl | rfl | rfl | rfl <;> interval_cases i <;> interval_cases j <;>
    first | omega | norm_num [min_def]

/-- **At large orders.** With normalized ranks of total at most `5/12`, the sixfold
envelope at the corner lies below `1/30` by `19279/10890000`. -/
theorem sixfold_large {I J : ℝ} (_hJ : 0 ≤ J) (hIJ : I + J ≤ 5 / 12) :
    1 / 10 * min (3 / 11) I + sixfoldWidth * J ≤ 1 / 30 - 19279 / 10890000 := by
  unfold sixfoldWidth
  rcases le_total I (3 / 11) with h | h
  · rw [min_eq_right h]
    linarith
  · rw [min_eq_left h]
    linarith

/-- The members of `S` in `[1, T]` with labels modulo `e` in the labels of the row through `T`
number at most `(T - x)/e + 1` per label, when `x` is the least positive member. -/
theorem semigroupPrefixCard_le_labels {S : AddSubmonoid ℕ} {x e T : ℕ} (he : 0 < e)
    (hex : e ∣ x) (hmin : ∀ z ∈ S, 0 < z → x ≤ z) :
    semigroupPrefixCard S T ≤
      ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card * ((T - x) / e + 1) := by
  classical
  unfold semigroupPrefixCard
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ℕ => (z : ZMod e))
    (t := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e))]
  · refine (Finset.sum_le_card_nsmul _ _ _ fun r _ => ?_).trans (by rw [smul_eq_mul])
    rw [← Nat.add_div_right _ he, Nat.le_div_iff_mul_le he, Nat.mul_comm]
    refine card_mul_le_of_same_label he _ r fun z hz => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hz
    exact ⟨hmin z hz.1.2 (by omega), hz.1.1.2, hz.2⟩
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hz ⊢
    exact Finset.mem_image.mpr ⟨(z : ZMod x), natCast_mem_rowResidues hz.2 hz.1.2,
      ZMod.cast_natCast hex z⟩

/-- **For one target.** Let `x` be the least positive member, `x ≤ T < 3x`, and let the
fourfold word at `T` and the word with three copies of `T` and three of `T - x` fit the budget.
Then the prefix count through `T` is at most `x α + (T - 2x) β + M` for normalized ranks `α, β`
whose envelope at the sixfold corner is below `1/30` by `97/151250`, or else at most
`(M + 4) x / (3M)`. -/
theorem sixfold_count {S : AddSubmonoid ℕ} {n x T M : ℕ} (hxS : x ∈ S) (hx : 0 < x)
    (hmin : ∀ z ∈ S, 0 < z → x ≤ z) (hn : n ∉ S) (h420 : 420 ∣ n) (hxT : x ≤ T)
    (hT : T < 3 * x) (hfour : 4 * T + 1 ≤ n + x) (hsix : 3 * T + 3 * (T - x) + 1 ≤ n + x) :
    (∃ α β : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
      1 / 10 * α + sixfoldWidth * β ≤ 1 / 30 - 97 / 151250 ∧
      (semigroupPrefixCard S T : ℝ) ≤ x * α + ((T - 2 * x : ℕ) : ℝ) * β + M) ∨
    3 * M * semigroupPrefixCard S T ≤ (M + 4) * x := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  let W : Fin 6 → ℕ := ![T, T, T, T - x, T - x, T - x]
  let R := fun k => rowResidues S x (W k)
  have hW : ∑ k, W k = 3 * T + 3 * (T - x) := by
    rw [Fin.sum_univ_six]
    change T + T + T + (T - x) + (T - x) + (T - x) = _
    ring
  have hmiss := Shared.wordOmission S n x 6 W hn hxS hx (by rw [hW]; omega)
  obtain ⟨e, hex, he, hpre, -, -, hrank, hsize⟩ := Shared.kneserZModQuotient x 6 R
    (by norm_num) (fun k => ⟨0, zero_mem_rowResidues S x (W k)⟩)
  let π : ZMod x → ZMod e := ZMod.cast
  let I := (rowResidues S x T).image π
  let J := (rowResidues S x (T - x)).image π
  have hIJ : 3 * I.card + 3 * J.card + 2 ≤ e + 6 := by
    have h := hrank (n : ZMod x) hmiss
    rw [Fin.sum_univ_six] at h
    change I.card + I.card + I.card + J.card + J.card + J.card + 2 ≤ e + 6 at h
    omega
  have hI : (rowResidues S x T).card * e ≤ I.card * x := hsize 0
  have hJ₀ : 1 ≤ J.card := Finset.card_pos.mpr
    ⟨0, Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x _, ZMod.cast_zero⟩⟩
  have hJI : J.card ≤ I.card := Finset.card_le_card
    (Finset.image_subset_image (rowResidues_mono S x (Nat.sub_le T x)))
  have hJe : J.card ≤ e := by
    have : NeZero e := ⟨he.ne'⟩
    simpa [ZMod.card] using Finset.card_le_univ J
  have hen : ¬ e ∣ n := by
    intro h
    apply hmiss
    apply (hpre (n : ZMod x)).mpr
    rw [show ((n : ZMod x).cast : ZMod e) = (n : ZMod e) from ZMod.cast_natCast hex n,
      (ZMod.natCast_eq_zero_iff n e).mpr h]
    exact (OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨fun _ => 0,
      fun k => Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x _, ZMod.cast_zero⟩, by simp⟩
  obtain ⟨e₄, he₄, hex₄, -, -, h11, hcard₄⟩ := fourfoldWindowTopRank hxS hx hn h420 hfour
  have htop : 11 * (rowResidues S x T).card ≤ 3 * x := by
    have h := Nat.mul_le_mul_right (x / e₄) h11
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_div_cancel' hex₄] at h
    omega
  have hsplit : semigroupPrefixCard S T =
      semigroupPrefixCard S (T - x) + (rowResidues S x T).card := by
    rw [(Shared.projectedPrefixCard S x T hxS hx).1]
    unfold semigroupPrefixCard
    rw [← Finset.card_union_of_disjoint, ← Finset.filter_union]
    · congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Shared.mem_lastWindow]
      rw [and_congr_left_iff]
      intro
      omega
    · rw [Finset.disjoint_left]
      intro z h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_Icc, Shared.mem_lastWindow] at h₁ h₂
      omega
  have hshort := semigroupPrefixCard_le_labels (T := T - x) he hex hmin
  change semigroupPrefixCard S (T - x) ≤ J.card * ((T - x - x) / e + 1) at hshort
  by_cases hlarge : M < e
  · right
    have hq : (T - x - x) / e + 1 ≤ x / e := by
      have : (T - x - x) / e < x / e :=
        (Nat.div_lt_iff_lt_mul he).mpr (by rw [Nat.div_mul_cancel hex]; omega)
      omega
    have hIq : (rowResidues S x T).card ≤ I.card * (x / e) := by
      apply Nat.le_of_mul_le_mul_right _ he
      rwa [Nat.mul_assoc, Nat.div_mul_cancel hex]
    have hc : 3 * semigroupPrefixCard S T ≤ x + 4 * (x / e) := by
      have h₁ := Nat.mul_le_mul_left J.card hq
      have h₂ := Nat.mul_le_mul_right (x / e) hIJ
      have hex' := Nat.mul_div_cancel' hex
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h₂
      have h₃ : 3 * I.card * (x / e) = 3 * (I.card * (x / e)) := Nat.mul_assoc _ _ _
      have h₄ : 3 * J.card * (x / e) = 3 * (J.card * (x / e)) := Nat.mul_assoc _ _ _
      have h₅ : 6 * (x / e) = 4 * (x / e) + 2 * (x / e) := by ring
      omega
    have hMq : M * (x / e) ≤ x := by
      calc M * (x / e) ≤ e * (x / e) := Nat.mul_le_mul_right _ hlarge.le
        _ = x := Nat.mul_div_cancel' hex
    calc 3 * M * semigroupPrefixCard S T = M * (3 * semigroupPrefixCard S T) := by ring
      _ ≤ M * (x + 4 * (x / e)) := Nat.mul_le_mul_left M hc
      _ = M * x + 4 * (M * (x / e)) := by ring
      _ ≤ M * x + 4 * x := by omega
      _ = (M + 4) * x := by ring
  · left
    have he₀ : (0 : ℝ) < e := by exact_mod_cast he
    refine ⟨min (3 / 11) ((I.card : ℝ) / e), (J.card : ℝ) / e, le_min (by norm_num)
      (by positivity), (min_le_left _ _).trans (by norm_num), by positivity,
      (div_le_one he₀).mpr (by exact_mod_cast hJe), ?_, ?_⟩
    · by_cases hsmall : e ≤ 15
      · have hd : ¬ e ∣ 420 := fun h => hen (h.trans h420)
        have he' : e = 8 ∨ e = 9 ∨ e = 11 ∨ e = 13 := by
          interval_cases e <;> omega
        exact sixfold_small he' hJ₀ hJI (by omega)
      · refine (sixfold_large (by positivity) ?_).trans (by norm_num)
        rw [← add_div, div_le_iff₀ he₀]
        have : (3 : ℝ) * (I.card + J.card) + 2 ≤ e + 6 := by exact_mod_cast (by omega :
          3 * (I.card + J.card) + 2 ≤ e + 6)
        have : (16 : ℝ) ≤ e := by exact_mod_cast (by omega : 16 ≤ e)
        linarith
    · have hT₂ : ((rowResidues S x T).card : ℝ) ≤ x * min (3 / 11) ((I.card : ℝ) / e) := by
        rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg x)]
        refine le_min ?_ ?_
        · have : (11 : ℝ) * (rowResidues S x T).card ≤ 3 * x := by exact_mod_cast htop
          linarith
        · rw [mul_div_assoc', le_div_iff₀ he₀]
          have : ((rowResidues S x T).card : ℝ) * e ≤ I.card * x := by exact_mod_cast hI
          linarith
      have hdiv : (((T - x - x) / e : ℕ) : ℝ) ≤ ((T - x - x : ℕ) : ℝ) / e := Nat.cast_div_le
      have hJ : (semigroupPrefixCard S (T - x) : ℝ) ≤
          ((T - 2 * x : ℕ) : ℝ) * ((J.card : ℝ) / e) + M := by
        have h : (semigroupPrefixCard S (T - x) : ℝ) ≤
            J.card * ((((T - x - x) / e : ℕ) : ℝ) + 1) := by exact_mod_cast hshort
        rw [show T - 2 * x = T - x - x by omega]
        have hJM : (J.card : ℝ) ≤ M := by exact_mod_cast (by omega : J.card ≤ M)
        have hJ0 : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hdiv hJ0
        calc (semigroupPrefixCard S (T - x) : ℝ)
            ≤ J.card * ((((T - x - x) / e : ℕ) : ℝ)) + J.card := by linarith
          _ ≤ J.card * (((T - x - x : ℕ) : ℝ) / e) + M := by linarith
          _ = _ := by ring
      rw [hsplit, Nat.cast_add]
      linarith

/-- For `2/9 ≤ s ≤ 5/22 - 11/7500` and minimum scales `49/500` to `1/10`, the prefix
is at most `1/30`. -/
theorem scaled_sixfold {s : ℝ} (hs : 2 / 9 ≤ s) (hs' : s ≤ 18629 / 82500) :
    ScaledPrefixBound 420 s (1 / 30) (49 / 500) (1 / 10) := by
  refine Shared.scaledPrefixBound_of_profiles fun U S P a hP hS _ ha ha' hexcess => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have ha₀ : 0 < a := by linarith
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha₀
  have hgap : 0 < P s - a / 3 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (4 * a / (3 * (P s - a / 3))))
  have hM₀ : (0 : ℝ) < M := zero_lt_one.trans_le ((le_max_left _ _).trans hM.le)
  have hMbound : (M + 4 : ℝ) / (3 * M) * a < P s := by
    have h := (div_lt_iff₀ (by positivity)).mp ((le_max_right _ _).trans_lt hM)
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  let T (n : ℕ) := ⌊s * n⌋₊
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left
      hP.le_atTop
  have hL : Tendsto (fun n => ((T n : ℝ) - 2 * x n) / n) U (𝓝 (s - 2 * a)) := by
    simpa only [sub_div, mul_div_assoc] using hT.sub (hx.tendsto.const_mul 2)
  have hconst : Tendsto (fun n : ℕ => (M : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
  have hev : ∀ᶠ n : ℕ in U, 0 < n ∧ x n ≤ T n ∧ T n < 3 * x n ∧ 4 * T n + 1 ≤ n + x n ∧
      3 * T n + 3 * (T n - x n) + 1 ≤ n + x n := by
    have h₁ := (hT.sub hx.tendsto).eventually (lt_mem_nhds (show 0 < s - a by linarith))
    have h₂ := ((hx.tendsto.const_mul 3).sub hT).eventually
      (lt_mem_nhds (show 0 < 3 * a - s by linarith))
    have h₃ := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (hx.tendsto.sub (hT.const_mul 4))).eventually (lt_mem_nhds (show 0 < 1 + (a - 4 * s) by linarith))
    have h₄ := ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((hx.tendsto.const_mul 4).sub (hT.const_mul 6))).eventually
      (lt_mem_nhds (show 0 < 1 + (4 * a - 6 * s) by linarith))
    filter_upwards [h₁, h₂, h₃, h₄, hP.le_atTop (eventually_gt_atTop 0)] with n h₁ h₂ h₃ h₄ hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← sub_div, div_pos_iff_of_pos_right hn'] at h₁
    rw [← mul_div_assoc, ← sub_div, div_pos_iff_of_pos_right hn'] at h₂
    rw [← mul_div_assoc, ← sub_div, ← div_self hn'.ne', ← add_div,
      div_pos_iff_of_pos_right hn'] at h₃
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← div_self hn'.ne', ← add_div,
      div_pos_iff_of_pos_right hn'] at h₄
    have hxT : x n ≤ T n := by exact_mod_cast (show (x n : ℝ) ≤ T n by linarith)
    refine ⟨hn, hxT, by exact_mod_cast (show (T n : ℝ) < 3 * x n by linarith), ?_, ?_⟩
    · exact_mod_cast (show (4 * T n : ℝ) < n + x n by linarith)
    · have : 3 * T n + 3 * (T n - x n) < n + x n := by
        have hc : ((T n - x n : ℕ) : ℝ) = T n - x n := Nat.cast_sub hxT
        exact_mod_cast (show (3 * T n + 3 * (T n - x n : ℕ) : ℝ) < n + x n by
          push_cast [hc]; linarith)
      omega
  have hcases : ∀ᶠ n in U, (∃ α β : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
      1 / 10 * α + sixfoldWidth * β ≤ 1 / 30 - 97 / 151250 ∧
      (semigroupPrefixCard (S n) (T n) : ℝ) ≤ x n * α + ((T n - 2 * x n : ℕ) : ℝ) * β + M) ∨
      3 * M * semigroupPrefixCard (S n) (T n) ≤ (M + 4) * x n := by
    filter_upwards [hx.mem, hx.tendsto.eventually (lt_mem_nhds ha₀), hP.omits, h420, hev]
      with n hxS hxpos hno hdn hn
    obtain ⟨-, hxT, hT3, h4, h6⟩ := hn
    have hx₀ : 0 < x n := Nat.pos_of_ne_zero fun h => by simp [h] at hxpos
    exact sixfold_count hxS hx₀ (fun z hz hz₀ => Nat.sInf_le ⟨hz₀, hz⟩) hno hdn hxT hT3 h4 h6
  have h2x : ∀ᶠ n in U, 2 * x n ≤ T n := by
    filter_upwards [hL.eventually (lt_mem_nhds (show 0 < s - 2 * a by linarith)),
      hP.le_atTop (eventually_gt_atTop 0)] with n h hn
    rw [div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)] at h
    exact_mod_cast (show 2 * (x n : ℝ) ≤ T n by linarith)
  have hdens (n : ℕ) : prefixDensity (S n) n s = (semigroupPrefixCard (S n) (T n) : ℝ) / n := rfl
  rcases Ultrafilter.eventually_or.mp hcases with hsmall | hlarge
  · have hxb := hx.tendsto.eventually
      (gt_mem_nhds (show a < 1 / 10 + (97 / 151250 : ℝ) / 8 by linarith))
    have hLb := hL.eventually
      (gt_mem_nhds (show s - 2 * a < sixfoldWidth + (97 / 151250 : ℝ) / 8 by
      unfold sixfoldWidth; linarith))
    have hMb := hconst.eventually
      (gt_mem_nhds (show (0 : ℝ) < (97 / 151250 : ℝ) / 8 by positivity))
    have hle : P s ≤ 1 / 30 - (97 / 151250 : ℝ) / 2 := by
      refine le_of_tendsto (hP.tendsto s) ?_
      filter_upwards [hsmall, hxb, hLb, hMb, hev, h2x] with n hαβ hxn hLn hMn hevn h2xn
      obtain ⟨α, β, hα₀, hα₁, hβ₀, hβ₁, henv, hc⟩ := hαβ
      obtain ⟨hn, -⟩ := hevn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [hdens, div_le_iff₀ hn']
      rw [div_lt_iff₀ hn'] at hxn hLn hMn
      have hLc : ((T n - 2 * x n : ℕ) : ℝ) = T n - 2 * x n := by
        norm_num [Nat.cast_sub h2xn]
      rw [hLc] at hc
      have h₁ := mul_le_mul_of_nonneg_right hxn.le hα₀
      have h₂ := mul_le_mul_of_nonneg_right hLn.le hβ₀
      have h₃ := mul_le_mul_of_nonneg_right henv hn'.le
      have h₄ := mul_le_mul_of_nonneg_right hα₁ hn'.le
      have h₅ := mul_le_mul_of_nonneg_right hβ₁ hn'.le
      linarith
    linarith
  · have hle : P s ≤ (M + 4 : ℝ) / (3 * M) * a := by
      refine le_of_tendsto_of_tendsto (hP.tendsto s) (hx.tendsto.const_mul _) ?_
      filter_upwards [hlarge, hev] with n hc hevn
      obtain ⟨hn, -⟩ := hevn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [hdens, div_le_iff₀ hn', mul_div_assoc', div_mul_cancel₀ _ hn'.ne', div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      have : (3 * M * semigroupPrefixCard (S n) (T n) : ℝ) ≤ (M + 4) * x n := by
        exact_mod_cast hc
      linarith
    linarith

end Erdos361.Row19
