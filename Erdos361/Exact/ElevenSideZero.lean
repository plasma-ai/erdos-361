module

public import Erdos361.Exact.ZeroLabel
import all Erdos361.Exact.ZeroRamps
import Erdos361.UpperBound.Anchors.A15.TripledQuotient
import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Rows.Row2.ZeroScale
import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile
import Erdos361.UpperBound.Rows.Row26.TripledEight
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Zero minimum scale on both sides of three tenths

If the last interval grows faster than four elevenths, the residues
at its top project to an order-eight quotient. The order-eight
comparison is strict even at the join with the interval.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Shared A15

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s : ℝ}

/-- Pair the last sample with the zero sample. More than four
elevenths of the residues in the last sample force order eight. -/
private theorem eleven_side_quotient {S : AddSubmonoid ℕ} {x n V : ℕ}
    (hn : n ∉ S) (h420 : 420 ∣ n) (hx : x ∈ S) (hx₀ : 0 < x)
    (hbudget : 3 * (0 + V) + 1 ≤ n + x)
    (hv : 4 / 11 * (x : ℝ) < (rowResidues S x V).card) :
    ActualTripledQuotient S n x 8 0 V ∧
      3 ≤ ((rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8)).card := by
  obtain ⟨e, hQ⟩ := exists_actualTripledQuotient hn hx hx₀ hbudget
  have hrecord := hQ
  obtain ⟨he₀, he, hmiss, haper, -⟩ := hQ
  have : NeZero x := ⟨hx₀.ne'⟩
  have : NeZero e := ⟨he₀.ne'⟩
  let π := (ZMod.castHom he (ZMod e)).toAddMonoidHom
  let X := (rowResidues S x 0).image π
  let Y := (rowResidues S x V).image π
  have hX : (0 : ZMod e) ∈ X :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, map_zero _⟩
  have hY : (0 : ZMod e) ∈ Y :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, map_zero _⟩
  change (n : ZMod e) ∉ tripled X Y at hmiss
  change Aperiodic (tripled X Y) at haper
  have hndvd : ¬ e ∣ 420 := by
    intro hd
    have hC : (0 : ZMod e) ∈ X + Y := Finset.mem_add.mpr ⟨0, hX, 0, hY, zero_add _⟩
    have h₂ : (0 : ZMod e) ∈ (X + Y) + (X + Y) :=
      Finset.mem_add.mpr ⟨0, hC, 0, hC, zero_add _⟩
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans h420)] at hmiss
    exact hmiss (Finset.mem_add.mpr ⟨0, h₂, 0, hC, zero_add _⟩)
  have hcard := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective he) (rowResidues S x V)
  simp only [ZMod.card] at hcard
  have hcy : (e : ℝ) * (rowResidues S x V).card ≤ (Y.card : ℝ) * x := by
    rw [mul_comm (e : ℝ)]
    exact_mod_cast hcard
  have hlarge : 4 * e < 11 * Y.card := by
    have h := mul_lt_mul_of_pos_left hv (show (0 : ℝ) < e by exact_mod_cast he₀)
    have h' : (4 * (e : ℝ)) * x < (11 * (Y.card : ℝ)) * x := by linarith only [h, hcy]
    exact_mod_cast (lt_of_mul_lt_mul_right h' (Nat.cast_nonneg x))
  obtain ⟨hr, hk⟩ := tripled_rank_bounds ⟨0, hX⟩ ⟨0, hY⟩ haper hmiss
  have hxpos := Finset.card_pos.mpr (show X.Nonempty from ⟨0, hX⟩)
  have he8 : e = 8 := by
    have h : e = 2 ∨ e = 5 ∨ e = 8 := by omega
    rcases h with rfl | rfl | h
    · exact (hndvd (by decide)).elim
    · exact (hndvd (by decide)).elim
    · exact h
  have hthree : 3 ≤ Y.card := by omega
  subst e
  exact ⟨hrecord, hthree⟩

/-- All full windows below the last have at most its density. The
initial remainder contributes at most one period. -/
private theorem eleven_side_window_cap {S : AddSubmonoid ℕ} {y G T : ℕ}
    (hy : y ∈ S) (hy₀ : 0 < y) (hGT : G ≤ T)
    (hcap : ((rowResidues S y T).card : ℝ) ≤ 4 / 11 * (y : ℝ)) :
    (semigroupPrefixCard S T : ℝ) ≤
      semigroupPrefixCard S G + (y : ℝ) + (4 / 11) * ((T : ℝ) - G) := by
  let k := (T - G) / y
  have hw : k * y ≤ T - G := Nat.div_mul_le_self _ _
  have hrem : T - G < k * y + y := by
    have h := Nat.lt_mul_div_succ (T - G) hy₀
    rwa [Nat.mul_succ, Nat.mul_comm y] at h
  have hrow (u : ℕ) (hu : u ≤ T) : ((rowResidues S y u).card : ℝ) ≤ 4 / 11 * (y : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card (rowResidues_mono S y hu))).trans hcap
  have h := Row2.finite_reverse (T := T) (k := k) (rate := 8 / 11) hy hy₀ (by omega)
    (fun i _ => by
      linarith only [hrow _ (Nat.sub_le T (i * y)), hrow _ (Nat.sub_le T ((k - 1 - i) * y))])
  have hleft : semigroupPrefixCard S (T - k * y) ≤ semigroupPrefixCard S G + y := by
    apply (Shared.semigroupPrefixCard_le_add S (by omega : G ≤ T - k * y)).trans
    omega
  have hleft' : (semigroupPrefixCard S (T - k * y) : ℝ) ≤ semigroupPrefixCard S G + (y : ℝ) :=
    by exact_mod_cast hleft
  have hw' : ((k * y : ℕ) : ℝ) + G ≤ T := by
    exact_mod_cast (show k * y + G ≤ T by omega)
  linarith only [h, hleft', hw']

/-- Equality on the left reaches three tenths from below. -/
theorem eleven_side_zero_left (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 83 / 280 < s) (hu : s < 3 / 10) (hm : P s = (3 * s - 3 / 10) / 11) :
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s :=
  zero_eleven_left hP hS hl hu.le hm.ge

/-- On the right, including the endpoint, the growth since three
tenths is at most four elevenths. Thus equality holds there too. -/
theorem eleven_side_zero_right (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 3 / 10 < s) (hu : s ≤ 43 / 140) (hm : P s = (4 * s - 3 / 5) / 11) :
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s := by
  apply zero_eleven_full hP hS _ (by linarith)
  by_contra! hsmall
  let x (n : ℕ) := leastPositive (S n)
  let V (n : ℕ) := ⌊s * n⌋₊
  let G (n : ℕ) := ⌊(3 / 10 : ℝ) * n⌋₊
  have hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by linarith)))
  have hG : Tendsto (fun n => (G n : ℝ) / n) U (𝓝 (3 / 10)) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by norm_num)))
  have hup := ((hP.tendsto (3 / 10)).add hP.scale).add ((hV.sub hG).const_mul (4 / 11 : ℝ))
  have hgap := (hP.tendsto s).sub hup
  have hpos : 0 < P s - (P (3 / 10) + 0 + 4 / 11 * (s - 3 / 10)) := by linarith
  have hbig : ∀ᶠ n in U, 4 / 11 * (x n : ℝ) < (rowResidues (S n) (x n) (V n)).card := by
    filter_upwards [hS, hgap.eventually (lt_mem_nhds hpos)] with n hn h
    by_contra! hcap
    have hGV : G n ≤ V n := Nat.floor_mono (mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg n))
    have hf := eleven_side_window_cap (Row2.leastPositive_mem hn.2) hn.2 hGV hcap
    apply (sub_pos.mp h).not_ge
    unfold prefixDensity
    rw [← sub_div, ← mul_div_assoc, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hf (Nat.cast_nonneg n)
  have hbud : ∀ᶠ n in U, 3 * (0 + V n) + 1 ≤ n + x n := by
    filter_upwards [hS] with n hn
    have hf : (V n : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    have hle : 3 * V n ≤ n := by
      exact_mod_cast (show 3 * (V n : ℝ) ≤ n by
        linarith [mul_le_mul_of_nonneg_right (show s ≤ 1 / 3 by linarith) (Nat.cast_nonneg n)])
    exact Nat.add_le_add (by simpa using hle) hn.2
  have hQ := ((hP.omits.and hS).and (hbud.and hbig)).mono fun n h =>
    eleven_side_quotient h.1.1 h.1.2.1 (Row2.leastPositive_mem h.1.2.2) h.1.2.2 h.2.1 h.2.2
  obtain ⟨b, X, Y, hX, hY, hmiss, haper, hlabels⟩ :=
    exists_fixed_tripled_labels (x := x) (T := fun _ => 0) (V := V) (hQ.mono fun _ h => h.1)
  obtain ⟨n, hn, -, -, -, hYn⟩ := (hQ.and hlabels).exists
  have hr := hn.2
  rw [hYn] at hr
  let Q : Row20.ActualOrderEightPair U S s :=
    ⟨fun _ => 0, V, b, X, Y, hX, hY, hmiss, haper, by omega, hV, hlabels,
      hbud.mono (fun _ h => ⟨Nat.zero_le _, h⟩), hbig.mono (fun n h => by
        have hle := mul_le_mul_of_nonneg_right (by norm_num : (179 / 500 : ℝ) ≤ 4 / 11)
          (Nat.cast_nonneg (x n))
        exact (hle.trans_lt h).trans_le (le_add_of_nonneg_left (Nat.cast_nonneg _)))⟩
  have h := Row26.profile_le_of_orderEight Q hP (hS.mono fun _ h => h.1)
    (hS.mono fun _ h => h.2) (by norm_num) hl hu le_rfl
  linarith

end Erdos361.Reciprocal
