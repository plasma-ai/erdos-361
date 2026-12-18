module

public import Erdos361.Certificates.Row3Caps.Sound
public import Erdos361.UpperBound.Shared.KneserQuotient
public import Erdos361.UpperBound.Shared.Scaled
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Erdos361.Certificates.Row3Caps.Cover
import Erdos361.UpperBound.Anchors.A1.Labels
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Row 3: the layer bounds of the power caps

The caps of range C bound the window mass `Z_Y(t)` at arity `h` by `β Y`, with
`β = 1/6, 37/250, 13/100, 23/200` at `h = 6, 7, 8, 9`, for actual steps of scale `Y ≥ 1/25` on
multiples of `60060` with excess `P(c) > μ`, `c = 67/220`, `μ = 3/55`, and `a ≥ 1/25`.
Monotonicity moves a violation to `t = (1 + Y)/h`, and `exists_powerIndex` fixes an order `e`,
a projection `B ∋ 0` of `j > e β` labels and the deficit `s = j Y - e Z < δ Y`, `δ = j - e β`.

A chain of `Erdos361/Certificates/Row3Caps/` cuts `[1/25, c]` into segments. Below `t` the window
counts a segment by the `j` labels of `B` (`window_layer`). Above, `A1.pair_tail` fills `r B`
and `A1.worst_tail` fills `r B` without `r w` from heights linear in `Y` and `s`, which the
chain bounds at `Y = 1/25`; Kneser's bound `|r B| ≥ min(r, h)(j - 1) + 1` counts the filled
labels, and `A1.layer_le_card` counts the segment by the others. The segments total at most
`μ`, against the excess. Every case `(e, j)` outside the support cases of
`Certificates.Row3Caps.supports` has a chain (`caps_chain`), so a violation leaves a support
case, or at `h = 6` an order above `45` (`exists_supportIndex`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared A1
open Certificates.Row3Caps (Seg SegHolds ChainHolds segCount delta beta supports last gap caps_chain
  val_delta val_beta6 val_beta7 val_beta8 val_beta9)

/-- **Counting a layer by labels.** Let the members of `S n` in `(El n, Em n]` have labels in `Q`
modulo `e`, with `El n / n → l` and `Em n / n → m`. Then `(P(m) - P(l)) e ≤ |Q| (m - l)`. -/
theorem layer_le_of_labels {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a l m : ℝ}
    {e : ℕ} [NeZero e] (hP : StandingProfile U S P a) {El Em : ℕ → ℕ}
    (hEl : Tendsto (fun n => (El n : ℝ) / n) U (𝓝 l))
    (hEm : Tendsto (fun n => (Em n : ℝ) / n) U (𝓝 m)) (Q : Finset (ZMod e))
    (hQ : ∀ᶠ n : ℕ in U, El n ≤ Em n ∧ ∀ z ∈ S n, El n < z → z ≤ Em n → (z : ZMod e) ∈ Q) :
    (P m - P l) * e ≤ Q.card * (m - l) := by
  classical
  have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ), (e : ℝ) * ((semigroupPrefixCard (S n) (Em n) : ℝ) -
      semigroupPrefixCard (S n) (El n)) ≤ Q.card * (((Em n : ℝ) - El n) + e) := by
    filter_upwards [hQ] with n hn
    obtain ⟨hle, hlab⟩ := hn
    rw [semigroupPrefixCard_eq_add (S n) hle, Nat.cast_add, add_sub_cancel_left]
    have hmaps : ∀ z ∈ (Finset.Ioc (El n) (Em n)).filter (· ∈ S n), (z : ZMod e) ∈ Q := by
      intro z hz
      obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
      exact hlab z hzS (Finset.mem_Ioc.mp hzI).1 (Finset.mem_Ioc.mp hzI).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, Finset.mul_sum]
    -- Each label has at most `(Em - El)/e + 1` members in the layer.
    have hlabel (r : ZMod e) : (e : ℝ) * (((Finset.Ioc (El n) (Em n)).filter (· ∈ S n)).filter
        fun z : ℕ => (z : ZMod e) = r).card ≤ ((Em n : ℝ) - El n) + e := by
      have h := mul_card_le_of_modEq (A := (El n : ℤ) + 1) (B := Em n)
        (F := ((Finset.Ioc (El n) (Em n)).filter (· ∈ S n)).filter
          fun z : ℕ => (z : ZMod e) = r) (e := e) (fun z hz => by
          obtain ⟨hz, -⟩ := Finset.mem_filter.mp hz
          have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hz).1
          constructor <;> omega)
        fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
          ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm)
      have h' : (((e : ℤ) * (((Finset.Ioc (El n) (Em n)).filter (· ∈ S n)).filter
          fun z : ℕ => (z : ZMod e) = r).card : ℤ) : ℝ) ≤
          ((max 0 ((Em n : ℤ) - (El n + 1) + e) : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      have hle' : ((El n : ℕ) : ℝ) ≤ Em n := by exact_mod_cast hle
      exact h'.trans (max_le (by linarith) (by linarith))
    calc ∑ r ∈ Q, (e : ℝ) * (((Finset.Ioc (El n) (Em n)).filter (· ∈ S n)).filter
          fun z : ℕ => (z : ZMod e) = r).card
        ≤ ∑ _r ∈ Q, (((Em n : ℝ) - El n) + e) := Finset.sum_le_sum fun r _ => hlabel r
      _ = Q.card * (((Em n : ℝ) - El n) + e) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hPm := profileAlongCutoffs U S P hP.toIsProfile Em m hEm
  have hPl := profileAlongCutoffs U S P hP.toIsProfile El l hEl
  have hconst : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
  have hlim := le_of_eventually_le_div (tendsto_mul_div (e : ℝ) (tendsto_sub_div hPm hPl))
    (tendsto_mul_div (Q.card : ℝ) (tendsto_add_div (tendsto_sub_div hEm hEl) hconst)) hbound
  linarith

/-- **The window layer.** Members through `T n` have labels in `B`, so for `0 ≤ l ≤ m ≤ t` the
layer `(l n, m n]` has `(P(m) - P(l)) e ≤ |B| (m - l)`. -/
theorem window_layer {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t l m : ℝ}
    {T : ℕ → ℕ} {e : ℕ} [NeZero e] {B : Finset (ZMod e)} (hP : StandingProfile U S P a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hlab : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ B) (hl : 0 ≤ l) (hlm : l ≤ m)
    (hmt : m ≤ t) : (P m - P l) * e ≤ B.card * (m - l) := by
  have hcut (x : ℝ) (hx : 0 ≤ x) (hxt : x ≤ t) :
      Tendsto (fun n : ℕ => ((min ⌊x * n⌋₊ (T n) : ℕ) : ℝ) / n) U (𝓝 x) := by
    have h := (tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall (abs_floor_sub_le hx))).min hT
    rw [min_eq_left hxt] at h
    refine h.congr fun n => ?_
    rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)]
  refine layer_le_of_labels hP (hcut l hl (hlm.trans hmt)) (hcut m (hl.trans hlm) hmt) B ?_
  filter_upwards [hlab] with n hn
  exact ⟨min_le_min (Nat.floor_le_floor (mul_le_mul_of_nonneg_right hlm (Nat.cast_nonneg n)))
    le_rfl, fun z hz _ hzm => hn z hz (hzm.trans (min_le_right _ _))⟩


/-- Kneser's growth `k |B| ≤ |k B| + k - 1` for `k ≤ h` gives `|r B| ≥ min(r, h)(|B| - 1) + 1`. -/
theorem card_nsmul_ge {e h : ℕ} {B : Finset (ZMod e)} (h0 : (0 : ZMod e) ∈ B) (hh : 1 ≤ h)
    (hgrow : ∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1)) {r : ℕ} (hr : 1 ≤ r) :
    min r h * (B.card - 1) + 1 ≤ (r • B).card := by
  have hk := hgrow (min r h) (min_le_right _ _) (le_min hr hh)
  have hsub := Finset.card_le_card (Finset.nsmul_subset_nsmul_right h0 (min_le_left r h))
  have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hm : min r h * B.card = min r h * (B.card - 1) + min r h := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hpos]
  have hr' : 1 ≤ min r h := le_min hr hh
  omega

/-- **One layer of a chain.** At a violation `β Y < Z_Y((1 + Y)/h)` with `Y ≥ 1/25`, each checked
segment from `prev ≥ 1/25` to its top counts at most `segCount` labels. -/
theorem capSegment_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a Y : ℝ}
    {y T : ℕ → ℕ} {h e : ℕ} [NeZero e] {b w : ZMod e} {B : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (hY : 1 / 25 ≤ Y) (hh : 1 ≤ h)
    (hβ : (e : ℝ) * (beta h).val < B.card)
    (hviol : ((beta h).val : ℝ) * Y < windowMass P Y ((1 + Y) / h))
    (h0B : (0 : ZMod e) ∈ B) (hwB : w ∈ B)
    (hgrow : ∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1))
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 ((1 + Y) / h)))
    (hz : Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U
      (𝓝 (windowMass P Y ((1 + Y) / h))))
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y))
    (hfix : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < y n ∧ y n ∈ S n ∧ e ∣ y n ∧
      (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B ∧
      ∀ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤ windowHoles (S n) (y n) e (T n) w)
    {prev : ℚ} {s : Seg} (hprev : 1 / 25 ≤ prev) (hs : SegHolds h e B.card prev s) :
    (P s.top.val - P prev) * e ≤ segCount h e B.card s * ((s.top.val : ℝ) - prev) := by
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hl := hP.le_atTop
  have hY0 : (0 : ℝ) < Y := by linarith
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hprev' := (Rat.cast_le (K := ℝ)).mpr hprev
  push_cast at hprev'
  set z := windowMass P Y ((1 + Y) / h) with hzdef
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b := hfix.mono fun _ h => h.1
  have hfix4 : ∀ᶠ n : ℕ in U, 0 < y n ∧ y n ∈ S n ∧ e ∣ y n ∧
      (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B :=
    hfix.mono fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hfix5 := hfix.mono fun _ h => h.2
  rcases s with ⟨top, kind, r, m⟩
  obtain ⟨hpt, hk⟩ := hs
  dsimp only at hpt
  dsimp only at hk
  dsimp only
  have hpt' := (Rat.cast_le (K := ℝ)).mpr hpt
  -- The excess over the cap: `δ = j - e β` and `j Y - e z < δ Y`.
  generalize hδq : (delta h e B.card).val = δ at hk
  have hδ : (δ : ℝ) = B.card - e * (beta h).val := by
    have hβq : (e : ℚ) * (beta h).val < B.card :=
      (Rat.cast_lt (K := ℝ)).mp (by push_cast; exact hβ)
    have hnonneg : (0 : ℚ) ≤ B.card - e * (beta h).val := by linarith
    rw [← hδq, val_delta, max_eq_left hnonneg]
    push_cast
    ring
  have hsY : (B.card : ℝ) * Y - e * z < δ * Y := by
    rw [hδ]
    have := mul_lt_mul_of_pos_left hviol he'
    linarith
  -- A filled set `F` with `|F| ≥ c` from height `H` counts the segment by `e - c` labels.
  have hlayer (F : Finset (ZMod e)) (H : ℝ) (c : ℕ) (hc : c ≤ F.card)
      (htail : ∀ᶠ n : ℕ in U, ∀ y' : ℕ, (y' : ZMod e) ∈ F → H * n ≤ y' → y' ∈ S n)
      (htop : (top.val : ℝ) ≤ 1 - H) (hH : 0 ≤ H) :
      (P top.val - P prev) * e ≤ ((e - c : ℕ) : ℝ) * ((top.val : ℝ) - prev) := by
    have h₁ := layer_le_card hP hb (g := 1 - H) (htail.mono fun n hn y' hy' hyH =>
      hn y' hy' (by rwa [sub_sub_cancel] at hyH)) (by linarith) hpt' (by linarith) htop
    rw [card_filter_sub_notMem] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact_mod_cast Nat.sub_le_sub_left hc e
  match kind, hk with
  | 0, hk =>
    -- The window: members through `T n` have labels in `B`.
    have hlab : ∀ᶠ n : ℕ in U, ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ B := by
      filter_upwards [hfix4] with n hn z hz hzT
      obtain ⟨-, -, hdvd, hBn⟩ := hn
      rw [← hBn]
      exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hz hzT, ZMod.cast_natCast hdvd z⟩
    have hk' := (Rat.cast_le (K := ℝ)).mpr hk
    push_cast at hk'
    have htop : (top.val : ℝ) ≤ (1 + Y) / h :=
      hk'.trans (div_le_div_of_nonneg_right (by linarith) hh'.le)
    exact window_layer hP hT hlab (by linarith) hpt' htop
  | 1, hk =>
    -- Pair tails of depth `r` from `m` pairs.
    obtain ⟨hm, hr, hδm, hslope, htop⟩ := hk
    obtain ⟨Hq, hHq⟩ : ∃ Hq : ℚ,
        Hq = max ((r : ℚ) * ((1 + 1 / 25) / h + 1 / 25 * δ) - r * (1 / 25)) 0 := ⟨_, rfl⟩
    have hHq₁ : (r : ℚ) * ((1 + 1 / 25) / h + 1 / 25 * δ) - r * (1 / 25) ≤ Hq := by
      rw [hHq]
      exact le_max_left _ _
    have hHq₀ : (0 : ℚ) ≤ Hq := by
      rw [hHq]
      exact le_max_right _ _
    have htop₁ : top.val + Hq ≤ 1 := by
      rw [hHq]
      exact htop
    have hδm' := (Rat.cast_le (K := ℝ)).mpr hδm
    have hslope' := (Rat.cast_le (K := ℝ)).mpr hslope
    have hHq₁' := (Rat.cast_le (K := ℝ)).mpr hHq₁
    have hHq₀' := (Rat.cast_le (K := ℝ)).mpr hHq₀
    have htop' := (Rat.cast_le (K := ℝ)).mpr htop₁
    push_cast at hδm' hslope' hHq₁' hHq₀' htop'
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hr' : (2 * m : ℝ) ≤ r := by exact_mod_cast hr
    have hr0 : (0 : ℝ) < r := by linarith
    have hmY : Y < 2 * m * (Y - 2 * (B.card * Y - e * z)) := by
      have h₁ := mul_lt_mul_of_pos_left hsY (by linarith : (0 : ℝ) < 4 * m)
      have h₂ := mul_le_mul_of_nonneg_right hδm' hY0.le
      linarith
    have hHY : ((2 * m + (r - 2 * m) : ℕ) : ℝ) * ((1 + Y) / h - Y + (B.card * Y - e * z)) <
        Hq := by
      rw [show 2 * m + (r - 2 * m) = r by omega]
      have h₁ := mul_lt_mul_of_pos_left hsY hr0
      have h₂ : Y * (1 / h - 1 + δ) ≤ 1 / 25 * (1 / h - 1 + δ) :=
        mul_le_mul_of_nonpos_right hY (by linarith)
      have h₃ := mul_le_mul_of_nonneg_left h₂ hr0.le
      have e₁ : (r : ℝ) * ((1 + Y) / h - Y + (B.card * Y - e * z)) = r * (1 / h) +
          r * (Y * (1 / h - 1 + δ)) + (r * (B.card * Y - e * z) - r * (δ * Y)) := by ring
      have e₂ : (r : ℝ) * ((1 + 1 / 25) / h + 1 / 25 * δ) - r * (1 / 25) =
          r * (1 / h) + r * (1 / 25 * (1 / h - 1 + δ)) := by ring
      rw [e₁]
      rw [e₂] at hHq₁'
      linarith
    have htail := pair_tail he hl hT hy hz hfix4 hmY hHY
    rw [show 2 * m + (r - 2 * m) = r by omega] at htail
    exact hlayer _ _ _ (card_nsmul_ge h0B hh hgrow (r := r) (by omega)) htail (by linarith)
      hHq₀'
  | 2, hk =>
    -- Tails of depth `r` avoiding the label with the most holes.
    obtain ⟨hr, hδ2, hslope, htop⟩ := hk
    obtain ⟨Hq, hHq⟩ : ∃ Hq : ℚ, Hq = max ((r : ℚ) * ((1 + 1 / 25) / h) +
        ((r - 1 : ℕ) : ℚ) * (δ * (1 / 25)) - r * (1 / 25)) 0 := ⟨_, rfl⟩
    have hHq₁ : (r : ℚ) * ((1 + 1 / 25) / h) + ((r - 1 : ℕ) : ℚ) * (δ * (1 / 25)) -
        r * (1 / 25) ≤ Hq := by
      rw [hHq]
      exact le_max_left _ _
    have hHq₀ : (0 : ℚ) ≤ Hq := by
      rw [hHq]
      exact le_max_right _ _
    have htop₁ : top.val + Hq ≤ 1 := by
      rw [hHq]
      exact htop
    have hr1 : 1 ≤ r := by omega
    have hδ2' := (Rat.cast_le (K := ℝ)).mpr hδ2
    have hslope' := (Rat.cast_le (K := ℝ)).mpr hslope
    have hHq₁' := (Rat.cast_le (K := ℝ)).mpr hHq₁
    have hHq₀' := (Rat.cast_le (K := ℝ)).mpr hHq₀
    have htop' := (Rat.cast_le (K := ℝ)).mpr htop₁
    push_cast [Nat.cast_sub hr1] at hδ2' hslope' hHq₁' hHq₀' htop'
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hsY2 : 2 * ((B.card : ℝ) * Y - e * z) < Y := by
      have := mul_le_mul_of_nonneg_right hδ2' hY0.le
      linarith
    have hHY : (r : ℝ) * ((1 + Y) / h - Y) + ((r : ℝ) - 1) * (B.card * Y - e * z) < Hq := by
      have h₁ := mul_lt_mul_of_pos_left hsY (by linarith : (0 : ℝ) < r - 1)
      have h₂ : Y * (r / h - r + (r - 1) * δ) ≤ 1 / 25 * (r / h - r + (r - 1) * δ) :=
        mul_le_mul_of_nonpos_right hY (by linarith)
      have e₁ : (r : ℝ) * ((1 + Y) / h - Y) + ((r : ℝ) - 1) * (B.card * Y - e * z) =
          r * (1 / h) + Y * (r / h - r + (r - 1) * δ) +
            ((r - 1) * (B.card * Y - e * z) - (r - 1) * (δ * Y)) := by ring
      have e₂ : (r : ℝ) * ((1 + 1 / 25) / h) + (r - 1) * (δ * (1 / 25)) - r * (1 / 25) =
          r * (1 / h) + 1 / 25 * (r / h - r + (r - 1) * δ) := by ring
      rw [e₁]
      rw [e₂] at hHq₁'
      linarith
    have htail := worst_tail he hl hwB hT hy hz hfix5 hsY2 hr hHY
    have hc' : min r h * (B.card - 1) ≤ ((r • B).erase (r • w)).card := by
      rw [Finset.card_erase_of_mem (Finset.nsmul_mem_nsmul hwB)]
      have := card_nsmul_ge h0B hh hgrow hr1
      omega
    exact hlayer _ _ _ hc' htail (by linarith) hHq₀'
  | k + 3, hk => exact (hk : False).elim

/-- The rank bounds of `exists_powerIndex` as `h (j - 1) + gap h e ≤ e`. -/
theorem rank_gap {h e j : ℕ} (hj : 1 ≤ j) (hrank : h * j + 2 ≤ e + h)
    (hodd : Even h → e % 2 = 1 → h * j + 3 ≤ e + h)
    (heven : Even h → e % 2 = 0 → h * j + 4 ≤ e + h) : h * (j - 1) + gap h e ≤ e := by
  have hm : h * j = h * (j - 1) + h := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hj]
  unfold gap
  rcases Nat.mod_two_eq_zero_or_one h with hh | hh <;>
    rcases Nat.mod_two_eq_zero_or_one e with he | he <;>
    rw [show Nat.mod h 2 = h % 2 from rfl, show Nat.mod e 2 = e % 2 from rfl, hh, he]
  · have := heven (Nat.even_iff.mpr hh) he
    show h * (j - 1) + 4 ≤ e
    omega
  · have := hodd (Nat.even_iff.mpr hh) he
    show h * (j - 1) + 3 ≤ e
    omega
  · show h * (j - 1) + 2 ≤ e
    omega
  · show h * (j - 1) + 2 ≤ e
    omega

/-- **The support cases of the caps**. Let the window mass at `t`
modulo an actual step `y` of scale `Y ≥ 1/25` exceed `β Y` at arity `6 ≤ h ≤ 9`, `β` the density
of `Certificates.Row3Caps.beta`, with `h t ≤ 1 + Y`, on multiples of `60060`, at scale
`a ≥ 1/25` with excess `P(67/220) > 3/55`. Then the index of `exists_powerIndex` at
`t = (1 + Y)/h` is a support case `(e, |B|)` of `Certificates.Row3Caps.supports`, or `h = 6` and
`e > 45`: every other case has a chain of layers (`caps_chain`), which bounds `P(67/220)` by
`3/55`. -/
theorem exists_supportIndex {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y : ℕ → ℕ} {a Y t : ℝ} {h : ℕ} (hP : StandingProfile U S P a) (ha : 1 / 25 ≤ a)
    (hy : IsActualPeriod U S y Y) (hY : 1 / 25 ≤ Y) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    (hexcess : 3 / 55 < P (67 / 220)) (hh₀ : 6 ≤ h) (hh₁ : h ≤ 9)
    (hbudget : h * t ≤ 1 + Y) (hviol : ((beta h).val : ℝ) * Y < windowMass P Y t) :
    ∃ (e : ℕ) (T : ℕ → ℕ) (b w : ZMod e) (B : Finset (ZMod e)), 0 < e ∧ ¬ e ∣ 60060 ∧
      ((e, B.card) ∈ supports h ∨ h = 6 ∧ 45 < e) ∧
      (e : ℝ) * (beta h).val < B.card ∧ h * B.card + 2 ≤ e + h ∧
      (Even h → e % 2 = 1 → h * B.card + 3 ≤ e + h) ∧
      (Even h → e % 2 = 0 → h * B.card + 4 ≤ e + h) ∧
      (0 : ZMod e) ∈ B ∧ w ∈ B ∧ b ∉ h • B ∧
      (∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1)) ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 ((1 + Y) / h)) ∧
      Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U
        (𝓝 (windowMass P Y ((1 + Y) / h))) ∧
      ((beta h).val : ℝ) * Y < windowMass P Y ((1 + Y) / h) ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < y n ∧ y n ∈ S n ∧ e ∣ y n ∧
        (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B ∧
        ∀ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤ windowHoles (S n) (y n) e (T n) w := by
  classical
  have hh : 1 ≤ h := by omega
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hβ1 : 1 ≤ (h : ℝ) * (beta h).val := by
    interval_cases h
    · rw [val_beta6]
      norm_num
    · rw [val_beta7]
      norm_num
    · rw [val_beta8]
      norm_num
    · rw [val_beta9]
      norm_num
  -- The violation holds at `t = (1 + Y)/h`, since the window mass is monotone.
  have hle : t ≤ (1 + Y) / h := by
    rw [le_div_iff₀ hh']
    linarith
  have hviol' : ((beta h).val : ℝ) * Y < windowMass P Y ((1 + Y) / h) :=
    hviol.trans_le ((windowMassBounds U S P y Y hP.toIsProfile hy).1 hle)
  obtain ⟨e, T, b, w, B, he0, hdvd, hβ, hrank, hodd, heven, h0B, hwB, hbB, hgrow, hT, hz, hfix⟩ :=
    exists_powerIndex hP hy h60060 hh hβ1 (div_nonneg (by linarith) hh'.le)
      (mul_div_cancel₀ (1 + Y) hh'.ne').le hviol'
  refine ⟨e, T, b, w, B, he0, hdvd, ?_, hβ, hrank, hodd, heven, h0B, hwB, hbB, hgrow, hT, hz,
    hviol', hfix⟩
  have : NeZero e := ⟨he0.ne'⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  by_contra hsupp
  push Not at hsupp
  obtain ⟨hsupp, h6⟩ := hsupp
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0B⟩
  -- Outside the support cases the order is at most `last h`.
  have hlast : e ≤ last h := by
    have hr : (h : ℝ) * B.card + 2 ≤ e + h := by exact_mod_cast hrank
    interval_cases h
    · exact h6 rfl
    · show e ≤ 138
      rw [val_beta7] at hβ
      push_cast at hβ
      by_contra hc
      have : (139 : ℝ) ≤ e := by exact_mod_cast (not_le.mp hc)
      push_cast at hr
      linarith
    · show e ≤ 124
      have h3 : 8 * B.card + 3 ≤ e + 8 := by
        rcases Nat.mod_two_eq_zero_or_one e with he2 | he2
        · have := heven ⟨4, rfl⟩ he2
          omega
        · exact hodd ⟨4, rfl⟩ he2
      have h3' : (8 : ℝ) * B.card + 3 ≤ e + 8 := by exact_mod_cast h3
      rw [val_beta8] at hβ
      push_cast at hβ
      by_contra hc
      have : (125 : ℝ) ≤ e := by exact_mod_cast (not_le.mp hc)
      linarith
    · show e ≤ 199
      rw [val_beta9] at hβ
      push_cast at hβ
      by_contra hc
      have : (200 : ℝ) ≤ e := by exact_mod_cast (not_le.mp hc)
      push_cast at hr
      linarith
  have hβq : (e : ℚ) * (beta h).val < B.card :=
    (Rat.cast_lt (K := ℝ)).mp (by push_cast; exact hβ)
  obtain ⟨chain, hchain⟩ :=
    caps_chain hh₀ hh₁ hlast hdvd hβq hj (rank_gap hj hrank hodd heven) hsupp
  -- The layers of a chain total at most `3 e/55`.
  have key : ∀ (segs : List Seg) (prev total : ℚ), 1 / 25 ≤ prev → P prev * e ≤ total →
      ChainHolds h e B.card prev total segs → P (67 / 220) ≤ 3 / 55 := by
    intro segs
    induction segs with
    | nil =>
      intro prev total _ hPt hc
      obtain ⟨rfl, htot⟩ := hc
      have htot' := (Rat.cast_le (K := ℝ)).mpr htot
      push_cast at htot' hPt
      by_contra hcon
      have := mul_lt_mul_of_pos_right (not_le.mp hcon) he'
      linarith
    | cons s rest ih =>
      intro prev total hprev hPt hc
      obtain ⟨hs, hrest⟩ := hc
      have hseg := capSegment_le hP hY hh hβ hviol' h0B hwB hgrow hT hz hy.tendsto hfix hprev hs
      have hle : prev ≤ s.top.val := hs.1
      refine ih s.top.val _ (hprev.trans hle) ?_ hrest
      push_cast
      linarith
  have hzero : P (1 / 25) = 0 := profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ ha
  have := key chain (1 / 25) 0 le_rfl (by push_cast; rw [hzero]; simp) hchain
  linarith

end Erdos361.Row3
