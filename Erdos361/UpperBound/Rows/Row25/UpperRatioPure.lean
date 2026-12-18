module

public import Erdos361.UpperBound.Rows.Row25.HighWords
import Erdos361.UpperBound.Rows.Row0.PairForced
import Erdos361.UpperBound.Rows.Row0.GapVacancies
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Erdos361.UpperBound.Rows.Row3.PurePower
import Erdos361.UpperBound.Rows.T2.ProjectedPower
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Physical pure words in the upper ratio band

A surplus above the diverging-order rate freezes the quotient. A coarse
word reaching the target then has a physical cost. When the total vacancy
is less than half a period, any forced word works. When the vacancy is
larger, Kneser can force a word with a pair paying for the vacancy once.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row25

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The rank, omission, and physical costs carried by one fixed quotient. -/
structure UpperPureWitness (a Y t z β : ℝ) (h e : ℕ) (B : Finset (ZMod e)) (b : ZMod e) : Prop where
  order_pos : 0 < e
  order_omits : ¬ e ∣ 4620
  zero : 0 ∈ B
  target : ∃ n : ℕ, 4620 ∣ n ∧ (n : ZMod e) = b
  omits : b ∉ h • B
  rate : (e : ℝ) * β < B.card
  rank : h * (B.card - 1) + 2 ≤ e
  rank_even : Even h → h * (B.card - 1) + 2 + high_fixedPoints e ≤ e
  growth : ∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1)
  packing : z * e ≤ B.card * min Y (t - a)
  forced : ∀ H : ℕ, 0 < H → b ∈ H • B → (B.card : ℝ) * Y - e * z < Y / 2 →
    1 ≤ (H : ℝ) * (t - Y + ((B.card : ℝ) * Y - e * z))
  paired : e < B.card + h * (B.card - 1) → (B.card : ℝ) * Y - e * z < Y →
    1 ≤ ((h : ℝ) + 1) * (t - Y) + h * ((B.card : ℝ) * Y - e * z)

/-- The limb of a pure-word comparison above the growing-order rate. -/
theorem exists_upperPureWitness (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    {y : ℕ → ℕ} {Y t β : ℝ} {h : ℕ} (hy : IsActualPeriod U S y Y) (ht : a ≤ t)
    (htY : Y ≤ t) (hh : 0 < h) (hβ : 1 ≤ h * β) (hfit : (h : ℝ) * t ≤ 1 + Y)
    (hlarge : β * Y < windowMass P Y t) :
    ∃ (e : ℕ) (B : Finset (ZMod e)) (b : ZMod e),
      UpperPureWitness a Y t (windowMass P Y t) β h e B b := by
  classical
  obtain ⟨e, T, b, w, B, he, hD, hrate, hr, hodd, heven, h0, hw, hmiss, hgrow, hT, hz, hfix⟩ :=
    Row3.exists_powerIndexOn hP hy hdiv (by decide) hh hβ (hy.pos.le.trans htY) hfit hlarge
  let _ : NeZero e := ⟨he.ne'⟩
  have hr₀ : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hmul : h * (B.card - 1) + h = h * B.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hr₀]
  have hTgt := hfix.mono fun _ hn => hn.1
  have hfix' := hfix.mono fun _ hn =>
    And.intro hn.2.1 (And.intro hn.2.2.1 (And.intro hn.2.2.2.1 hn.2.2.2.2.1))
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hpack := high_window_le_of_support hP ha hy.pos.le ht hT
    (hfix'.mono fun _ hn => hn.2.2)
  have hbB : b ∉ B := fun hb => hmiss (by
    simpa using Row3.natCast_mul_mem_nsmul h0 hb (i := 1) hh)
  have hforced := Row0.forced_cost_of_reserve hP hy he hT htY hz hfix' hTgt h0 hbB
    (fee := 0) (v := fun _ => 0) (by simp) (Eventually.of_forall fun _ => by positivity)
  refine ⟨e, B, b, he, hD, h0, (hdiv.and hTgt).exists, hmiss, hrate, by omega, ?_, hgrow, hpack,
    (fun H hH hhit hgap => by simpa using hforced.2 hH hhit (by simpa using hgap)), ?_⟩
  · intro hev
    unfold high_fixedPoints
    rcases Nat.mod_two_eq_zero_or_one e with hp | hp
    · have := heven hev hp
      omega
    · have := hodd hev hp
      omega
  · intro hroom hgap
    exact Row0.forced_pair_cost_of_growth hP hy he hh hT hz hfix' hTgt hw
      (hfix.mono fun _ hn => hn.2.2.2.2.2) (hgrow h le_rfl hh) hroom hgap

/-- A surplus and an upper rank rate leave a strict vacancy bound. -/
theorem upperPure_deficit_lt {e r : ℕ} {Y z β γ : ℝ} (he : 0 < e) (hY : 0 ≤ Y)
    (hlarge : β * Y < z) (hr : (r : ℝ) - e * β ≤ γ) :
    (r : ℝ) * Y - e * z < γ * Y := by
  have heR : 0 < (e : ℝ) := Nat.cast_pos.mpr he
  have h₁ := mul_lt_mul_of_pos_left hlarge heR
  have h₂ := mul_le_mul_of_nonneg_right hr hY
  nlinarith only [h₁, h₂]

/-- If a longer power omits the target, its own stabilizer quotient has
at least the projected rank required by packing and satisfies Kneser and reflection. -/
def PowerHit (e r H : ℕ) : Prop :=
  ∀ d : Fin (e + 1), 0 < d.val → d.val ∣ e → ¬ d.val ∣ 4620 →
    ∀ m : Fin (e + 1), 1 ≤ m.val → r * d.val ≤ m.val * e →
      d.val < H * (m.val - 1) + 2 + (if Even H then high_fixedPoints d.val else 0)

instance (e r H : ℕ) : Decidable (PowerHit e r H) := by
  unfold PowerHit
  infer_instance

/-- The checked divisor and rank conditions force the target in a longer power. -/
theorem power_hit_of_checks {e H n : ℕ} [NeZero e] {B : Finset (ZMod e)}
    (h0 : (0 : ZMod e) ∈ B) (hn : 4620 ∣ n) (hH : 0 < H)
    (hcheck : PowerHit e B.card H) : (n : ZMod e) ∈ H • B := by
  classical
  by_contra hmiss
  obtain ⟨d, hde, hd, hpre, haper, -, hrank, hpack⟩ :=
    kneserZModQuotient e H (fun _ => B) hH (fun _ => ⟨0, h0⟩)
  let _ : NeZero d := ⟨hd.ne'⟩
  let C := B.image (ZMod.cast : ZMod e → ZMod d)
  have hC0 : (0 : ZMod d) ∈ C := Finset.mem_image.mpr ⟨0, h0, ZMod.cast_zero⟩
  have hCap : Aperiodic (H • C) := by simpa only [T2.constant_sumFinset] using haper
  have hCmiss : (n : ZMod d) ∉ H • C := by
    rw [← T2.constant_sumFinset, ← ZMod.cast_natCast hde n]
    exact mt (hpre (n : ZMod e)).mpr (by simpa only [T2.constant_sumFinset] using hmiss)
  have hdo : ¬ d ∣ 4620 := fun h => hCmiss (by
    rw [(ZMod.natCast_eq_zero_iff n d).mpr (h.trans hn)]
    simpa only [nsmul_zero] using Finset.nsmul_mem_nsmul (n := H) hC0)
  have hdE := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne e)) hde
  have hrC : 1 ≤ C.card := Finset.card_pos.mpr ⟨0, hC0⟩
  have hmC : C.card ≤ d := by simpa only [ZMod.card] using Finset.card_le_univ C
  have hpC : B.card * d ≤ C.card * e := hpack ⟨0, hH⟩
  have htest := hcheck ⟨d, by omega⟩ hd hde hdo ⟨C.card, by omega⟩ hrC hpC
  have hmul : H * (C.card - 1) + H = H * C.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hrC]
  have hK : H * C.card + 2 ≤ d + H := by
    simpa [C, nsmul_eq_mul] using hrank (n : ZMod e)
      (by simpa only [T2.constant_sumFinset] using hmiss)
  change d < H * (C.card - 1) + 2 + (if Even H then high_fixedPoints d else 0) at htest
  split_ifs at htest with hev
  · have hE := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4620).trans hn)
    have hh := high_halfRank (h := H) (k := 0) hE hC0 hC0
      (by simpa using hCap) (by simpa using hCmiss) (by
        obtain ⟨m, hm⟩ := hev
        omega)
    have hs : 2 * (H / 2) = H := by have := Nat.even_iff.mp hev; omega
    simp only [Nat.zero_div, zero_mul, add_zero] at hh
    rw [Nat.mul_add, ← Nat.mul_assoc, hs] at hh
    omega
  · omega

/-- The target is nonzero, and its representative is divisible by the appropriate gcd. -/
theorem UpperPureWitness.target_gcd {Y t z β : ℝ} {h e : ℕ} [NeZero e]
    {B : Finset (ZMod e)} {b : ZMod e} (W : UpperPureWitness a Y t z β h e B b) :
    b ≠ 0 ∧ Nat.gcd 4620 e ∣ b.val := by
  have hb : b ≠ 0 := fun hb => W.omits (by
    rw [hb]
    simpa only [nsmul_zero] using Finset.nsmul_mem_nsmul (n := h) W.zero)
  obtain ⟨n, hd, hbn⟩ := W.target
  exact ⟨hb, by
    rw [← hbn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr ((Nat.gcd_dvd_left _ _).trans hd)⟩

/-- At order eight any nonzero label gives the compatible target within five copies.
At order nine six copies suffice. -/
theorem high_eight_or_nine_hit {e H : ℕ} {B : Finset (ZMod e)} {b : ZMod e}
    (h0 : (0 : ZMod e) ∈ B) (hr : 1 < B.card) (hb : b ≠ 0)
    (hdiv : Nat.gcd 4620 e ∣ b.val)
    (he : (e = 8 ∧ 5 ≤ H) ∨ (e = 9 ∧ 6 ≤ H)) : b ∈ H • B := by
  classical
  have hex : (B.erase 0).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0]; omega)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨hx0, hxB⟩ := Finset.mem_erase.mp hx
  rcases he with ⟨rfl, hH⟩ | ⟨rfl, hH⟩
  · have key : ∀ x b : ZMod 8, x ≠ 0 → b ≠ 0 → 4 ∣ b.val →
        ∃ i : Fin 6, (i.val : ZMod 8) * x = b := by decide
    obtain ⟨i, hi⟩ := key x b hx0 hb (by simpa [show Nat.gcd 4620 8 = 4 by decide] using hdiv)
    exact hi ▸ Row3.natCast_mul_mem_nsmul h0 hxB (by omega)
  · have key : ∀ x b : ZMod 9, x ≠ 0 → b ≠ 0 → 3 ∣ b.val →
        ∃ i : Fin 7, (i.val : ZMod 9) * x = b := by decide
    obtain ⟨i, hi⟩ := key x b hx0 hb (by simpa [show Nat.gcd 4620 9 = 3 by decide] using hdiv)
    exact hi ▸ Row3.natCast_mul_mem_nsmul h0 hxB (by omega)

private theorem five_small_cases {e r : ℕ} (he : 0 < e) (hD : ¬ e ∣ 4620)
    (hr : 1 ≤ r) (hsurplus : e < 5 * r) (hrank : 5 * (r - 1) + 2 ≤ e)
    (hroom : r + 5 * (r - 1) ≤ e) :
    (e = 8 ∧ r = 2) ∨ (e = 9 ∧ r = 2) ∨ (e = 13 ∧ r = 3) ∨ (e = 19 ∧ r = 4) := by
  have hr' : r < 5 := by omega
  have he' : e < 20 := by omega
  have check : ∀ e : Fin 20, ∀ r : Fin 5,
      0 < e.val → ¬ e.val ∣ 4620 → 1 ≤ r.val → e.val < 5 * r.val →
      5 * (r.val - 1) + 2 ≤ e.val → r.val + 5 * (r.val - 1) ≤ e.val →
      (e.val = 8 ∧ r.val = 2) ∨ (e.val = 9 ∧ r.val = 2) ∨ (e.val = 13 ∧ r.val = 3) ∨
        (e.val = 19 ∧ r.val = 4) := by decide +kernel
  exact check ⟨e, he'⟩ ⟨r, hr'⟩ he hD hr hsurplus hrank hroom

/-- Five copies cap the window by one fifth of its period. -/
theorem upperRatio_fivefold (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    {y : ℕ → ℕ} {Y t : ℝ} (hy : IsActualPeriod U S y Y) (hta : a ≤ t) (htY : Y ≤ t)
    (hfit : 5 * t ≤ 1 + Y) (honset : 6 * (t - Y) + 3 * Y ≤ 1) :
    windowMass P Y t ≤ Y / 5 := by
  by_contra! hbad
  let z := windowMass P Y t
  have hbad' : (1 / 5 : ℝ) * Y < z := by linarith
  obtain ⟨e, B, b, W⟩ := exists_upperPureWitness hP hdiv hy hta htY
    (h := 5) (β := 1 / 5) (by decide) (by norm_num) hfit hbad'
  let _ : NeZero e := ⟨W.order_pos.ne'⟩
  have hr₀ : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, W.zero⟩
  have hr := W.rank
  have hrmul : 5 * (B.card - 1) + 5 = 5 * B.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hr₀]
  have hrate := W.rate
  have hsurplus : e < 5 * B.card := by
    exact_mod_cast (show (e : ℝ) < 5 * (B.card : ℝ) by linarith only [hrate])
  have hrReal : (5 : ℝ) * (B.card : ℝ) ≤ e + 3 := by
    exact_mod_cast (show 5 * B.card ≤ e + 3 by omega)
  have hgap := upperPure_deficit_lt W.order_pos hy.pos.le hbad'
    (show (B.card : ℝ) - e * (1 / 5 : ℝ) ≤ 3 / 5 by linarith only [hrReal])
  by_cases hroom : e < B.card + 5 * (B.card - 1)
  · have hhit := W.paired hroom (by linarith [hy.pos])
    norm_num at hhit
    linarith only [hhit, hgap, honset]
  obtain ⟨hb, hβ⟩ := W.target_gcd
  have hcases := five_small_cases W.order_pos W.order_omits hr₀ hsurplus hr (by omega)
  have hsmall : (B.card : ℝ) * Y - e * z < (2 / 5 : ℝ) * Y := by
    apply upperPure_deficit_lt W.order_pos hy.pos.le hbad'
    rcases hcases with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;>
      norm_num [hc]
  have hhit : b ∈ 6 • B := by
    rcases hcases with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · exact False.elim (W.omits (high_eight_or_nine_hit W.zero (by omega) hb hβ (by decide)))
    · exact high_eight_or_nine_hit W.zero (by omega) hb hβ (by decide)
    · obtain ⟨n, hd, hbn⟩ := W.target
      rw [← hbn]
      exact power_hit_of_checks W.zero hd (by decide) (by rw [hc]; decide +kernel)
    · obtain ⟨n, hd, hbn⟩ := W.target
      rw [← hbn]
      exact power_hit_of_checks W.zero hd (by decide) (by rw [hc]; decide +kernel)
  have hphys := W.forced 6 (by decide) hhit (by linarith [hy.pos])
  norm_num at hphys
  linarith only [hphys, hsmall, honset, hy.pos]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem six_small_cases {e r : ℕ} (he : 0 < e) (hD : ¬ e ∣ 4620) (hr : 1 ≤ r)
    (hsurplus : e < 6 * r) (hrank : 6 * (r - 1) + 2 + high_fixedPoints e ≤ e)
    (hroom : r + 6 * (r - 1) ≤ e) :
    (e = 9 ∧ r = 2) ∨ (e = 16 ∧ r = 3) ∨ (e = 17 ∧ r = 3) ∨
      (e = 23 ∧ r = 4) ∨ (e = 29 ∧ r = 5) := by
  have hr' : r < 6 := by omega
  have he' : e < 30 := by omega
  have check : ∀ e : Fin 30, ∀ r : Fin 6,
      0 < e.val → ¬ e.val ∣ 4620 → 1 ≤ r.val → e.val < 6 * r.val →
      6 * (r.val - 1) + 2 + high_fixedPoints e.val ≤ e.val →
      r.val + 6 * (r.val - 1) ≤ e.val →
      (e.val = 9 ∧ r.val = 2) ∨ (e.val = 16 ∧ r.val = 3) ∨ (e.val = 17 ∧ r.val = 3) ∨
        (e.val = 23 ∧ r.val = 4) ∨ (e.val = 29 ∧ r.val = 5) := by
    intro e r
    unfold high_fixedPoints
    fin_cases e <;> fin_cases r <;> decide +kernel
  exact check ⟨e, he'⟩ ⟨r, hr'⟩ he hD hr hsurplus hrank hroom

/-- Six copies cap the window by one sixth of its period. The two onset
inequalities handle the general pair and the five exceptional orders. -/
theorem upperRatio_sixfold (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    {y : ℕ → ℕ} {Y t : ℝ} (hy : IsActualPeriod U S y Y) (hta : a ≤ t) (htY : Y ≤ t)
    (hfit : 6 * t ≤ 1 + Y) (honset₇ : 7 * (t - Y) + 3 * Y ≤ 1)
    (honset₈ : 8 * (t - 2 * Y / 3) ≤ 1) : windowMass P Y t ≤ Y / 6 := by
  by_contra! hbad
  let z := windowMass P Y t
  have hbad' : (1 / 6 : ℝ) * Y < z := by linarith
  obtain ⟨e, B, b, W⟩ := exists_upperPureWitness hP hdiv hy hta htY
    (h := 6) (β := 1 / 6) (by decide) (by norm_num) hfit hbad'
  let _ : NeZero e := ⟨W.order_pos.ne'⟩
  have hr₀ : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, W.zero⟩
  have hr := W.rank_even (by decide)
  have hrmul : 6 * (B.card - 1) + 6 = 6 * B.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hr₀]
  have hmod : e % 2 < 2 := Nat.mod_lt _ (by decide)
  have hrate := W.rate
  have hsurplus : e < 6 * B.card := by
    exact_mod_cast (show (e : ℝ) < 6 * (B.card : ℝ) by linarith only [hrate])
  have hrReal : (6 : ℝ) * (B.card : ℝ) ≤ e + 3 := by
    unfold high_fixedPoints at hr
    exact_mod_cast (show 6 * B.card ≤ e + 3 by omega)
  have hgap := upperPure_deficit_lt W.order_pos hy.pos.le hbad'
    (show (B.card : ℝ) - e * (1 / 6 : ℝ) ≤ 1 / 2 by linarith only [hrReal])
  by_cases hroom : e < B.card + 6 * (B.card - 1)
  · have hhit := W.paired hroom (by linarith [hy.pos])
    norm_num at hhit
    linarith only [hhit, hgap, honset₇]
  have hcases := six_small_cases W.order_pos W.order_omits hr₀ hsurplus hr (by omega)
  rcases hcases with ⟨rfl, hc⟩ | hcases
  · have ⟨hb, hβ⟩ := W.target_gcd
    exact W.omits (high_eight_or_nine_hit W.zero (by omega) hb hβ (by decide))
  have hsmall : (B.card : ℝ) * Y - e * z < (1 / 3 : ℝ) * Y := by
    apply upperPure_deficit_lt W.order_pos hy.pos.le hbad'
    rcases hcases with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;>
      norm_num [hc]
  have hcheck : PowerHit e B.card 8 := by
    rcases hcases with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;>
      rw [hc] <;> decide +kernel
  obtain ⟨n, hd, hbn⟩ := W.target
  have hhit : b ∈ 8 • B := hbn ▸ power_hit_of_checks W.zero hd (by decide) hcheck
  have hphys := W.forced 8 (by decide) hhit (by linarith [hy.pos])
  norm_num at hphys
  linarith only [hphys, hsmall, honset₈]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seven_small_cases {e r : ℕ} (he : 0 < e) (hD : ¬ e ∣ 4620) (hr : 1 ≤ r)
    (hsurplus : 5 * e < 32 * r) (hrank : 7 * (r - 1) + 2 ≤ e) :
    (e = 9 ∧ r = 2) ∨ (32 * r ≤ 5 * e + 16 ∧ PowerHit e r 8) ∨
      (32 * r ≤ 5 * e + 6 ∧ PowerHit e r 9) := by
  have he' : e < 54 := by omega
  have hr' : r < 9 := by omega
  have check : ∀ e : Fin 54, ∀ r : Fin 9,
      0 < e.val → ¬ e.val ∣ 4620 → 1 ≤ r.val → 5 * e.val < 32 * r.val →
      7 * (r.val - 1) + 2 ≤ e.val →
      (e.val = 9 ∧ r.val = 2) ∨ (32 * r.val ≤ 5 * e.val + 16 ∧ PowerHit e.val r.val 8) ∨
        (32 * r.val ≤ 5 * e.val + 6 ∧ PowerHit e.val r.val 9) := by decide +kernel
  exact check ⟨e, he'⟩ ⟨r, hr'⟩ he hD hr hsurplus hrank

/-- The coarser sevenfold row needed at the lower end of the upper ratio band. -/
theorem upperRatio_sevenfold (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    {y : ℕ → ℕ} {Y t : ℝ} (hy : IsActualPeriod U S y Y) (hta : a ≤ t) (htY : Y ≤ t)
    (hfit : 7 * t ≤ 1 + Y) (honset₈ : 8 * (t - Y / 2) ≤ 1)
    (honset₉ : 9 * (t - Y + (3 / 16) * Y) ≤ 1) : windowMass P Y t ≤ (5 / 32) * Y := by
  by_contra! hbad
  let z := windowMass P Y t
  obtain ⟨e, B, b, W⟩ := exists_upperPureWitness hP hdiv hy hta htY
    (h := 7) (β := 5 / 32) (by decide) (by norm_num) hfit hbad
  let _ : NeZero e := ⟨W.order_pos.ne'⟩
  have hr₀ : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, W.zero⟩
  have hrate := W.rate
  have hsurplus : 5 * e < 32 * B.card := by
    exact_mod_cast (show (5 : ℝ) * e < 32 * (B.card : ℝ) by linarith only [hrate])
  rcases seven_small_cases W.order_pos W.order_omits hr₀ hsurplus W.rank with
    ⟨rfl, hc⟩ | ⟨hr, hcheck⟩ | ⟨hr, hcheck⟩
  · have ⟨hb, hβ⟩ := W.target_gcd
    exact W.omits (high_eight_or_nine_hit W.zero (by omega) hb hβ (by decide))
  · have hr' : (32 : ℝ) * B.card ≤ 5 * e + 16 := by exact_mod_cast hr
    have hgap := upperPure_deficit_lt W.order_pos hy.pos.le hbad
      (show (B.card : ℝ) - e * (5 / 32 : ℝ) ≤ 1 / 2 by linarith only [hr'])
    obtain ⟨n, hd, hbn⟩ := W.target
    have hhit : b ∈ 8 • B := hbn ▸ power_hit_of_checks W.zero hd (by decide) hcheck
    have hphys := W.forced 8 (by decide) hhit (by linarith only [hgap])
    norm_num at hphys
    linarith only [hphys, hgap, honset₈]
  · have hr' : (32 : ℝ) * B.card ≤ 5 * e + 6 := by exact_mod_cast hr
    have hgap := upperPure_deficit_lt W.order_pos hy.pos.le hbad
      (show (B.card : ℝ) - e * (5 / 32 : ℝ) ≤ 3 / 16 by linarith only [hr'])
    obtain ⟨n, hd, hbn⟩ := W.target
    have hhit : b ∈ 9 • B := hbn ▸ power_hit_of_checks W.zero hd (by decide) hcheck
    have hphys := W.forced 9 (by decide) hhit (by linarith [hy.pos])
    norm_num at hphys
    linarith only [hphys, hgap, honset₉]

end Erdos361.Row25
