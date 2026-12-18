module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-! # Projected short donors of upper packing words -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

/-- A projected support covering the donor prefix at cutoff `s - 3a`. -/
def ShortUpperPackingSupport (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ)
    (a s : ℝ) (e k : ℕ) : Prop :=
  ∃ (T : ℕ → ℕ) (A : Finset (ZMod e)) (t : ℝ), s - 3 * a ≤ t ∧ A.card = k ∧
    Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
    (∀ᶠ n in U, e ∣ leastPositive (S n) ∧
      ∀ z ∈ S n, z ≤ T n → (z : ZMod e) ∈ A)

/-- A fixed projected support bounds the donor mass using its physical top. -/
theorem ShortUpperPackingSupport.mass_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s b : ℝ} {e k : ℕ} (h : ShortUpperPackingSupport U S a s e k)
    (hP : StandingProfile U S P a) (he : 0 < e) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ s - 3 * a) (hmass : P b = P (s - 3 * a)) :
    (e : ℝ) * P (s - 3 * a) ≤ k * (b - a) := by
  obtain ⟨T, A, t, ht, hcard, hT, hlabels⟩ := h
  let _ : NeZero e := ⟨he.ne'⟩
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hcount := Row3.window_layer hP hT (hlabels.mono fun _ hn => hn.2) ha hab (hb.trans ht)
  rw [hcard, hmass, hzero, sub_zero] at hcount
  simpa only [mul_comm (P (s - 3 * a))] using hcount

/-- The common unit-step rank ratio is `10/27` for surplus triples. -/
theorem ShortUpperPackingSupport.unitTriple_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s b : ℝ} {e k : ℕ} (h : ShortUpperPackingSupport U S a s e k)
    (hP : StandingProfile U S P a) (he : 9 ≤ e) (hk : 3 * k ≤ e + 1) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ s - 3 * a) (hmass : P b = P (s - 3 * a)) :
    P (s - 3 * a) ≤ 10 / 27 * (b - a) := by
  have he₀ : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have he' : (9 : ℝ) ≤ e := by exact_mod_cast he
  have hk' : (3 : ℝ) * k ≤ e + 1 := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ he₀
  have hrank := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 10 * e / 27 by linarith) (sub_nonneg.mpr hab)
  nlinarith [h.mass_le hP (by omega) ha hab hb hmass]

/-- A five-slot surplus has the stronger unit-step rank ratio `4/15`. -/
theorem ShortUpperPackingSupport.unitFive_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s b : ℝ} {e k : ℕ} (h : ShortUpperPackingSupport U S a s e k)
    (hP : StandingProfile U S P a) (he : 9 ≤ e) (hk : 5 * k ≤ e + 3) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ s - 3 * a) (hmass : P b = P (s - 3 * a)) :
    P (s - 3 * a) ≤ 4 / 15 * (b - a) := by
  have he₀ : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have he' : (9 : ℝ) ≤ e := by exact_mod_cast he
  have hk' : (5 : ℝ) * k ≤ e + 3 := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ he₀
  have hrank := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 4 * e / 15 by linarith) (sub_nonneg.mpr hab)
  nlinarith [h.mass_le hP (by omega) ha hab hb hmass]

/-- At an odd minimum, odd donor elements use one lift of each projected label modulo `2e`. -/
theorem ShortUpperPackingSupport.oddMass_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s b : ℝ} {e k : ℕ} (h : ShortUpperPackingSupport U S a s e k)
    (hP : StandingProfile U S P a) (he : 0 < e) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ s - 3 * a) (hmass : P b = P (s - 3 * a))
    (hmin : ∀ᶠ n in U, Odd (leastPositive (S n)))
    (hpar : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ ⌊(s - 3 * a) * n⌋₊ → Odd z) :
    (2 * (e : ℝ)) * P (s - 3 * a) ≤ k * (b - a) := by
  classical
  obtain ⟨T, A, t, ht, hcard, hT, hlabels⟩ := h
  obtain ⟨n, hn, hd, _⟩ := (hmin.and hlabels).exists
  have ho : Odd e := hn.of_dvd_nat hd
  let E := ZMod.chineseRemainder ho.coprime_two_left
  let Q : Finset (ZMod (2 * e)) := A.image fun x => E.symm (1, x)
  let _ : NeZero (2 * e) := ⟨by omega⟩
  have hQ : Q.card ≤ k := calc
    Q.card ≤ A.card := Finset.card_image_le
    _ = k := hcard
  have hcut (x : ℝ) (hx : 0 ≤ x) (hxt : x ≤ t) :
      Tendsto (fun n : ℕ => ((min ⌊x * n⌋₊ (T n) : ℕ) : ℝ) / n) U (𝓝 x) := by
    have hlim :=
      (tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hx))).min hT
    rw [min_eq_left hxt] at hlim
    refine hlim.congr fun n => ?_
    rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)]
  have hcount := Row3.layer_le_of_labels hP (hcut a ha (hab.trans (hb.trans ht)))
    (hcut b (ha.trans hab) (hb.trans ht)) Q (by
      filter_upwards [hlabels, hpar] with n hn hpn
      refine ⟨min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n))) le_rfl,
        fun z hz hz₀ hzm => ?_⟩
      have hze := hn.2 z hz (hzm.trans (min_le_right _ _))
      have hzo := hpn z hz (lt_of_le_of_lt (Nat.zero_le _) hz₀)
        (hzm.trans ((min_le_left _ _).trans
          (Nat.floor_mono (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n)))))
      have hz₂ : (z : ZMod 2) = 1 := by
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
        simpa [Nat.odd_iff] using hzo
      apply Finset.mem_image.mpr
      refine ⟨(z : ZMod e), hze, ?_⟩
      apply E.injective
      rw [E.apply_symm_apply, map_natCast]
      exact Prod.ext hz₂.symm rfl)
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  rw [hmass, hzero, sub_zero] at hcount
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hcount
  have hq : (Q.card : ℝ) ≤ k := by exact_mod_cast hQ
  have hl := hcount.trans (mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hab))
  simpa only [mul_comm (P (s - 3 * a))] using hl

end Erdos361.Row24
