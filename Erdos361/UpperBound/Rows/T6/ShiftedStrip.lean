module

public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Primes
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shifted centered strips and projected pair budgets -/

@[expose] public section

open Filter Topology

namespace Erdos361.T6

open Shared

/-- Positive profile mass in a closed strip gives a sequence of physical members
whose limiting scale lies in the strip. -/
theorem memberInPositiveStrip {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile U S P) {lo hi : ℝ} (hlo : 0 ≤ lo) (hmass : P lo < P hi) :
    ∃ (z : ℕ → ℕ) (ζ : ℝ), (∀ᶠ n in U, z n ∈ S n) ∧
      Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ) ∧ lo ≤ ζ ∧ ζ ≤ hi := by
  classical
  have horder : lo ≤ hi := le_of_not_ge fun h => hmass.not_ge (profile_monotone hP h)
  have hhi := hlo.trans horder
  have hd := ((hP.tendsto hi).sub (hP.tendsto lo)).eventually (lt_mem_nhds (sub_pos.mpr hmass))
  have hmember : ∀ᶠ n : ℕ in (U : Filter ℕ), ∃ z : ℕ,
      z ∈ S n ∧ lo ≤ (z : ℝ) / n ∧ (z : ℝ) / n ≤ hi := by
    filter_upwards [hd, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hfloor : ⌊lo * n⌋₊ ≤ ⌊hi * n⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right horder hn'.le)
    have hcard : semigroupPrefixCard (S n) ⌊lo * n⌋₊ < semigroupPrefixCard (S n) ⌊hi * n⌋₊ := by
      exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp (sub_pos.mp hn))
    rw [semigroupPrefixCard_eq_add (S n) hfloor] at hcard
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < ((Finset.Ioc ⌊lo * n⌋₊ ⌊hi * n⌋₊).filter
      (· ∈ S n)).card by omega)
    obtain ⟨⟨hzlo, hzhi⟩, hzS⟩ := Finset.mem_filter.mp hz
      |>.imp Finset.mem_Ioc.mp id
    refine ⟨z, hzS, (le_div_iff₀ hn').mpr ?_, (div_le_iff₀ hn').mpr ?_⟩
    · apply (Nat.lt_floor_add_one (lo * n)).le.trans
      exact_mod_cast Nat.succ_le_of_lt hzlo
    · have h : (z : ℝ) ≤ ⌊hi * n⌋₊ := by exact_mod_cast hzhi
      exact h.trans (Nat.floor_le (mul_nonneg hhi hn'.le))
  let z (n : ℕ) := if h : ∃ z : ℕ, z ∈ S n ∧ lo ≤ (z : ℝ) / n ∧ (z : ℝ) / n ≤ hi
    then Classical.choose h else 0
  have hz : ∀ᶠ n : ℕ in (U : Filter ℕ), z n ∈ S n ∧ lo ≤ (z n : ℝ) / n ∧ (z n : ℝ) / n ≤ hi := by
    filter_upwards [hmember] with n hn
    simpa [z, hn] using Classical.choose_spec hn
  obtain ⟨ζ, hζlo, hζhi, hζ⟩ := boundedTendsto U (fun n => (z n : ℝ) / n) lo hi
    (hz.mono fun _ hn => hn.2)
  exact ⟨z, ζ, hz.mono (fun _ hn => hn.1), hζ, hζlo, hζhi⟩

/-- A centered strip has mass at most its radius when adding a fixed number of minimum
elements to a word from the strip gives the omitted target. -/
theorem shiftedCenteredStrip {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a ρ : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    {h j : ℕ} (hh : 2 ≤ h) (hρ : 0 ≤ ρ)
    (hlo : 0 ≤ (1 - (j : ℝ) * a) / (h : ℝ) - ρ) :
    P ((1 - (j : ℝ) * a) / (h : ℝ) + ρ) - P ((1 - (j : ℝ) * a) / (h : ℝ) - ρ) ≤ ρ := by
  let center : ℝ := (1 - (j : ℝ) * a) / (h : ℝ)
  change P (center + ρ) - P (center - ρ) ≤ ρ
  by_contra! hmass
  obtain ⟨z, ζ, hz, hζ, hζlo, hζhi⟩ := memberInPositiveStrip hP.toIsProfile (lo := center - ρ)
    (hi := center + ρ) hlo (by linarith)
  let c : Fin (h + 1) → ℝ := Fin.lastCases ((j : ℝ) * a) (fun _ => center)
  let R : Fin (h + 1) → ℝ := Fin.lastCases 0 (fun _ => ρ)
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hh0 : (h : ℝ) ≠ 0 := by linarith
  have hc : ∑ i, c i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp [c, center, nsmul_eq_mul]
    field_simp
    ring
  have hR : ∑ i, R i = (h : ℝ) * ρ := by
    rw [Fin.sum_univ_castSucc]
    simp [R, nsmul_eq_mul]
  have hR0 (i : Fin (h + 1)) : 0 ≤ R i := by
    refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [R, hρ]
  have hRsum (i : Fin (h + 1)) : 2 * R i ≤ ∑ k, R k := by
    rw [hR]
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simpa [R] using (mul_nonneg (Nat.cast_nonneg h) hρ)
    · simpa [R] using mul_le_mul_of_nonneg_right hh' hρ
  have hy := leastPositive_actualPeriod hP ha
  have hwit (i : Fin (h + 1)) : ∃ (w : ℕ → ℕ) (ξ : ℝ), (∀ᶠ n in U, w n ∈ S n) ∧
      Tendsto (fun n => (w n : ℝ) / n) U (𝓝 ξ) ∧ c i - R i ≤ ξ ∧ ξ ≤ c i + R i := by
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · refine ⟨fun n => j * leastPositive (S n), (j : ℝ) * a, ?_, ?_, ?_, ?_⟩
      · exact hy.mem.mono fun n hn => by simpa [nsmul_eq_mul] using (S n).nsmul_mem hn j
      · simpa only [Nat.cast_mul, mul_div_assoc] using hy.tendsto.const_mul (j : ℝ)
      · simp [c, R]
      · simp [c, R]
    · exact ⟨z, ζ, hz, hζ, by simpa [c, R] using hζlo, by simpa [c, R] using hζhi⟩
  have hcap := reciprocalStrips U S P a (h + 1) c R hP (by omega) hc hR0 hRsum hwit
  rw [hR, Fin.sum_univ_castSucc] at hcap
  simp [c, R, nsmul_eq_mul] at hcap
  nlinarith [mul_pos (show (0 : ℝ) < h by linarith) (sub_pos.mpr hmass)]

/-- An ordinary projected pair gate extends to a pair over its word budget. The excess
charge is halved for distinct shifted windows by trimming the lower cutoff in a centered strip. -/
theorem shiftedPairGap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s rate : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    {h i j : ℕ} (hh : 2 ≤ h) (hij : i ≤ j) (hs : 0 ≤ s) (hbudget : (h : ℝ) * s ≤ 1)
    (hgate : ∀ u v : ℝ, 0 ≤ u → u ≤ s → 0 ≤ v → v ≤ s → (h : ℝ) * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ rate * a) :
    windowMass P a (s - (i : ℝ) * a) + windowMass P a (s - (j : ℝ) * a) ≤
      rate * a + max 0 (s - (i : ℝ) * a + (s - (j : ℝ) * a) - (1 + a) / (h : ℝ)) /
        (if i = j then (1 : ℝ) else 2) := by
  let u := s - (i : ℝ) * a
  let v := s - (j : ℝ) * a
  let b := (1 + a) / (h : ℝ)
  change windowMass P a u + windowMass P a v ≤
    rate * a + max 0 (u + v - b) / (if i = j then (1 : ℝ) else 2)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hus : u ≤ s := sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) ha.le)
  have hvs : v ≤ s := sub_le_self _ (mul_nonneg (Nat.cast_nonneg j) ha.le)
  have hsb : s ≤ b := (le_div_iff₀ hh0).mpr (by linarith)
  have gate {x y : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) (hy : 0 ≤ y) (hys : y ≤ s) (hb : x + y ≤ b) :=
    hgate x y hx hxs hy hys (by have := (le_div_iff₀ hh0).mp hb; simpa [mul_comm] using this)
  have hgrowth {x y : ℝ} (hxy : x ≤ y) : windowMass P a y - windowMass P a x ≤ P y - P x := by
    have hmono := profile_monotone hP.toIsProfile (sub_le_sub_right hxy a)
    unfold windowMass
    linarith
  by_cases hfit : u + v ≤ b
  · have hzero (x : ℝ) (hx : x ≤ 0) : windowMass P a x = windowMass P a 0 := by
      unfold windowMass
      rw [profile_of_nonpos hP.toIsProfile hx, profile_of_nonpos hP.toIsProfile (by linarith : x - a ≤ 0),
        profile_of_nonpos hP.toIsProfile (by norm_num : (0 : ℝ) ≤ 0),
        profile_of_nonpos hP.toIsProfile (by linarith : 0 - a ≤ 0)]
    have hmaxx (x : ℝ) : windowMass P a (max 0 x) = windowMass P a x := by
      rcases le_total x 0 with hx | hx
      · rw [max_eq_left hx, hzero x hx]
      · rw [max_eq_right hx]
    have hfit' : max 0 u + max 0 v ≤ b := by
      rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
      · simp [max_eq_left hu, max_eq_left hv]
        linarith
      · simp [max_eq_left hu, max_eq_right hv]
        exact hvs.trans hsb
      · simp [max_eq_right hu, max_eq_left hv]
        exact hus.trans hsb
      · simpa [max_eq_right hu, max_eq_right hv] using hfit
    have hcap := gate (le_max_left 0 u) (max_le hs hus) (le_max_left 0 v) (max_le hs hvs) hfit'
    rw [hmaxx u, hmaxx v] at hcap
    simpa [max_eq_left (sub_nonpos.mpr hfit)] using hcap
  · let δ := u + v - b
    have hδ : 0 < δ := sub_pos.mpr (lt_of_not_ge hfit)
    rw [max_eq_right hδ.le]
    by_cases heq : i = j
    · have huv : u = v := by subst j; rfl
      let w := u - δ / 2
      have hwb : w + w = b := by dsimp [w, δ]; linarith
      have hw0 : 0 ≤ w := by linarith
      have hwu : w ≤ u := by dsimp [w]; linarith
      have hcap := gate hw0 (hwu.trans hus) hw0 (hwu.trans hus) hwb.le
      have hlocal := (hgrowth hwu).trans (profile_sub_le hP.toIsProfile hwu)
      rw [ite_eq_left heq, div_one, ← huv]
      dsimp [w] at hlocal
      linarith
    · have hcut : 0 ≤ v - δ := by dsimp [δ]; linarith
      have hu0 : 0 ≤ u := by linarith
      have hstep : v - δ ≤ v := by linarith
      have hcap := gate hu0 hus hcut (hstep.trans hvs) (by dsimp [δ]; linarith)
      let j' := h * (j - i) - 1
      have hpos : 1 ≤ h * (j - i) := by
        exact Nat.mul_pos (by omega) (by omega)
      have hcast : (j' : ℝ) = (h : ℝ) * ((j : ℝ) - i) - 1 := by
        dsimp [j']
        rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_sub hij]
        norm_num
      have hmid : (1 - (j' : ℝ) * a) / ((2 * h : ℕ) : ℝ) = (v - δ + v) / 2 := by
        rw [hcast, Nat.cast_mul]
        dsimp [δ, b, u, v]
        field_simp
        ring
      have hlocal := shiftedCenteredStrip hP ha (h := 2 * h) (j := j') (ρ := δ / 2)
        (by omega) (by linarith) (by rw [hmid]; linarith)
      rw [hmid, show (v - δ + v) / 2 + δ / 2 = v by ring,
        show (v - δ + v) / 2 - δ / 2 = v - δ by ring] at hlocal
      rw [ite_eq_right heq]
      linarith [hgrowth hstep]

end Erdos361.T6
