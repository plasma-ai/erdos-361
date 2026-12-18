module

public import Erdos361.UpperBound.Rows.Row0.Prefix
import all Erdos361.UpperBound.Rows.Row0.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Coprimality of the prefix at the fourth join -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row0

/-- Even at equality the prefix mass exceeds 1/32, which suffices for
both the spacing estimate and the inverse estimate after division. -/
theorem fourth_profile_zero_gcd {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n) (hm : 1 / 30 ≤ P (7 / 30)) :
    ∀ᶠ n in U, (fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊).gcd id = 1 := by
  let E (n : ℕ) := ⌊(7 / 30 : ℝ) * n⌋₊
  let d (n : ℕ) := (positivePrefix (S n) (E n)).gcd id
  suffices h : ∀ᶠ n in U, d n = 1 by
    filter_upwards [h] with n hn
    simpa [fullPrefix, Finset.gcd_insert, d, E] using hn
  have hex : 1 / 32 < P (7 / 30) := by linarith only [hm]
  have hmass := (hP.tendsto (7 / 30)).eventually (lt_mem_nhds hex)
  have hnpos := hP.le_atTop (eventually_gt_atTop (0 : ℕ))
  have hdvd (n z : ℕ) (hz : z ∈ positivePrefix (S n) (E n)) : d n ∣ z :=
    Finset.gcd_dvd (f := id) hz
  have hbounded : ∀ᶠ n in U, 0 < d n ∧ d n ≤ 7 := by
    filter_upwards [hmass, hnpos] with n hm hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm' : (1 / 32 : ℝ) * n < ((positivePrefix (S n) (E n)).card : ℝ) :=
      (lt_div_iff₀ hn').mp hm
    have hcard : 0 < (positivePrefix (S n) (E n)).card := by
      exact_mod_cast (show (0 : ℝ) < ((positivePrefix (S n) (E n)).card : ℝ) by
        linarith)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard
    have hd : 0 < d n := Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr
      ⟨z, hz, Nat.pos_iff_ne_zero.mp (mem_positivePrefix.mp hz).1⟩)
    have hp := (Nat.le_div_iff_mul_le hd).mp (divided_subset hd (hdvd n))
    have hE : (E n : ℝ) ≤ (7 / 30 : ℝ) * n := Nat.floor_le (by positivity)
    refine ⟨hd, ?_⟩
    by_contra! h
    have hd' : (8 : ℝ) ≤ d n := by exact_mod_cast (show 8 ≤ d n by omega)
    have hp' := (by exact_mod_cast hp :
      ((positivePrefix (S n) (E n)).card : ℝ) * (d n : ℝ) ≤ E n).trans hE
    nlinarith [mul_le_mul_of_nonneg_left hd'
      (Nat.cast_nonneg (α := ℝ) (positivePrefix (S n) (E n)).card)]
  obtain ⟨k, hk₇, hk⟩ := Shared.boundedEventuallyConst U d 7 (hbounded.mono fun _ h => h.2)
  obtain ⟨_, hn₀, hnk⟩ := (hbounded.and hk).exists
  have hkpos : 0 < k := hnk ▸ hn₀.1
  suffices heq : k = 1 by simpa [heq] using hk
  by_contra hne
  obtain ⟨N, hN⟩ := divided_inverse (show 2 ≤ k by omega) hk₇
  have hNev : ∀ᶠ n in (U : Filter ℕ), N ≤ n := hP.le_atTop (eventually_ge_atTop N)
  obtain ⟨n, hn, hdivn, hSn, hdn, hlarge⟩ :=
    (hNev.and (hclass.and (hP.omits.and (hk.and hmass)))).exists
  have hcap := hN n hn hdivn (S n) hSn (fun z hz => hdn ▸ hdvd n z hz)
  have hn' : (0 : ℝ) < n := by
    have : n ≠ 0 := by
      intro h
      subst n
      exact hSn (S 0).zero_mem
    exact_mod_cast Nat.pos_of_ne_zero this
  have hlarge' := (lt_div_iff₀ hn').mp hlarge
  linarith

end Erdos361.Reciprocal
