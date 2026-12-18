module

public import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.MiddleInverse
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.IntervalCases

/-! # The gcd of a row-zero prefix under strict excess -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0

/-- The positive elements of a submonoid up to an integer endpoint. -/
noncomputable def positivePrefix (S : AddSubmonoid ℕ) (E : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 E).filter (· ∈ S)

/-- The prefix containing its formal zero. -/
noncomputable def fullPrefix (S : AddSubmonoid ℕ) (E : ℕ) : Finset ℕ :=
  insert 0 (positivePrefix S E)

/-- Membership in the positive prefix. -/
theorem mem_positivePrefix {S : AddSubmonoid ℕ} {E z : ℕ} :
    z ∈ positivePrefix S E ↔ 1 ≤ z ∧ z ≤ E ∧ z ∈ S := by
  classical
  simp [positivePrefix, and_assoc]

/-- A prefix whose members are all divisible by `d` has at most `E / d` members. -/
private theorem divided_subset {S : AddSubmonoid ℕ} {E d : ℕ}
    (hd : 0 < d) (hall : ∀ z ∈ positivePrefix S E, d ∣ z) :
    (positivePrefix S E).card ≤ E / d := by
  have hexact {z : ℕ} (hz : z ∈ positivePrefix S E) : d * (z / d) = z :=
    Nat.mul_div_cancel' (hall _ hz)
  let C := (positivePrefix S E).image (· / d)
  have hcard : C.card = (positivePrefix S E).card :=
    Finset.card_image_of_injOn fun x hx y hy hxy => by
      rw [← hexact hx, ← hexact hy, hxy]
  have hsub : C ⊆ Finset.Icc 1 (E / d) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx₀, hxE, _⟩ := mem_positivePrefix.mp hx
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hx₀ (hall x hx)) hd,
      Nat.div_le_div_right hxE⟩
  rw [← hcard]
  simpa using Finset.card_le_card hsub

/-- For a fixed divisor from two to seven, the divided prefix meets the inverse bound. -/
private theorem divided_inverse {d : ℕ} (hd₂ : 2 ≤ d) (hd₇ : d ≤ 7) :
    ∃ N : ℕ, ∀ n ≥ N, 60060 ∣ n → ∀ S : AddSubmonoid ℕ, n ∉ S →
      (∀ z ∈ positivePrefix S ⌊(7 / 30 : ℝ) * n⌋₊, d ∣ z) →
      (semigroupPrefixCard S ⌊(7 / 30 : ℝ) * n⌋₊ : ℝ) ≤ (7 / 240 + 1 / 1000) * n := by
  obtain ⟨q, ⟨hq₂, hq₄, hq₈⟩, hsmall⟩ : ∃ q : ℕ, (2 ≤ q ∧ q ≤ 4 ∧ 8 ≤ d * q) ∧
      ∀ j, 0 < j → j < q → d * j ∣ 60060 := by
    interval_cases d
    · exact ⟨4, by norm_num, fun j hj hjq => by interval_cases j <;> decide⟩
    · exact ⟨3, by norm_num, fun j hj hjq => by interval_cases j <;> decide⟩
    all_goals exact ⟨2, by norm_num, fun j hj hjq => by interval_cases j; decide⟩
  have hd : 0 < d := by omega
  have hclass : d ∣ 60060 := by interval_cases d <;> decide
  obtain ⟨N, hN, hbound⟩ := Reciprocal.linear_inverse_bound q (1 / 1000) hq₂ (by norm_num)
  refine ⟨N * d, fun n hn hnclass S hS hall => ?_⟩
  let E := ⌊(7 / 30 : ℝ) * n⌋₊
  let C := (positivePrefix S E).image (· / d)
  have hN' : N ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr hn
  have hdiv : d ∣ n := hclass.trans hnclass
  have hexact (z : ℕ) (hz : z ∈ positivePrefix S E) : d * (z / d) = z :=
    Nat.mul_div_cancel' (hall z hz)
  have hcard : C.card = semigroupPrefixCard S E :=
    Finset.card_image_of_injOn fun x hx y hy hxy => by
      rw [← hexact x hx, ← hexact y hy, hxy]
  have hmem {z : ℕ} (hz : z ∈ C) : 1 ≤ z ∧ z ≤ E / d ∧ d * z ∈ S := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx₀, hxE, hxS⟩ := mem_positivePrefix.mp hx
    refine ⟨?_, Nat.div_le_div_right hxE, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd hx₀ (hall x hx)) hd
    · simpa [hexact x hx] using hxS
  have hE : (E : ℝ) ≤ (7 / 30 : ℝ) * n := Nat.floor_le (by positivity)
  have hE' : (E / d : ℕ) * d ≤ E := Nat.div_mul_le_self _ _
  have hrange : (q - 1) * (E / d) ≤ n / d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_assoc]
    refine (Nat.mul_le_mul_left _ hE').trans ?_
    have hq₃ : ((q - 1 : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast (show q - 1 ≤ 3 by omega)
    exact_mod_cast (show ((q - 1 : ℕ) : ℝ) * E ≤ n by
      have h₁ := mul_le_mul_of_nonneg_right hq₃ (Nat.cast_nonneg (α := ℝ) E)
      linarith)
  have hsmall' (j : ℕ) (hj : 0 < j) (hjq : j < q) : j ∣ n / d := by
    obtain ⟨k, hk⟩ := (hsmall j hj hjq).trans hnclass
    rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ hd]
    exact dvd_mul_right _ _
  have hav : Avoids C (n / d) := by
    intro T hT hsum
    apply hS
    have hsum' : ∑ z ∈ T, d * z ∈ S :=
      S.sum_mem fun z hz => (hmem (Finset.mem_powerset.mp hT hz)).2.2
    rwa [← Finset.mul_sum, hsum, Nat.mul_div_cancel' hdiv] at hsum'
  have hcap := hbound (n / d) hN' (E / d) hrange hsmall' C
    (fun z hz => Finset.mem_Icc.mpr ⟨(hmem hz).1, (hmem hz).2.1⟩) hav
  rw [hcard] at hcap
  have hcap' : (semigroupPrefixCard S E : ℝ) ≤
      (↑(E / d : ℕ) : ℝ) / q + (1 / 1000 : ℝ) * (↑(n / d : ℕ) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hcap
    push_cast at h
    exact h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hEd : (↑(E / d : ℕ) : ℝ) ≤ (7 / 30 : ℝ) * n / d := by
    apply (le_div_iff₀ hd').mpr
    exact (by exact_mod_cast hE' : (↑(E / d : ℕ) : ℝ) * d ≤ E).trans hE
  have hnd : (↑(n / d : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n d
  have hdq : (8 : ℝ) ≤ (d : ℝ) * q := by exact_mod_cast hq₈
  have hdivcap : (7 / 30 : ℝ) * n / d / q ≤ (7 / 240 : ℝ) * n := by
    rw [div_div]
    apply (div_le_iff₀ (mul_pos hd' hq')).mpr
    nlinarith [mul_le_mul_of_nonneg_left hdq (show 0 ≤ (7 / 240 : ℝ) * n by positivity)]
  calc
    _ ≤ (↑(E / d : ℕ) : ℝ) / q + (1 / 1000 : ℝ) * (↑(n / d : ℕ) : ℝ) := hcap'
    _ ≤ (7 / 240 : ℝ) * n + (1 / 1000 : ℝ) * n :=
      add_le_add ((div_le_div_of_nonneg_right hEd hq'.le).trans hdivcap)
        (mul_le_mul_of_nonneg_left hnd (by norm_num))
    _ = _ := by ring

/-- On multiples of 60060, a prefix of limiting mass above 1/30 has gcd one eventually. -/
theorem prefix_gcd_one {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n) (hex : 1 / 30 < P (7 / 30)) :
    ∀ᶠ n in U, (fullPrefix (S n) ⌊(7 / 30 : ℝ) * n⌋₊).gcd id = 1 := by
  let E (n : ℕ) := ⌊(7 / 30 : ℝ) * n⌋₊
  let d (n : ℕ) := (positivePrefix (S n) (E n)).gcd id
  suffices h : ∀ᶠ n in U, d n = 1 by
    filter_upwards [h] with n hn
    simpa [fullPrefix, Finset.gcd_insert, d, E] using hn
  have hmass := (hP.tendsto (7 / 30)).eventually (lt_mem_nhds hex)
  have hnpos := hP.le_atTop (eventually_gt_atTop (0 : ℕ))
  have hdvd (n z : ℕ) (hz : z ∈ positivePrefix (S n) (E n)) : d n ∣ z :=
    Finset.gcd_dvd (f := id) hz
  have hbounded : ∀ᶠ n in U, 0 < d n ∧ d n ≤ 7 := by
    filter_upwards [hmass, hnpos] with n hm hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm' : (1 / 30 : ℝ) * n < ((positivePrefix (S n) (E n)).card : ℝ) :=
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

end Erdos361.Row0
