module

public import Erdos361.UpperBound.Outer.Bands.CandidateRamps
public import Erdos361.UpperBound.SemigroupReduction
import Erdos361.UpperBound.Outer.TwoClass
import Erdos361.UpperBound.Outer.Dense
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two residue classes at an arbitrary order -/

@[expose] public section

namespace Erdos361

/-- A prefix supported on multiples of `d` has at most `E / d` positive members. -/
theorem semigroupPrefixCard_le_of_dvd {S : AddSubmonoid ℕ} {E d : ℕ} (hd : 0 < d)
    (hall : ∀ m ∈ S, 0 < m → m ≤ E → d ∣ m) : semigroupPrefixCard S E ≤ E / d := by
  classical
  unfold semigroupPrefixCard
  simpa only [Nat.sub_zero] using card_le_div (T := (Finset.Icc 1 E).filter (· ∈ S))
    (a := 0) (b := E) hd fun m hm => by
      obtain ⟨hmI, hmS⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm0, hmE⟩ := Finset.mem_Icc.mp hmI
      exact ⟨by omega, hmE, Nat.modEq_zero_iff_dvd.mpr (hall m hmS (by omega) hmE)⟩

/-- The part of a two-class prefix above `T` has at most `2 (E-T) / d + 2` members. -/
theorem semigroupPrefixCard_le_add_of_twoClass {S : AddSubmonoid ℕ} {T E d X : ℕ}
    (hTE : T ≤ E)
    (hclass : ∀ m ∈ S, 0 < m → m ≤ E → ¬ d ∣ m → m ≡ X [MOD d]) :
    (semigroupPrefixCard S E : ℝ) ≤ semigroupPrefixCard S T + 2 * (((E : ℝ) - T) / d) + 2 := by
  classical
  let A := (Finset.Ioc T E).filter (· ∈ S)
  let A₀ := A.filter (d ∣ ·)
  let A₁ := A.filter fun m => ¬ d ∣ m
  have hcount (B : Finset ℕ) (hB : B ⊆ A) (hmod : ∀ m ∈ B, ∀ z ∈ B, m ≡ z [MOD d]) :
      B.card ≤ (E - T) / d + 1 := by
    by_cases hne : B.Nonempty
    · let z := B.min' hne
      have hz := B.min'_mem hne
      have hzT := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hB hz)).1).1
      have hpack := card_le_div_add_one (a := z) (b := E) (d := d) (T := B) fun m hm =>
        ⟨B.min'_le m hm, (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hB hm)).1).2, hmod m hm z hz⟩
      exact hpack.trans (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hA₀ := hcount A₀ (Finset.filter_subset _ _) fun m hm z hz =>
    (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hm).2).trans
      (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hz).2).symm
  have hA₁ := hcount A₁ (Finset.filter_subset _ _) fun m hm z hz => by
    have hX (m : ℕ) (hm : m ∈ A₁) : m ≡ X [MOD d] := by
      obtain ⟨hmA, hdM⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmI, hmS⟩ := Finset.mem_filter.mp hmA
      obtain ⟨hmT, hmE⟩ := Finset.mem_Ioc.mp hmI
      exact hclass m hmS (by omega) hmE hdM
    exact (hX m hm).trans (hX z hz).symm
  have hA : A.card ≤ 2 * ((E - T) / d) + 2 := by
    have hsub : A ⊆ A₀ ∪ A₁ := by
      intro m hm
      by_cases h : d ∣ m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le A₀ A₁)
    omega
  have hAR : (A.card : ℝ) ≤ 2 * (((E - T) / d : ℕ) : ℝ) + 2 := by exact_mod_cast hA
  have hTR : (((E - T) / d : ℕ) : ℝ) ≤ ((E : ℝ) - T) / d := by
    simpa only [Nat.cast_sub hTE] using (Nat.cast_div_le (α := ℝ) (m := E - T) (n := d))
  rw [Shared.semigroupPrefixCard_eq_add S hTE, Nat.cast_add]
  change (semigroupPrefixCard S T : ℝ) + A.card ≤ _
  linarith

/-- For two residue classes with a solvable target congruence, the unit ramp controls the prefix
at every order `d ≥ 4`. The cutoff may be clipped to `2n / (d + 2)` so that the finite
two-class bound applies, then the two-class packing bound pays for the clipped strip. -/
theorem semigroupPrefixCard_le_primeRampScore_of_twoClass {S : AddSubmonoid ℕ}
    {n E d x X h : ℕ} {s : ℝ} (hs : 0 ≤ s) (hE : (E : ℝ) ≤ s * n) (hn : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (hxmin : ∀ m ∈ S, 0 < m → x ≤ m) (hdx : d ∣ x)
    (hd : 4 ≤ d) (hXS : X ∈ S) (hX0 : 0 < X) (hdX : ¬ d ∣ X)
    (hclass : ∀ m ∈ S, 0 < m → m ≤ E → ¬ d ∣ m → X ≤ m ∧ m ≡ X [MOD d])
    (hh : 1 ≤ h) (hhd : h ≤ d - 1) (hhX : h * X ≡ n [MOD d]) (hE2 : 2 * E < n) :
    (semigroupPrefixCard S E : ℝ) ≤ n * primeRampScore d s + 6 := by
  classical
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hdp : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  let U := 2 * (n : ℝ) / ((d : ℝ) + 2)
  let T := min E ⌊U⌋₊
  let v := (n : ℝ) / ((d - 1 : ℕ) : ℝ)
  let F (y : ℝ) := y + max 0 (y - v)
  have hTE : T ≤ E := min_le_left _ _
  have hTU : (T : ℝ) ≤ U :=
    (Nat.cast_le.mpr (min_le_right E ⌊U⌋₊)).trans (Nat.floor_le (by positivity))
  have hdT : (d + 2) * T ≤ 2 * n := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 2)).mp hTU
    exact_mod_cast (show ((d : ℝ) + 2) * T ≤ 2 * n by linarith)
  have hTR : (semigroupPrefixCard S T : ℝ) ≤ F T / d + 3 := by
    by_cases hXT : X ≤ T
    · have hXx := hxmin X hXS hX0
      have hcount := semigroupPrefixCard_le_twoClass hn hxS hx (hXx.trans hXT) hdx (by omega)
        hXS hX0 hXT hdX (fun m hmS hm0 hmT => hclass m hmS hm0 (hmT.trans hTE)) hh hhX
        (by omega) hdT
      have hhh : (h : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hhd
      have hv : v ≤ (n : ℝ) / h := div_le_div_of_nonneg_left (Nat.cast_nonneg n) hhpos hhh
      have hle : (T + max 0 ((T : ℝ) - n / h)) / d ≤ F T / d := by
        apply div_le_div_of_nonneg_right _ hdpos.le
        exact add_le_add (le_refl _) (max_le_max le_rfl (by linarith))
      linarith
    · have hcount := semigroupPrefixCard_le_of_dvd (S := S) (E := T) (d := d) (by omega)
        fun m hmS hm0 hmT => by
          by_contra hdm
          have := (hclass m hmS hm0 (hmT.trans hTE) hdm).1
          omega
      have hcountR : (semigroupPrefixCard S T : ℝ) ≤ (T : ℝ) / d :=
        (Nat.cast_le.mpr hcount).trans Nat.cast_div_le
      have hle : (T : ℝ) / d ≤ F T / d :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right (le_max_left _ _)) hdpos.le
      linarith
  have hFE : F E / d ≤ n * primeRampScore d s := by
    have hnv : (n : ℝ) * (s - 1 / ((d - 1 : ℕ) : ℝ)) = s * n - v := by
      simp only [v, mul_sub, mul_one_div, mul_comm (n : ℝ) s]
    have hmax : max 0 ((E : ℝ) - v) ≤ n * max 0 (s - 1 / ((d - 1 : ℕ) : ℝ)) := by
      rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_zero, hnv]
      exact max_le_max le_rfl (by linarith)
    have hweight := mul_le_mul_of_nonneg_left (two_terms_le_primeRampScore (by omega : 2 ≤ d) hs)
      (Nat.cast_nonneg n)
    rw [← mul_div_assoc] at hweight
    refine (div_le_div_of_nonneg_right ?_ hdpos.le).trans hweight
    change (E : ℝ) + _ ≤ _
    rw [mul_add]
    linarith
  rcases le_or_gt E ⌊U⌋₊ with hclip | hclip
  · rw [show T = E from min_eq_left hclip] at hTR
    linarith
  · have hvU : v ≤ U := by
      dsimp [v, U]
      rw [div_le_div_iff₀ hdp (by positivity), Nat.cast_sub (by omega), Nat.cast_one]
      nlinarith [mul_nonneg (Nat.cast_nonneg n) (show (0 : ℝ) ≤ (d : ℝ) - 4 by linarith)]
    have hvT : v ≤ (T : ℝ) + 1 := by
      rw [show T = ⌊U⌋₊ from min_eq_right hclip.le]
      exact hvU.trans (Nat.lt_floor_add_one U).le
    have hstrip := semigroupPrefixCard_le_add_of_twoClass hTE
      (fun m hmS hm0 hmE hdm => (hclass m hmS hm0 hmE hdm).2)
    have hFT : F T + 2 * ((E : ℝ) - T) ≤ F E + 1 := by
      have hmax : max 0 ((T : ℝ) - v) ≤ T - v + 1 := by
        exact max_le (by linarith) (by linarith)
      dsimp [F]
      linarith [le_max_right (0 : ℝ) ((E : ℝ) - v)]
    have hstripF : F T / d + 2 * (((E : ℝ) - T) / d) ≤ F E / d + (1 : ℝ) / d := by
      rw [← mul_div_assoc, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hFT hdpos.le
    have hsmall : (1 : ℝ) / d ≤ 1 := by rw [div_le_iff₀ hdpos]; linarith
    linarith

/-- A prefix with at most two classes at a positive missing order gives the candidate count
with error at most six. Small orders use their missing prime-power weight. At larger orders
an insoluble congruence gives a missing gcd, and a soluble congruence gives the unit ramp. -/
theorem semigroupPrefixCard_le_of_twoClass {S : AddSubmonoid ℕ} {n x d k : ℕ}
    {s : ℝ} (hk : 10 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) (hn : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (hxmin : ∀ m ∈ S, 0 < m → x ≤ m) (hdx : d ∣ x)
    (hd0 : 0 < d) (hdn : ¬ d ∣ n) (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hclass : ∀ X ∈ S, 0 < X → X ≤ ⌊s * n⌋₊ → ¬ d ∣ X →
      ∀ m ∈ S, 0 < m → m ≤ ⌊s * n⌋₊ → ¬ d ∣ m → m ≡ X [MOD d]) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * lowCutoffCandidate s n + 6 := by
  classical
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hkR : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hs10 : s ≤ 1 / 10 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hkR)
  have hs2 : s ≤ 1 / 2 := hs10.trans (by norm_num)
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun hn0 => hn (hn0 ▸ S.zero_mem)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set E := ⌊s * n⌋₊
  have hER : (E : ℝ) ≤ s * n := Nat.floor_le (by positivity)
  have hE2 : 2 * E < n := by
    have h := mul_le_mul_of_nonneg_right hs10 hnR.le
    exact_mod_cast (show (2 : ℝ) * E < n by linarith)
  have hmultiples {g : ℕ} (hg : 0 < g) (hgn : ¬ g ∣ n)
      (hall : ∀ m ∈ S, 0 < m → m ≤ E → g ∣ m) :
      (semigroupPrefixCard S E : ℝ) ≤ n * lowCutoffCandidate s n := by
    have hcount : (semigroupPrefixCard S E : ℝ) ≤ (E : ℝ) / g :=
      (Nat.cast_le.mpr (semigroupPrefixCard_le_of_dvd hg hall)).trans Nat.cast_div_le
    have hscale : (E : ℝ) / g ≤ n * (s / g) := by
      rw [← mul_div_assoc, mul_comm (n : ℝ) s]
      exact div_le_div_of_nonneg_right hER (Nat.cast_nonneg _)
    exact hcount.trans (hscale.trans (mul_le_mul_of_nonneg_left
      (div_le_lowCutoffCandidate hs0 hs2 hn0 hg hgn) hnR.le))
  by_cases hex : ∃ X ∈ S, 0 < X ∧ X ≤ E ∧ ¬ d ∣ X
  · obtain ⟨X, ⟨hXS, hX0, hXE, hdX⟩, hXmin⟩ : ∃ X, (X ∈ S ∧ 0 < X ∧ X ≤ E ∧ ¬ d ∣ X) ∧
        ∀ m, m ∈ S → 0 < m → m ≤ E → ¬ d ∣ m → X ≤ m :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hmS hm0 hmE hdm =>
        Nat.find_min' hex ⟨hmS, hm0, hmE, hdm⟩⟩
    have hXclass (m : ℕ) (hmS : m ∈ S) (hm0 : 0 < m) (hmE : m ≤ E) (hdm : ¬ d ∣ m) :
        X ≤ m ∧ m ≡ X [MOD d] :=
      ⟨hXmin m hmS hm0 hmE hdm, hclass X hXS hX0 hXE hdX m hmS hm0 hmE hdm⟩
    by_cases hJ : 2 * k - 2 ≤ d
    swap
    · have hkd : k + 2 ≤ d := by
        by_contra! hlt
        exact hdn (hdiv d hd0 (by omega))
      obtain ⟨p, v, hp, hv, hdpv, hpn⟩ :=
        eq_prime_pow_of_not_dvd hn0 hd0 (by omega : d ≤ 2 * (k + 1)) hdiv hdn
      obtain ⟨h, hh, hhd, hhX⟩ :=
        exists_mul_modEq_of_prime_pow hp hv (hdpv ▸ hdX) hpn (hdpv ▸ hdn)
      rw [← hdpv] at hhX
      have hkE : k * E ≤ n := by
        have hkpos : (0 : ℝ) < k := by linarith
        have hks := (le_div_iff₀ hkpos).mp hs'
        have hmul := mul_le_mul_of_nonneg_left hER hkpos.le
        have hmul' := mul_le_mul_of_nonneg_right hks hnR.le
        exact_mod_cast (show (k : ℝ) * E ≤ n by linarith)
      have hdE : (d + 2) * E ≤ 2 * n := by
        have h := Nat.mul_le_mul_right E (show d + 2 ≤ 2 * k by omega)
        rw [Nat.mul_assoc] at h
        exact h.trans (Nat.mul_le_mul_left 2 hkE)
      have hcount := semigroupPrefixCard_le_twoClass hn hxS hx ((hxmin X hXS hX0).trans hXE)
        hdx (by omega) hXS hX0 hXE hdX hXclass hh hhX hE2 hdE
      have hL := twoClassWeight_le_lowCutoffCandidate (by omega) hs hs' hp hv
        (hdpv ▸ hkd) (hdpv ▸ hdn) hn0 hh hhd
      rw [← hdpv] at hL
      have hmax : max 0 ((E : ℝ) - n / h) ≤ n * max 0 (s - 1 / h) := by
        rw [mul_max_of_nonneg _ _ hnR.le, mul_zero, mul_sub, mul_one_div]
        exact max_le_max le_rfl (by linarith)
      have hscale : (E + max 0 ((E : ℝ) - n / h)) / d ≤ n * ((s + max 0 (s - 1 / h)) / d) := by
        rw [← mul_div_assoc, mul_add]
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hL hnR.le]
    let g := Nat.gcd X d
    by_cases hgn : g ∣ n
    · obtain ⟨h', hh'⟩ := exists_mul_modEq_of_gcd_dvd hd0 hgn
      let h := h' % d
      have hhX : h * X ≡ n [MOD d] := ((Nat.mod_modEq h' d).mul_right X).trans hh'
      have hh : 1 ≤ h := by
        by_contra hlt
        have h0 : h = 0 := by omega
        rw [h0, Nat.zero_mul] at hhX
        exact hdn (Nat.modEq_zero_iff_dvd.mp hhX.symm)
      have hhd : h ≤ d - 1 := by have := Nat.mod_lt h' hd0; dsimp [h]; omega
      have hcount := semigroupPrefixCard_le_primeRampScore_of_twoClass hs0.le hER hn hxS hx
        hxmin hdx (by omega) hXS hX0 hdX hXclass hh hhd hhX hE2
      have hB : primeRampScore d s ≤ bandBase k s := by
        rcases (show k = 10 ∨ 11 ≤ k by omega) with rfl | hk11
        · have h18 : 18 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd
            (show Nat.Coprime 2 9 by decide) (hdiv 2 (by omega) (by omega))
            (hdiv 9 (by omega) (by omega))
          have hd19 : 19 ≤ d := by
            by_contra! hlt
            have heq : d = 18 := by omega
            exact hdn (by simpa only [heq] using h18)
          exact primeRampScore_le_bandBase_of_ten hd19 s
        · exact primeRampScore_le_bandBase_of_large_order hk11 hJ s
      have hL := hB.trans (bandBase_le_lowCutoffCandidate (by omega) hs hs' hs2 n)
      linarith [mul_le_mul_of_nonneg_left hL hnR.le]
    · have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hX0
      refine (hmultiples hg hgn fun m hmS hm0 hmE => ?_).trans (by linarith)
      by_cases hdm : d ∣ m
      · exact (Nat.gcd_dvd_right X d).trans hdm
      · have hmod := hclass X hXS hX0 hXE hdX m hmS hm0 hmE hdm
        exact (hmod.dvd_iff (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _)
  · refine (hmultiples hd0 hdn fun m hmS hm0 hmE => ?_).trans (by linarith)
    by_contra hdm
    exact hex ⟨m, hmS, hm0, hmE, hdm⟩

end Erdos361
