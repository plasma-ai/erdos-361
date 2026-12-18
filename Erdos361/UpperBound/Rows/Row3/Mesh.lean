module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.Row3Grid.Cover
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row3.MeshLev
import Erdos361.UpperBound.Rows.Row3.PowerCaps
import Erdos361.UpperBound.Rows.Row3.PurePower
import Erdos361.UpperBound.Rows.Row3.StepDoubled
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Row 3: the physical mesh of range C

The mesh without the tripled pair, on the scales
`a ∈ [1/25, 2921/70400] ∪ [4283/100000, 1099/20000]`. A checked leaf `[lo, hi] ∋ a`
(`Certificates.Row3Grid.mesh_cover`) cuts the prefix through `c nhi`, in units of the least
member, into bins ending at `τ_x = c nhi - (size - x)/8`. The cumulative masses
`G x = P(τ_x a)/a` start at `0` since `τ_0 ≤ 1`, and satisfy every row of the leaf:

* the site rows by `profile_sub_le`, and the shift rows since the window mass of period `a`
  does not decrease;
* the doubled rows by `step_doubled_pair` at step `p x`, and the power rows by `power_cap`,
  after the trims that bring the cutoffs into their budgets;
* the pure rows by `pure_power_cap`, and the Lev rows by `mesh_levFacts` and `levCap_sound`.

So `P(c) ≤ P(c nhi a) = a G(size) ≤ a μ nlo ≤ μ` (`Certificates.Row3Grid.leaf_sound`), against
the excess. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row3

open Shared
open Certificates.Row3Grid (Leaf Row leafOK rowOK rowValue cap siteCap size top point nlo nhi)

/-- The multiples `p x` of the least member are actual periods of scale `p a`. -/
theorem mesh_period {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : 0 < a) {p : ℕ} (hp : 0 < p) :
    IsActualPeriod U S (fun n => p * leastPositive (S n)) (p * a) := by
  have hx := leastPositive_actualPeriod hP ha
  refine ⟨hx.mem.mono fun n hn => by simpa [nsmul_eq_mul] using (S n).nsmul_mem hn p, ?_,
    mul_pos (Nat.cast_pos.mpr hp) ha⟩
  simpa only [Nat.cast_mul, mul_div_assoc] using hx.tendsto.const_mul (p : ℝ)

/-- The trim of one cutoff: a cap at `min A C` holds at `A` up to `max 0 (A - C)`. -/
theorem mesh_trim {Z : ℝ → ℝ} (hlip : ∀ s s', s ≤ s' → Z s' - Z s ≤ s' - s) {A C D : ℝ}
    (hcap : Z (min A C) ≤ D) : Z A ≤ D + max 0 (A - C) := by
  rcases le_total A C with h | h
  · rw [min_eq_left h] at hcap
    linarith [le_max_left 0 (A - C)]
  · rw [min_eq_right h] at hcap
    linarith [hlip C A h, le_max_right 0 (A - C)]

/-- The trim of two cutoffs: a cap on the pairs `u, v ≥ 0` with `u + v ≤ C` holds at `A, B ≥ 0`
up to `max 0 (A + B - C)`. -/
theorem mesh_trim_pair {Z : ℝ → ℝ} (hlip : ∀ s s', s ≤ s' → Z s' - Z s ≤ s' - s)
    {A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hpair : ∀ u v, 0 ≤ u → 0 ≤ v → u + v ≤ C → Z u + Z v ≤ D) :
    Z A + Z B ≤ D + max 0 (A + B - C) := by
  rcases le_total (A + B) C with h | h
  · linarith [hpair A B hA hB h, le_max_left 0 (A + B - C)]
  rw [max_eq_right (by linarith)]
  rcases le_total C B with hCB | hCB
  · linarith [hpair 0 C le_rfl hC (by linarith), hlip 0 A hA, hlip C B hCB]
  · linarith [hpair (C - B) B (by linarith) hB (by linarith), hlip (C - B) A (by linarith)]

/-- The densities `C_h` of the mesh are those of `pure_power_cap`. -/
private theorem val_meshPureCap (h : ℕ) : (Certificates.Row3Grid.pureCap h).val = pureCap h := by
  rcases lt_or_ge h 11 with hh | hh
  · interval_cases h <;>
      norm_num [Certificates.Row3Grid.pureCap, pureCap, Certificates.Row3Grid.val_frac]
  · obtain ⟨k, rfl⟩ : ∃ k, h = k + 11 := ⟨h - 11, by omega⟩
    rw [show Certificates.Row3Grid.pureCap (k + 11) = ⟨1, 7⟩ from rfl,
      show pureCap (k + 11) = 1 / 8 from rfl, Certificates.Row3Grid.val_frac]
    norm_num

/-- **The physical mesh of range C**. On multiples of `60060`, a standing
profile at scale `a ∈ [1/25, 2921/70400] ∪ [4283/100000, 1099/20000]` has no excess
`P(67/220) > 3/55`. -/
theorem mesh_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h60060 : ∀ᶠ n in U, 60060 ∣ n)
    (hexcess : 3 / 55 < P (67 / 220))
    (ha : 1 / 25 ≤ a ∧ a ≤ 2921 / 70400 ∨ 4283 / 100000 ≤ a ∧ a ≤ 1099 / 20000) : False := by
  obtain ⟨L, hL, hlo, hhi⟩ := Certificates.Row3Grid.mesh_cover ha
  have ha₀ : 1 / 25 ≤ a := by rcases ha with h | h <;> linarith [h.1]
  have ha' : 0 < a := by linarith
  have hleast : (1 / 25 : ℝ) ≤ L.lo.val := by
    have h := hL
    simp only [leafOK, Bool.and_eq_true, Certificates.NQ.le_iff,
      Certificates.Row3Grid.val_least] at h
    have h' := (Rat.cast_le (K := ℝ)).mpr h.1.1
    push_cast at h'
    exact h'
  -- The grid in real numbers.
  have hnloa : ((nlo L).val : ℝ) * a ≤ 1 := by
    rw [Certificates.Row3Grid.val_nlo]
    push_cast
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
    exact hhi
  have hnhia : 1 ≤ ((nhi L).val : ℝ) * a := by
    rw [Certificates.Row3Grid.val_nhi]
    push_cast
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
    linarith
  have hT : ((top L).val : ℝ) = 67 / 220 * (nhi L).val := by
    rw [top, Certificates.NQ.val_mul, Certificates.Row3Grid.val_cut]
    push_cast
    rfl
  have hN₁ : 8 * (((top L).val : ℝ) - 1) ≤ size L := by
    exact_mod_cast (Certificates.Row3Grid.size_bounds L).1
  have hN₂ (hN : 0 < size L) : (size L : ℝ) < 8 * (((top L).val : ℝ) - 1) + 1 := by
    exact_mod_cast (Certificates.Row3Grid.size_bounds L).2 hN
  set τ : ℕ → ℝ := fun x => ((top L).val : ℝ) - ((size L : ℝ) - x) / 8 with hτ
  set G : ℕ → ℝ := fun x => P (τ x * a) / a with hG
  have hτmono {x y : ℕ} (hxy : x ≤ y) : τ x * a ≤ τ y * a := by
    refine mul_le_mul_of_nonneg_right ?_ ha'.le
    have : (x : ℝ) ≤ y := by exact_mod_cast hxy
    simp only [hτ]
    linarith
  have hτ0 : τ 0 ≤ 1 := by
    simp only [hτ, Nat.cast_zero, sub_zero]
    linarith
  have hτ1 {i : ℕ} (hi : i < size L) : 1 < τ (i + 1) := by
    have h := hN₂ (by omega)
    have : (i : ℝ) + 1 ≤ size L := by exact_mod_cast hi
    simp only [hτ]
    push_cast
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hpoint {i : ℕ} (hi : i < size L) : ((point L i).val : ℝ) = τ (i + 1) := by
    rw [Certificates.Row3Grid.val_point L hi]
    simp only [hτ]
    push_cast
    ring
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hG0 : G 0 = 0 := by
    simp only [hG]
    rw [hzero _ (mul_le_of_le_one_left ha'.le hτ0), zero_div]
  have hmono : ∀ x < size L, G x ≤ G (x + 1) := fun x _ =>
    div_le_div_of_nonneg_right (profile_monotone hP.toIsProfile (hτmono (Nat.le_succ x))) ha'.le
  -- A window of the mesh is a window mass.
  have hwin (i p : ℕ) :
      G (i + 1) - G (i + 1 - 8 * p) = windowMass P (p * a) (τ (i + 1) * a) / a := by
    simp only [hG, windowMass, sub_div]
    congr 2
    by_cases h : 8 * p ≤ i + 1
    · simp only [hτ]
      push_cast [Nat.cast_sub h]
      ring_nf
    · rw [show i + 1 - 8 * p = 0 by omega, hzero _ (mul_le_of_le_one_left ha'.le hτ0),
        hzero _ ?_]
      have : (i : ℝ) + 1 < 8 * p := by exact_mod_cast (show i + 1 < 8 * p by omega)
      have hτ' : τ (i + 1) - p ≤ τ 0 := by
        simp only [hτ]
        push_cast
        linarith
      nlinarith
  -- The site rows.
  have hsite : ∀ x < size L, G (x + 1) - G x ≤ ((siteCap L x).val : ℝ) := by
    intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · rw [show siteCap L 0 = Certificates.NQ.tsub (point L 0) Certificates.Row3Grid.one from rfl,
        Certificates.NQ.val_tsub, Certificates.Row3Grid.val_one, hG0, sub_zero]
      push_cast
      rw [hpoint hx]
      have h1 := hτ1 hx
      have hs := profile_sub_le hP.toIsProfile (le_mul_of_one_le_left ha'.le h1.le)
      rw [hzero a le_rfl] at hs
      simp only [hG]
      rw [div_le_iff₀ ha']
      nlinarith [le_max_left (τ (0 + 1) - 1) 0]
    · obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
      rw [show siteCap L (k + 1) = ⟨1, 7⟩ from rfl, Certificates.Row3Grid.val_frac]
      have hs := profile_sub_le hP.toIsProfile (hτmono (Nat.le_succ (k + 1)))
      have e : τ (k + 1 + 1) * a - τ (k + 1) * a = a / 8 := by
        simp only [hτ]
        push_cast
        ring
      simp only [hG]
      rw [← sub_div, div_le_iff₀ ha']
      push_cast
      linarith
  -- The rows of the leaf.
  have hrow : ∀ r ∈ L.rows, rowOK L r.1 = true → rowValue G r.1 ≤ ((cap L r.1).val : ℝ) := by
    rintro ⟨r, w⟩ - hr
    cases r with
    | site i =>
      simp only [rowOK, Nat.blt_eq] at hr
      exact hsite i hr
    | shift i =>
      simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
      have hZ := (windowMassBounds U S P _ a hP.toIsProfile
        (leastPositive_actualPeriod hP ha')).1 (hτmono (Nat.le_succ i))
      have e₁ : τ (i + 1) * a - a = τ (i - 7) * a := by
        simp only [hτ]
        push_cast [Nat.cast_sub (show 7 ≤ i by omega)]
        ring
      have e₂ : τ i * a - a = τ (i - 8) * a := by
        simp only [hτ]
        push_cast [Nat.cast_sub (show 8 ≤ i by omega)]
        ring
      simp only [windowMass, e₁, e₂] at hZ
      show (G (i - 7) - G (i - 8)) - (G (i + 1) - G i) ≤ (((⟨0, 0⟩ : Certificates.NQ).val : ℚ) : ℝ)
      rw [Certificates.Row3Grid.val_frac]
      simp only [hG]
      rw [show ∀ x y z v : ℝ, (x / a - y / a) - (z / a - v / a) = ((x - y) - (z - v)) / a from
        fun _ _ _ _ => by ring]
      push_cast
      rw [zero_div]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha'.le
    | doubled i j p =>
      simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
      obtain ⟨⟨hi, hj⟩, hp⟩ := hr
      have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have hy := mesh_period hP ha' (p := p) (by omega)
      have hpair := mesh_trim_pair (windowMassBounds U S P _ _ hP.toIsProfile hy).2.1
        (A := τ (i + 1) * a) (B := τ (j + 1) * a) (C := (1 + p * a) / 2) (D := p * a / 2)
        (mul_nonneg (by linarith [hτ1 hi]) ha'.le) (mul_nonneg (by linarith [hτ1 hj]) ha'.le)
        (by positivity) fun u v hu hv huv =>
          step_doubled_pair hP (by linarith) hy (by nlinarith) h60060 hexcess hu hv (by linarith)
      show (G (i + 1) - G (i + 1 - 8 * p)) + (G (j + 1) - G (j + 1 - 8 * p)) ≤ _
      simp only [cap, Certificates.NQ.val_add, Certificates.NQ.val_tsub,
        Certificates.NQ.val_divNat, Certificates.NQ.val_ofNat, Certificates.Row3Grid.val_frac]
      push_cast
      rw [hpoint hi, hpoint hj, hwin, hwin, ← add_div, div_le_iff₀ ha']
      have hmax : max 0 (τ (i + 1) * a + τ (j + 1) * a - (1 + p * a) / 2) ≤
          max (τ (i + 1) + τ (j + 1) - (((nlo L).val : ℝ) + p) / 2) 0 * a := by
        refine max_le (mul_nonneg (le_max_right _ _) ha'.le) ?_
        nlinarith [mul_le_mul_of_nonneg_right
          (le_max_left (τ (i + 1) + τ (j + 1) - (((nlo L).val : ℝ) + p) / 2) 0) ha'.le]
      nlinarith
    | power h i p =>
      simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hr
      obtain ⟨⟨⟨hh₀, hh₁⟩, hi⟩, hp⟩ := hr
      have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
      have hhR : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
      have hy := mesh_period hP ha' (p := p) (by omega)
      have hcap := mesh_trim (windowMassBounds U S P _ _ hP.toIsProfile hy).2.1
        (A := τ (i + 1) * a) (C := (1 + p * a) / h)
        (power_cap hP ha₀ hy (by nlinarith) h60060 hexcess hh₀ hh₁ (by
          calc (h : ℝ) * min (τ (i + 1) * a) ((1 + p * a) / h)
              ≤ h * ((1 + p * a) / h) := by gcongr; exact min_le_right _ _
            _ = 1 + p * a := by field_simp))
      have hβ : (Certificates.Row3Caps.beta h).val = (Certificates.Row3Grid.beta h).val := by
        interval_cases h <;> rfl
      rw [hβ] at hcap
      show G (i + 1) - G (i + 1 - 8 * p) ≤ _
      simp only [cap, Certificates.NQ.val_add, Certificates.NQ.val_tsub, Certificates.NQ.val_nsmul,
        Certificates.NQ.val_divNat, Certificates.NQ.val_ofNat]
      push_cast
      rw [hpoint hi, hwin, div_le_iff₀ ha']
      have hbud : (((nlo L).val : ℝ) + p) * a / h ≤ (1 + p * a) / h :=
        div_le_div_of_nonneg_right (by nlinarith) hhR.le
      have hX :
          τ (i + 1) * a - (1 + p * a) / h ≤ (τ (i + 1) - (((nlo L).val : ℝ) + p) / h) * a := by
        rw [show (τ (i + 1) - (((nlo L).val : ℝ) + p) / h) * a =
          τ (i + 1) * a - (((nlo L).val : ℝ) + p) * a / h by ring]
        linarith
      have hmax : max 0 (τ (i + 1) * a - (1 + p * a) / h) ≤
          max (τ (i + 1) - (((nlo L).val : ℝ) + p) / h) 0 * a :=
        max_le (mul_nonneg (le_max_right _ _) ha'.le)
          (hX.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha'.le))
      nlinarith
    | pure h i p =>
      simp only [rowOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Certificates.NQ.le_iff,
        Certificates.NQ.val_nsmul, Certificates.NQ.val_add, Certificates.NQ.val_ofNat] at hr
      obtain ⟨⟨⟨hh, hi⟩, hp⟩, hbud⟩ := hr
      have hbudR : (h : ℝ) * τ (i + 1) ≤ ((nlo L).val : ℝ) + p := by
        rw [← hpoint hi]
        exact_mod_cast hbud
      have h1 := hτ1 hi
      have hy := mesh_period hP ha' (p := p) (by omega)
      have hcap := pure_power_cap hP hy h60060 hh (t := τ (i + 1) * a)
        (le_mul_of_one_le_left ha'.le h1.le)
        (by nlinarith [mul_le_mul_of_nonneg_right hbudR ha'.le])
      have hC : (0 : ℝ) ≤ pureCap h := by
        rw [← val_meshPureCap]
        exact_mod_cast Certificates.NQ.val_nonneg _
      show G (i + 1) - G (i + 1 - 8 * p) ≤ _
      simp only [cap, Certificates.NQ.val_max, Certificates.NQ.val_mul, Certificates.NQ.val_min,
        Certificates.NQ.val_ofNat, Certificates.NQ.val_tsub, Certificates.Row3Grid.val_one,
        Certificates.NQ.val_ofFrac p (show 0 < h by omega), val_meshPureCap]
      push_cast
      rw [hpoint hi, max_eq_left (by linarith : (0 : ℝ) ≤ τ (i + 1) - 1), hwin, div_le_iff₀ ha']
      have hmin : min ((p : ℝ) * a) (τ (i + 1) * a - a) ≤ min (p : ℝ) (τ (i + 1) - 1) * a := by
        rcases le_total (p : ℝ) (τ (i + 1) - 1) with hm | hm
        · rw [min_eq_left hm]
          exact min_le_left _ _
        · rw [min_eq_right hm]
          exact (min_le_right _ _).trans (le_of_eq (by ring))
      refine hcap.trans (max_le ?_ ?_)
      · calc (p : ℝ) * a / h = p / h * a := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) ha'.le
      · calc (pureCap h : ℝ) * min ((p : ℝ) * a) (τ (i + 1) * a - a)
            ≤ pureCap h * (min (p : ℝ) (τ (i + 1) - 1) * a) := mul_le_mul_of_nonneg_left hmin hC
          _ = pureCap h * min (p : ℝ) (τ (i + 1) - 1) * a := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ha'.le
    | lev i =>
      simp only [rowOK, Nat.blt_eq] at hr
      show G (i + 1) - G 0 ≤ _
      rw [hG0, sub_zero]
      refine Certificates.Row3Grid.levCap_sound ?_
      rw [hpoint hr]
      exact mesh_levFacts hP h60060 ha' (hτ1 hr).le hnloa hnhia
  -- The total mass bounds the excess.
  have hbound := Certificates.Row3Grid.leaf_sound hL G hG0 hmono hsite hrow
  have hGN : G (size L) * a = P (τ (size L) * a) := by
    simp only [hG]
    field_simp
  have hτN : τ (size L) = (top L).val := by
    simp only [hτ]
    ring
  have hc : (67 / 220 : ℝ) ≤ τ (size L) * a := by
    rw [hτN, hT]
    nlinarith
  have := profile_monotone hP.toIsProfile hc
  nlinarith [mul_le_mul_of_nonneg_right hbound ha'.le]

end Erdos361.Row3
