module

public import Erdos361.Certificates.T4Generator.Pure
public import Erdos361.UpperBound.General.HalfWord
public import Erdos361.UpperBound.Rows.Row19.Families

import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The pure-word rows

A pure-word row caps one window by `h = 2 m` copies of itself. Word omission and Kneser in the
stabilizer quotient give an order `e ∤ n` where the projected window `A` satisfies
`2 + h (|A| - 1) + f ≤ e`, and the window holds at most `|A|` label periods. This is the
single-slot form of `halfWordWindowCap`, which needs `h` divisible by four. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row19

open Erdos361.Certificates Erdos361.Certificates.T4Generator
open OpenMathAgents (sumFinset mem_sumFinset_iff)

/-- A family sumset is the pointwise sum of the family of finsets. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- **Single-slot half-word cap.** For a word of `2 * m` copies of one window, pass to the
stabilizer quotient. The doubled half-word misses the target, so Kneser and reflection bound
the rank of the projected window, and each label contributes at most one label period. -/
theorem pureWordWindowCap {S : AddSubmonoid ℕ} {n x T m : ℕ}
    (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S) (hm : 0 < m)
    (hbudget : (2 * m) * T + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧ ¬ e ∣ n ∧
      let A := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
      0 ∈ A ∧ 2 + 2 * m * (A.card - 1) + halfWordFixedPointCorrection e n ≤ e ∧
      (rowResidues S x T).card ≤ A.card * (x / e) := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  let R := fun _ : Fin (m + m) => rowResidues S x T
  have ht : ∑ _i : Fin (m + m), T = (2 * m) * T := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, two_mul]
  have hmiss := Shared.wordOmission S n x _ (fun _ : Fin (m + m) => T) hn hxS hx (by rwa [ht])
  obtain ⟨e, hex, he, hpre, haper, _, _, hsize⟩ :=
    Shared.kneserZModQuotient x _ R (by omega) (fun _ => ⟨0, zero_mem_rowResidues S x T⟩)
  let _ : NeZero e := ⟨he.ne'⟩
  let π : ZMod x → ZMod e := ZMod.cast
  let A := (rowResidues S x T).image π
  let X := ∑ _ : Fin m, A
  have h0 : (0 : ZMod e) ∈ A :=
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x T, ZMod.cast_zero⟩
  have hXX : sumFinset (fun i => (R i).image π) = X + X := by
    rw [sumFinset_eq_sum, Fin.sum_univ_add]
  have hXmiss : (n : ZMod e) ∉ X + X := by
    intro h
    apply hmiss
    apply (hpre (n : ZMod x)).mpr
    change π (n : ZMod x) ∈ sumFinset (fun i => (R i).image π)
    rwa [hXX, show π (n : ZMod x) = (n : ZMod e) from ZMod.cast_natCast hex n]
  have hX0 : (0 : ZMod e) ∈ X := by
    have h := (mem_sumFinset_iff (fun _ : Fin m => A) 0).mpr ⟨fun _ => 0, fun _ => h0, by simp⟩
    rwa [sumFinset_eq_sum] at h
  have hndvd : ¬ e ∣ n := by
    intro h
    apply hXmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr h]
    simpa using Finset.add_mem_add hX0 hX0
  have hXaper : Aperiodic (sumFinset (fun _ : Fin m => A)) := by
    rw [sumFinset_eq_sum]
    exact Shared.Aperiodic.of_add (hXX ▸ haper)
  have hK := Shared.sum_card_le_of_aperiodic (by omega : 1 ≤ m) (fun _ : Fin m => A)
    (fun _ => ⟨0, h0⟩) hXaper
  replace hK : m * A.card ≤ X.card + (m - 1) := by
    calc m * A.card = ∑ _i : Fin m, A.card := by simp
      _ ≤ (sumFinset (fun _ : Fin m => A)).card + (m - 1) := hK
      _ = X.card + (m - 1) := by rw [sumFinset_eq_sum]
  have hupper : 2 * X.card + halfWordFixedPointCorrection e n ≤ e := by
    have hparity := Shared.halfWordZMod e n X hXmiss
    unfold halfWordFixedPointCorrection
    split
    · exact hparity.1 ‹Odd e›
    · split
      · exact hparity.2 (Nat.not_odd_iff_even.mp ‹¬ Odd e›) ‹Even n›
      · have h := Shared.halfWord X (n : ZMod e) hXmiss
        rw [ZMod.card] at h
        omega
  have hA : 0 < A.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hsplit : m * (A.card - 1) + m = m * A.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hA]
  have hrank : 2 + 2 * m * (A.card - 1) + halfWordFixedPointCorrection e n ≤ e := by
    rw [Nat.mul_assoc]
    omega
  have hcount : (rowResidues S x T).card ≤ A.card * (x / e) := by
    apply Nat.le_of_mul_le_mul_right _ he
    rw [Nat.mul_assoc, Nat.div_mul_cancel hex]
    exact hsize ⟨0, by omega⟩
  exact ⟨e, he, hex, hndvd, h0, hrank, hcount⟩

/-- The fixed-point correction at an even target is the one at `420`. -/
theorem halfWordFixedPointCorrection_of_even {e n : ℕ} (hn : Even n) :
    halfWordFixedPointCorrection e n = halfWordFixedPointCorrection e 420 := by
  simp [halfWordFixedPointCorrection, hn, show Even 420 from ⟨210, rfl⟩]

/-- **Pure-word window cap.** If `2 m` copies of the window at `t` fit strictly within the
budget `1 + a`, the window mass is at most `a ρ`, for any `ρ` that bounds `k / e` at every
order `e ∤ 420` and rank `k` that the single-slot half-word cap allows. -/
theorem windowMass_le_pure {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t ρ : ℝ} {m : ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) (hm : 0 < m) (ht : 0 ≤ t) (hbudget : (2 * m : ℝ) * t < 1 + a)
    (hρ : ∀ e k : ℕ, 0 < e → ¬ e ∣ 420 → 1 ≤ k →
      2 + 2 * m * (k - 1) + halfWordFixedPointCorrection e 420 ≤ e → (k : ℝ) ≤ ρ * e) :
    windowMass P a t ≤ a * ρ := by
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha
  have hx₀ : ∀ᶠ n in U, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hb : ∀ᶠ n in U, (2 * m : ℝ) * t - 1 < (x n : ℝ) / n :=
    hx.tendsto.eventually (lt_mem_nhds (by linarith))
  have hTs : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    ((tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop).mono_left
      hP.le_atTop
  refine le_of_tendsto_of_tendsto
    (Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx _ t hTs)
    (hx.tendsto.mul_const ρ) ?_
  filter_upwards [hP.le_atTop (eventually_gt_atTop 0), hx.mem, hx₀, hP.omits, h420, hb]
    with n hn₀ hxS hx0 hmiss hdiv hb'
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
  have hstrict := (lt_div_iff₀ hn').mp hb'
  have hfloor := Nat.floor_le (show 0 ≤ t * n by positivity)
  have hbudget' : (2 * m) * ⌊t * n⌋₊ + 1 ≤ n + x n := by
    have hm' : (0 : ℝ) ≤ 2 * m := by positivity
    have hlt : ((2 * m * ⌊t * n⌋₊ : ℕ) : ℝ) < n + x n := by
      push_cast
      nlinarith only [hstrict, hfloor, hm']
    exact_mod_cast hlt
  obtain ⟨e, he, hex, hne, h0, hrank, hcount⟩ := pureWordWindowCap hxS hx0 hmiss hm hbudget'
  let A := (rowResidues (S n) (x n) ⌊t * n⌋₊).image (ZMod.cast : ZMod (x n) → ZMod e)
  change 0 ∈ A at h0
  change 2 + 2 * m * (A.card - 1) + halfWordFixedPointCorrection e n ≤ e at hrank
  change (rowResidues (S n) (x n) ⌊t * n⌋₊).card ≤ A.card * (x n / e) at hcount
  have hcorr := halfWordFixedPointCorrection_of_even (e := e)
    (even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans hdiv))
  have hkρ := hρ e A.card he (fun h => hne (h.trans hdiv)) (Finset.card_pos.mpr ⟨0, h0⟩)
    (hcorr ▸ hrank)
  rw [div_le_iff₀ hn', div_mul_eq_mul_div, div_mul_cancel₀ _ hn'.ne']
  have hq : ((x n / e : ℕ) : ℝ) * e = x n := by exact_mod_cast Nat.div_mul_cancel hex
  have hc : ((rowResidues (S n) (x n) ⌊t * n⌋₊).card : ℝ) ≤ A.card * (x n / e : ℕ) := by
    exact_mod_cast hcount
  calc ((rowResidues (S n) (x n) ⌊t * n⌋₊).card : ℝ)
      ≤ A.card * (x n / e : ℕ) := hc
    _ ≤ ρ * e * (x n / e : ℕ) := mul_le_mul_of_nonneg_right hkρ (Nat.cast_nonneg _)
    _ = x n * ρ := by rw [← hq]; ring

/-- A rank that the single-slot half-word cap allows at an order `e ∤ 420` is covered by a
checked right side at the greatest scale. -/
theorem pureRank_le {h e k : ℕ} {hi rhs : NQ} (h4 : 4 ≤ h) (he : 0 < e) (hd : ¬ e ∣ 420)
    (hrank : 2 + h * (k - 1) + halfWordFixedPointCorrection e 420 ≤ e)
    (hloop : (List.range 201).all (fun e => e == 0 || 420 % e == 0 ||
      NQ.le (NQ.nsmul (pureRankCap h e) hi) (NQ.nsmul e rhs)) = true)
    (htail : NQ.le (NQ.nsmul (h + 198) hi) (NQ.nsmul (201 * h) rhs) = true) :
    (k : ℝ) * hi.val ≤ e * rhs.val := by
  have hhi : (0 : ℝ) ≤ hi.val := by exact_mod_cast NQ.val_nonneg _
  have hf : 1 ≤ halfWordFixedPointCorrection e 420 := by
    simp only [halfWordFixedPointCorrection, show Even 420 from ⟨210, rfl⟩, ite_true]
    split_ifs <;> omega
  by_cases hsmall : e < 201
  · have he' := List.all_eq_true.mp hloop e (List.mem_range.mpr hsmall)
    have hmod : 420 % e ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp only [Bool.or_eq_true, beq_iff_eq, he.ne', hmod, false_or] at he'
    have hcap : k ≤ pureRankCap h e := by
      have hcorr : halfWordFixedPointCorrection e 420 = if e % 2 = 1 then 1 else 2 := by
        unfold halfWordFixedPointCorrection
        by_cases hodd : e % 2 = 1
        · simp [Nat.odd_iff.mpr hodd, hodd]
        · simp [Nat.odd_iff, hodd, show Even 420 from ⟨210, rfl⟩]
      rw [hcorr] at hrank
      unfold pureRankCap
      have hmul : (k - 1) * h ≤ e - 2 - (if e % 2 = 1 then 1 else 2) := by
        rw [Nat.mul_comm]
        omega
      have := (Nat.le_div_iff_mul_le (by omega : 0 < h)).mpr hmul
      omega
    have h1 := cast_le he'
    rw [NQ.val_nsmul, NQ.val_nsmul] at h1
    have hcapR : (k : ℝ) ≤ pureRankCap h e := by exact_mod_cast hcap
    push_cast at h1
    nlinarith only [h1, hcapR, hhi]
  · have h1 := cast_le htail
    rw [NQ.val_nsmul, NQ.val_nsmul] at h1
    push_cast at h1
    have hk : (h : ℝ) * k ≤ h + e - 3 := by
      have hnat : h * k ≤ h + e - 3 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · omega
        · have hsplit : h * (k - 1) + h = h * k := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hk]
          omega
      have : ((h * k : ℕ) : ℝ) ≤ ((h + e - 3 : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    have hh : (4 : ℝ) ≤ h := by exact_mod_cast h4
    have he201 : (201 : ℝ) ≤ e := by exact_mod_cast (not_lt.mp hsmall)
    have hrhs : (0 : ℝ) ≤ rhs.val := by exact_mod_cast NQ.val_nonneg _
    -- `201 h k u ≤ 201 (h + e - 3) u ≤ (h + 198) e u ≤ 201 h e rhs`.
    have hstep : 201 * ((h : ℝ) + e - 3) ≤ ((h : ℝ) + 198) * e := by nlinarith only [hh, he201]
    have hmain : 201 * (h : ℝ) * (k * hi.val) ≤ 201 * h * (e * rhs.val) := by
      calc 201 * (h : ℝ) * (k * hi.val) = 201 * ((h : ℝ) * k) * hi.val := by ring
        _ ≤ 201 * ((h : ℝ) + e - 3) * hi.val := by gcongr
        _ ≤ ((h : ℝ) + 198) * e * hi.val := by gcongr
        _ = e * (((h : ℝ) + 198) * hi.val) := by ring
        _ ≤ e * (201 * h * rhs.val) := by gcongr
        _ = 201 * h * (e * rhs.val) := by ring
    exact le_of_mul_le_mul_left hmain (by positivity)

/-- **Pure-word rows.** A recognized pure-word row holds at every minimum scale of its cell. -/
theorem pureRow_holds {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {cutoff lo hi : NQ}
    (hlo : (0 : ℝ) < lo.val) (hla : (lo.val : ℝ) ≤ a) (hah : a ≤ hi.val) {size : ℕ}
    {b : BaseRow} (h : pureRowOK cutoff lo hi size b = true) :
    b.row.Holds size (generatorWindows P a cutoff.val) := by
  have ha : 0 < a := hlo.trans_le hla
  unfold pureRowOK at h
  split at h
  · rename_i j w _
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hj, hd⟩, heven⟩, h4⟩, hbud⟩, hloop⟩, htail⟩ := h
    unfold Row.Holds
    rw [sum_unitDiff hd, Finset.sum_sub_distrib]
    simp only [reduceCtorEq, ite_false, Finset.sum_const_zero, sub_zero, Finset.sum_ite_eq',
      Finset.mem_range, hj, ite_true, generatorWindows]
    have hrhs : (0 : ℝ) ≤ b.row.rhs.val := by exact_mod_cast NQ.val_nonneg _
    set t := (cutoff.val : ℝ) - (j : ℝ) * a with ht
    rcases le_or_gt t a with hta | hta
    · have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
      rw [windowMass, hz t hta, hz (t - a) (by linarith)]
      simpa using hrhs
    have hbud := (NQ.lt_iff _ _).mp hbud
    rw [NQ.val_nsmul, NQ.val_tsub, NQ.val_nsmul, NQ.val_add, NQ.val_ofNat] at hbud
    have hbudR : (w : ℝ) * max ((cutoff.val : ℝ) - j * lo.val) 0 < 1 + lo.val := by
      exact_mod_cast hbud
    have hjl : t ≤ max ((cutoff.val : ℝ) - j * lo.val) 0 := by
      refine le_trans ?_ (le_max_left _ _)
      have : (j : ℝ) * lo.val ≤ j * a := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg _)
      linarith
    obtain ⟨m, rfl⟩ : ∃ m, w = 2 * m := ⟨w / 2, by omega⟩
    have hhi : (0 : ℝ) < hi.val := ha.trans_le hah
    have hw : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_nonneg _
    have hbudget : (2 * m : ℝ) * t < 1 + a := by
      have := mul_le_mul_of_nonneg_left hjl hw
      push_cast at this hbudR
      linarith
    have hcap := windowMass_le_pure (ρ := b.row.rhs.val / hi.val) hP h420 ha (by omega)
      (by linarith) hbudget fun e k he hd hk hrank => by
        have := pureRank_le h4 he hd hrank hloop htail
        rw [div_mul_eq_mul_div, le_div_iff₀ hhi]
        linarith
    calc windowMass P a t ≤ a * (b.row.rhs.val / hi.val) := hcap
      _ ≤ hi.val * (b.row.rhs.val / hi.val) := by gcongr
      _ = b.row.rhs.val := by field_simp
  · simp at h

/-- The pure-word rows of every ledger run hold. -/
theorem ledgerFamilyRows_pure : LedgerFamilyRows .pure := by
  intro r hr U S P a hP hS _ c hc hclo hchi b hb hfam
  have hcell := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_pureOK r hr) c hc
  have hrow := List.all_eq_true.mp hcell b hb
  simp only [hfam, decide_true, Bool.not_true, Bool.false_or] at hrow
  have hel := List.all_eq_true.mp (List.all_eq_true.mp ledgerRuns_elementaryOK r hr) c hc
  simp only [Bool.and_eq_true] at hel
  have hpos : (0 : ℝ) < c.lo.val := by
    have h := (NQ.lt_iff _ _).mp hel.1
    rw [NQ.val_ofNat] at h
    exact_mod_cast h
  exact pureRow_holds hP (hS.mono fun n h => h.1) hpos hclo hchi hrow

end Erdos361.Row19
