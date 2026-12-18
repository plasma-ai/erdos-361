module

public import Erdos361.UpperBound.Rows.Row16.R40TripleWidths
public import Erdos361.Certificates.Row16R40Triples.Sound
import Erdos361.Certificates.Row17DenseNormalize.Cover
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Apply the R40 small triple census to the physical profile -/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361.Row16

open Certificates (NQ)
open Certificates.Row16R40Triples (orders blocks knots support_bound)

private theorem small_orders {d b : ℕ} (hd : d = 8 ∨ d = 11 ∨ d = 14 ∨ d = 17)
    (hb₀ : 0 < b) (hb₁ : b < d) (hbdiv : b ∣ d) (hgcd : d.gcd 60 ∣ b) :
    (d, b) ∈ orders := by
  rcases hd with rfl | rfl | rfl | rfl <;> interval_cases b <;>
    first
    | decide
    | exact False.elim ((by decide : ¬ _ ∣ _) hbdiv)
    | exact False.elim ((by decide : ¬ _ ∣ _) hgcd)

/-- An exceptional triple at order 8, 11, 14 or 17 violates the R40 cutoff-block
benchmark once its doubled support has a common tail. -/
theorem r40_small_triple_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {d : ℕ} {C : Finset (ZMod d)} {l u : NQ}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hd : d = 8 ∨ d = 11 ∨ d = 14 ∨ d = 17)
    (hs : 0 ≤ s) (hsu : s ≤ (u.val : ℝ)) (hu : 3 * (u.val : ℝ) < 1)
    (hlo : (1 / 6 : ℚ) ≤ 2 * l.val) (hlu : (l, u) ∈ blocks knots)
    (hzero : 0 ∈ C) (hC : C.card = (d + 1) / 3)
    (hmiss : ∀ᶠ n : ℕ in U, (n : ZMod d) ∉ (3 : ℕ) • C)
    (htail : ∀ r ∈ C + C, LabelTail U S d r (2 * (u.val : ℝ))) :
    P s < (2 * (l.val : ℝ) - 1 / 6) / 7 := by
  classical
  have hd₀ : 7 ≤ d := by omega
  have hd₁ : d ≤ 20 := by omega
  have hdpos : 0 < d := by omega
  let _ : NeZero d := ⟨hdpos.ne'⟩
  obtain ⟨b₀, hb⟩ := eventually_targetLabel U d
  have hTrip : (3 : ℕ) • C = C + C + C := by
    rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, two_nsmul, one_nsmul]
  obtain ⟨n, hn, hnMiss⟩ := (hb.and hmiss).exists
  rw [hn, hTrip] at hnMiss
  have hb_ne : b₀ ≠ 0 := by
    intro hbz
    apply hnMiss
    rw [hbz]
    simpa only [add_zero] using Finset.add_mem_add (Finset.add_mem_add hzero hzero) hzero
  let b := d.gcd b₀.val
  have hbg : 0 < b := Nat.gcd_pos_of_pos_left _ hdpos
  have hbdiv : b ∣ d := Nat.gcd_dvd_left _ _
  have hblt : b < d := (Nat.le_of_dvd hdpos hbdiv).lt_of_ne (fun h => by
    have hf : b ∣ b₀.val := Nat.gcd_dvd_right d b₀.val
    rw [h] at hf
    exact hb_ne ((ZMod.val_eq_zero b₀).mp (Nat.eq_zero_of_dvd_of_lt hf (ZMod.val_lt b₀))))
  have hgcd : d.gcd 60 ∣ b := by
    obtain ⟨n, h60n, hbn⟩ := (h60.and hb).exists
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    rw [← hbn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left d 60)).mpr ((Nat.gcd_dvd_right d 60).trans h60n)
  obtain ⟨v, hv⟩ := Certificates.Row17DenseNormalize.exists_unit hd₀ hd₁ b₀ hb_ne
  let N (r : ZMod d) : ℕ := ((v : ZMod d) * r).val
  let raw (r : ℕ) : ZMod d := (↑v⁻¹ : ZMod d) * (r : ZMod d)
  have hrawN (r : ZMod d) : raw (N r) = r := by
    change (↑v⁻¹ : ZMod d) * (((v : ZMod d) * r).val : ZMod d) = r
    rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.inv_mul, one_mul]
  have hNraw {r : ℕ} (hr : r < d) : N (raw r) = r := by
    change ((v : ZMod d) * ((↑v⁻¹ : ZMod d) * (r : ZMod d))).val = r
    rw [← mul_assoc, Units.mul_inv, one_mul, ZMod.val_natCast_of_lt hr]
  have hNb : raw b = b₀ := by
    change (↑v⁻¹ : ZMod d) * (b : ZMod d) = b₀
    change (v : ZMod d) * b₀ = (b : ZMod d) at hv
    rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]
  have hinj : Set.InjOn N ↑C := fun r _ r' _ h => by
    rw [← hrawN r, h, hrawN]
  let E := (C.image N).erase 0
  have hN₀ : N 0 = 0 := by simp [N]
  have himage : insert 0 E = C.image N :=
    Finset.insert_erase (Finset.mem_image.mpr ⟨0, hzero, hN₀⟩)
  have hE : E ⊆ Finset.Ioo 0 d := by
    intro r hr
    obtain ⟨hr₀, hri⟩ := Finset.mem_erase.mp hr
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hri
    exact Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hr₀, ZMod.val_lt _⟩
  have hcard : E.card = (d + 1) / 3 - 1 := by
    rw [show E = (C.image N).erase 0 from rfl, Finset.card_erase_of_mem
      (Finset.mem_image.mpr ⟨0, hzero, hN₀⟩), Finset.card_image_of_injOn hinj, hC]
  have hrawC {r : ℕ} (hr : r ∈ insert 0 E) : raw r ∈ C := by
    rw [himage] at hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    simpa only [hrawN] using hq
  have hNC {r : ZMod d} (hr : r ∈ C) : N r ∈ insert 0 E := himage ▸ Finset.mem_image_of_mem _ hr
  have hcastHit {i j k h : ℕ} (hr : (i + j + h * k) % d = b) :
      raw i + raw j + h • raw k = b₀ := by
    have heq : raw (i + j + h * k) = b₀ := by
      change (↑v⁻¹ : ZMod d) * ((i + j + h * k : ℕ) : ZMod d) = b₀
      rw [← ZMod.natCast_mod (i + j + h * k) d, hr]
      exact hNb
    simpa only [raw, Nat.cast_add, Nat.cast_mul, mul_add, nsmul_eq_mul, mul_left_comm (↑v⁻¹ : ZMod d)] using heq
  have hadm : Certificates.Dense.Admissible d b E := by
    intro i hi j hj k hk hHit
    have h := hcastHit (h := 1) (by simpa only [one_mul] using hHit)
    rw [one_nsmul] at h
    exact hnMiss (h ▸ Finset.add_mem_add (Finset.add_mem_add (hrawC hi) (hrawC hj)) (hrawC hk))
  have hu' : 2 * u.val ≤ 1 := by exact_mod_cast (show 2 * (u.val : ℝ) ≤ 1 by
    have hnonneg : 0 ≤ (u.val : ℝ) := hsu.trans' hs
    linarith only [hu, hnonneg])
  obtain ⟨h, hcomp, hword, hscore⟩ := support_bound (small_orders hd hbg hblt hbdiv hgcd)
    hlu hE hcard hadm hlo hu'
  have hdecode {r : ZMod d} {i j k : ℕ} (hi : i ∈ insert 0 E) (hj : j ∈ insert 0 E)
      (hhit : (i + j + k * N r) % d = b) : b₀ - k • r ∈ C + C := by
    have H := hcastHit hhit
    rw [hrawN] at H
    exact Finset.mem_add.mpr ⟨raw i, hrawC hi, raw j, hrawC hj, eq_sub_of_add_eq H⟩
  have hmass := r40_triple_profile_le_widths hP hdpos hs hsu hu hb
    (fun r hr => by
      have hNout : N r ∉ insert 0 E := fun h => hr (hrawN r ▸ hrawC h)
      obtain ⟨i, hi, j, hj, hh⟩ := hcomp (N r) (ZMod.val_lt _) hNout
      simpa only [one_nsmul] using hdecode hi hj (k := 1) (by simpa only [one_mul] using hh))
    htail (h ∘ N) (fun r hr hlen => by
      obtain ⟨i, hi, j, hj, hh⟩ := hword (N r) (hNC hr) hlen
      exact hdecode hi hj hh)
  have hscore' := (Rat.cast_lt (K := ℝ)).mpr hscore
  simp only [Rat.cast_sum, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_one] at hscore'
  rw [himage, Finset.sum_image hinj] at hscore'
  unfold r40TripleWidth at hmass
  exact lt_of_mul_lt_mul_left (hmass.trans_lt hscore') (Nat.cast_nonneg d)

end Erdos361.Row16
