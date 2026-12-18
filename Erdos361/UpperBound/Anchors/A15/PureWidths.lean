module

public import Erdos361.UpperBound.Anchors.A15.TripledWidths
public import Erdos361.Certificates.A15Powers.Supports
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical width rows from the pure-power tails -/

@[expose] public section

open Filter

namespace Erdos361.A15

open Shared T6 Certificates Certificates.A15Powers

private theorem floorValue_cast (g : Gate) (h m : ℕ) :
    ((NQ.divNat (NQ.tsub (NQ.ofNat 1) (height g h)) m).val : ℝ) =
      max (1 - ((height g h).val : ℝ)) 0 / (m : ℝ) := by
  simp [NQ.val_divNat, NQ.val_tsub, NQ.val_ofNat, Rat.cast_max]

private theorem complement_add {g : Gate} (hb : g.target < g.order) (m r : ℕ) :
    (m : ZMod g.order) * (r : ZMod g.order) + (complement g m r : ZMod g.order) =
      (g.target : ZMod g.order) := by
  have hd : 0 < g.order := by omega
  have hsub : m * r % g.order ≤ g.order + g.target := by
    have := Nat.mod_lt (m * r) hd
    omega
  rw [complement]
  change (m : ZMod g.order) * (r : ZMod g.order) +
    (((g.order + g.target - (m * r) % g.order) % g.order : ℕ) : ZMod g.order) = _
  rw [ZMod.natCast_mod, Nat.cast_sub hsub, Nat.cast_add, ZMod.natCast_self,
    zero_add, ZMod.natCast_mod, Nat.cast_mul]
  abel

private theorem tail_at_target_ge_one {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {d u : ℕ} {b : ZMod d} (hP : StandingProfile U S P a)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b)
    (h : ProfileTail U S (u : ZMod d) b H) : 1 ≤ H := by
  by_contra! hlt
  have he : 0 < (1 - H) / 2 := by linarith
  obtain ⟨n, htail, ht, hn⟩ := ((h _ he).and (hb.and hP.omits)).exists
  apply hn (htail n ht _)
  calc
    (H + (1 - H) / 2) * (n : ℝ) ≤ 1 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    _ = n := one_mul _

/-- Complementary tails and symmetric pure hits give every physical width row.
The zero label uses the minimum-scale packing bound. -/
theorem pure_widthRows_of_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {g : Gate} {u : ℕ} {E : Finset ℕ} {core : List ℕ}
    (D : DenseMassData U S P a g.cutoff.val g.order u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod g.order))
    (hlo : (g.scaleLo.val : ℝ) ≤ a) (hlos : (g.scaleLo.val : ℝ) ≤ g.cutoff.val)
    (hb₀ : 0 < g.target) (hb' : g.target < g.order)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod g.order) * (n : ZMod g.order) = g.target)
    (htail : ∀ h, 2 ≤ h → h ≤ g.tailLimit → ∀ r ∈ power g.order core h,
      ProfileTail U S (u : ZMod g.order) (r : ZMod g.order) (height g h).val) :
    WidthRows g core (fun r => if r = 0 ∨ r ∈ E then D.mass r else 0) := by
  have hd : 0 < g.order := by omega
  have hs : (0 : ℝ) ≤ g.cutoff.val := by exact_mod_cast NQ.val_nonneg g.cutoff
  have hfloor {r : ℕ} (hr : r ∈ E) {f : ℝ} (hf : Floor g core r f) : f ≤ D.height r := by
    cases hf with
    | scale => exact hlo.trans (first_height_ge_minimum D hP hr)
    | tail hh hh' hm _hm' hreach =>
      rename_i h m
      have H₀ : (0 : ℝ) ≤ (height g h).val := by exact_mod_cast NQ.val_nonneg _
      have Hfirst : 1 - (height g h).val ≤ (m : ℝ) * D.height r := by
        have h := first_word_ge_of_tail D hP hu H₀ (htail h hh hh' _ hreach) hb
          (fun _ : Fin m => r) (fun _ => hr) (by
            simpa [Finset.sum_const, nsmul_eq_mul] using complement_add hb' m r)
        simpa [Finset.sum_const, nsmul_eq_mul] using h
      rw [floorValue_cast]
      exact (div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
        (max_le (by simpa only [mul_comm] using Hfirst)
          (mul_nonneg (D.height_mem r hr).1 (Nat.cast_nonneg m)))
  have hfloor₀ {f : ℝ} (hf : Floor g core 0 f) : f ≤ min a (g.cutoff.val : ℝ) := by
    cases hf with
    | scale => exact le_min hlo hlos
    | tail hh hh' _hm _hm' hreach =>
      rename_i h m
      have htarget := complement_add hb' m 0
      simp only [Nat.cast_zero, mul_zero, zero_add] at htarget
      have Htail := htail h hh hh' _ hreach
      rw [htarget] at Htail
      have Hone := tail_at_target_ge_one hP hb Htail
      rw [floorValue_cast, max_eq_right (sub_nonpos.mpr Hone), zero_div]
      exact (by exact_mod_cast NQ.val_nonneg g.scaleLo : (0 : ℝ) ≤ g.scaleLo.val).trans
        (le_min hlo hlos)
  constructor
  · intro r _ f hf
    by_cases hr₀ : r = 0
    · subst r
      simp only [true_or, ite_true]
      exact le_max_of_le_left (D.zero_mass.trans (sub_le_sub_left (hfloor₀ hf) _))
    by_cases hr : r ∈ E
    · simp only [hr, or_true, ite_true]
      exact le_max_of_le_left ((D.packing r hr).trans (sub_le_sub_left (hfloor hr hf) _))
    · simp only [hr₀, hr, or_self, ite_false]
      exact le_max_right _ _
  · intro r _ f hf k hk _ hmod
    have hr₀ : r ≠ 0 := by
      rintro rfl
      simp at hmod
      omega
    by_cases hr : r ∈ E
    · simp only [hr, or_true, ite_true]
      have hres : (k : ZMod g.order) * (r : ZMod g.order) = (g.target : ZMod g.order) := by
        rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmod]
      exact le_max_of_le_left (width_le_symmetric D hP hs hd hk hu hb hr (hfloor hr hf) hres)
    · simp only [hr₀, hr, or_self, ite_false]
      exact le_max_right _ _

end Erdos361.A15
