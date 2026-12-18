module

public import Erdos361.Certificates.Row24Signed.X7Checker
public import Erdos361.Certificates.Row24Signed.Sound
public import Erdos361.UpperBound.General.Windows
public import Erdos361.UpperBound.Rows.Row24.LowStepFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: the X7 donor threshold and shell checks -/

@[expose] public section

open Filter

namespace Erdos361.Row24

open Shared Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

def packingType (D : A10.PrefixDonor U S P a (s - 3 * a)) : X7Type :=
  ⟨D.d, D.k, D.r.val⟩

/-- All small types have an entry in the wedge table. -/
theorem packingType_mem (D : A10.PrefixDonor U S P a (s - 3 * a))
    (hprod : D.d * D.k ≤ 5) : packingType D ∈ x7Types := by
  obtain ⟨b, d, k, r, hb, ht, hmass, hd, hk, hspan, hr, hclass, L, R, hL, hR, hfill⟩ := D
  change d * k ≤ 5 at hprod
  have hd₅ : d ≤ 5 := (Nat.le_mul_of_pos_right _ hk).trans hprod
  have hk₅ : k ≤ 5 := (Nat.le_mul_of_pos_left _ hd).trans hprod
  let _ : NeZero d := ⟨hd.ne'⟩
  have hr₀ : r.val < d := ZMod.val_lt r
  change (⟨d, k, r.val⟩ : X7Type) ∈ x7Types
  generalize hr' : r.val = c at hr₀ ⊢
  interval_cases d <;> interval_cases k <;> norm_num at hprod <;>
    interval_cases c <;> simp_all [x7Types]

theorem x7_left_val (D : A10.PrefixDonor U S P a (s - 3 * a)) (h : ℕ) :
    ((packingType D).left h).val ⟨a, s, P (s - 3 * a), D.b - a⟩ = D.left h := by
  simp [X7Type.left, packingType, A10.PrefixDonor.left]

theorem x7_right_val (D : A10.PrefixDonor U S P a (s - 3 * a)) (h : ℕ) :
    ((packingType D).right h).val ⟨a, s, P (s - 3 * a), D.b - a⟩ = D.right h := by
  simp [X7Type.right, packingType, A10.PrefixDonor.right]

private theorem x7_constraints (D : A10.PrefixDonor U S P a (s - 3 * a))
    (hw : D.b - a ≤ (D.d : ℝ) * (D.k + 1) * P (s - 3 * a))
    (ha : 0 < a) (hs : s ≤ 1) (hp : 0 < P (s - 3 * a)) (hp₁ : P (s - 3 * a) ≤ 1)
    (hfloor : (5 * s - 1) / 11 - a < P (s - 3 * a)) {c : Cell} (hc : c.Mem a s)
    {q : ℕ} (hleft : ∀ h, q ≤ h → 1 ≤ D.left h)
    (hright : ∀ h, h < q → 2 * D.k ≤ h → (h : ZMod D.d) * D.r = 0 → D.right h ≤ 1) :
    ∀ f ∈ c.x7Constraints (packingType D) q, 0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩ := by
  let _ : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hspan := D.span
  have hroom := D.b_le
  have hba := D.b_ge
  obtain ⟨hsLo, hsHi, haLo, haHi⟩ := hc
  change (c.aLoConst : ℝ) + c.aLoSlope * s ≤ a at haLo
  change a ≤ (c.aHiConst : ℝ) + c.aHiSlope * s at haHi
  intro f hf
  simp only [Cell.x7Constraints, List.append_assoc, List.mem_append] at hf
  rcases hf with hf | hf | hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Form.val_sub, Form.val_add, Form.val_smul, Form.val_const, val_least, val_cutoff, val_mass,
        val_span, val_ramp, packingType, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, sub_nonneg] <;> linarith
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hf
    have hh' := List.mem_filter.mp hh
    obtain ⟨j, hj, heq⟩ := List.mem_range'.mp hh'.1
    have har : 2 * D.k ≤ h := by
      dsimp [packingType] at heq
      omega
    have hres : (h : ZMod D.d) * D.r = 0 := by
      have hh₀ := (ZMod.natCast_eq_zero_iff (h * D.r.val) D.d).mpr
        (Nat.dvd_of_mod_eq_zero (of_decide_eq_true hh'.2))
      simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hh₀
    simp only [X7Type.cut]
    split_ifs with hhq
    · simpa only [Form.val_sub, Form.val_const, Rat.cast_one, x7_right_val D, sub_nonneg] using
        hright h hhq har hres
    · simpa only [Form.val_sub, Form.val_const, Rat.cast_one, x7_left_val D, sub_nonneg] using
        hleft h (le_of_not_gt hhq)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      simp only [val_least, val_cutoff, val_mass, val_span] <;> linarith

/-- A checked X7 strip excludes the indicated type under excess. -/
theorem x7_false_of_strip (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hcap : WindowPairCap P a) (ha : 1 / 11 ≤ a) (ha' : a ≤ 1 / 5) (hs : s ≤ 4 / 9)
    (hex : (5 * s - 1) / 11 < P s) (D : A10.PrefixDonor U S P a (s - 3 * a))
    (hd : D.d ∣ 420) (hp : 0 < P (s - 3 * a)) (hfloor : (5 * s - 1) / 11 - a < P (s - 3 * a))
    (hw : D.b - a ≤ (D.d : ℝ) * (D.k + 1) * P (s - 3 * a))
    {types : List X7Type} (strip : X7Strip types) (hmem : packingType D ∈ types)
    (hc : strip.cell.Mem a s) : False := by
  obtain ⟨q, hq, hl, hr⟩ := packingDonor_threshold hP D h420 hd ha hp
  let ty := packingType D
  let x : Point := ⟨a, s, P (s - 3 * a), D.b - a⟩
  let τ := (1 + 7 * a) / 4
  let r := (5 * s - 1) / 11
  let l := 1 - D.right 5
  let u := 1 - D.left 5
  have hex' : r < P s := hex
  have hτ : x7Tau.val x = τ := by norm_num [x7Tau, x, τ]; ring
  have hE : x7Excess.val x = a + s - τ - r := by simp [x7Excess, hτ, r, x]
  have hp₁ : P (s - 3 * a) ≤ 1 :=
    (profile_le_self hP.toIsProfile (z := s - 3 * a) (by linarith only [ha, D.b_ge, D.b_le])).trans
      (by linarith only [ha, hs])
  have hcs := x7_constraints D hw (by linarith) (by linarith) hp hp₁ hfloor hc hl hr
  have hcheck := strip.checked ty hmem q hq
  have hshell (hk : D.k ≤ 2) (ht : 0 ≤ (cutoff.sub x7Tau).val x) :
      P s ≤ a + (s - τ) - max 0 (min s u - max τ l) / D.d :=
    profile_le_packingDonor_shell hP D h420 hd hcap ha ha'
      (by simpa only [Form.val_sub, val_cutoff, hτ, x, sub_nonneg] using ht) hk
  cases he : strip.evidenceAt ty q with
  | floor ws =>
    rw [he] at hcheck
    have h := witness_sound (x := x) hcheck hcs
    simp only [Form.val_sub, val_ramp, val_least, val_mass, x, sub_nonneg] at h
    exact hfloor.not_ge h
  | base wt wb =>
    rw [he] at hcheck
    simp only [X7Evidence.ok, Bool.and_eq_true, Nat.ble_eq] at hcheck
    have h := hshell hcheck.1.1 (witness_sound hcheck.1.2 hcs)
    have hb := witness_sound (x := x) hcheck.2 hcs
    simp only [Form.val_sub, Form.val_const, Rat.cast_zero, hE, zero_sub, neg_nonneg] at hb
    have hd₀ : (0 : ℝ) ≤ D.d := Nat.cast_nonneg _
    have hn := div_nonneg (le_max_left 0 (min s u - max τ l)) hd₀
    linarith only [hex', h, hb, hn]
  | shell wt ws =>
    rw [he] at hcheck
    simp only [X7Evidence.ok, Bool.and_eq_true, Nat.ble_eq] at hcheck
    have h := hshell hcheck.1.1 (witness_sound hcheck.1.2 hcs)
    have hd₀ : (0 : ℝ) < D.d := Nat.cast_pos.mpr D.d_pos
    have hn := div_nonneg (le_max_left 0 (min s u - max τ l)) hd₀.le
    have hb : 0 ≤ x7Excess.val x := by rw [hE]; linarith only [hex', h, hn]
    have hcs' : ∀ f ∈ strip.cell.x7Constraints ty q ++ [x7Excess], 0 ≤ f.val x := by
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hcs _ hf
      · simpa only [List.mem_singleton.mp hf] using hb
    let Δ := (D.d : ℝ) * (a + s - τ - r)
    have hdelta := allGates_sound hcs' hcheck.2
    have h₁ := hdelta ((cutoff.sub x7Tau).sub (x7Excess.smul ty.d)) (by simp [X7Type.shellGates])
    have h₂ := hdelta ((cutoff.sub ((Form.const 1).sub (ty.right 5))).sub (x7Excess.smul ty.d))
      (by simp [X7Type.shellGates])
    have h₃ := hdelta ((((Form.const 1).sub (ty.left 5)).sub x7Tau).sub (x7Excess.smul ty.d))
      (by simp [X7Type.shellGates])
    have h₄ := hdelta ((((Form.const 1).sub (ty.left 5)).sub ((Form.const 1).sub (ty.right 5))).sub
      (x7Excess.smul ty.d)) (by simp [X7Type.shellGates])
    have hleft : (ty.left 5).val x = D.left 5 := x7_left_val D 5
    have hright : (ty.right 5).val x = D.right 5 := x7_right_val D 5
    have htype : ty.d = D.d := rfl
    simp only [Form.val_sub, Form.val_smul, Form.val_const, Rat.cast_natCast, Rat.cast_one,
      val_cutoff, hτ, hE, hleft, hright, htype, x] at h₁ h₂ h₃ h₄
    change 0 ≤ s - τ - Δ at h₁
    change 0 ≤ s - l - Δ at h₂
    change 0 ≤ u - τ - Δ at h₃
    change 0 ≤ u - l - Δ at h₄
    have hgap : Δ + max τ l ≤ min s u := by
      rw [add_max]
      exact max_le (le_min (by linarith only [h₁]) (by linarith only [h₃]))
        (le_min (by linarith only [h₂]) (by linarith only [h₄]))
    have hcost : a + s - τ - r ≤ max 0 (min s u - max τ l) / D.d := by
      rw [le_div_iff₀ hd₀]
      have hgap' : Δ ≤ min s u - max τ l := by linarith
      simpa only [Δ, mul_comm] using hgap'.trans (le_max_right 0 _)
    linarith only [hex', h, hcost]

end Erdos361.Row24
