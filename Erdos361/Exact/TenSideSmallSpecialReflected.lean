module

public import Erdos361.UpperBound.Rows.Row26.GateSpecialOrders
import all Erdos361.UpperBound.Rows.Row26.GateReflected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict reflected bounds for the special doubled orders -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared T6 A15 Row26 Certificates.Row26Doubled

/-- At order nine the larger donor pays for both donor widths. -/
private theorem ten_side_nine_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s H : ℝ} {u b x y z tx ty tz : ℕ} {E : Finset ℕ} {T : List ℕ}
    (D : DenseMassData U S P a s 9 u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod 9)) (hH : 0 ≤ H) (ha : 133 / 5720 ≤ a) (hs₁ : 133 / 440 ≤ s)
    (hs₂ : s ≤ 7 / 23) (hbudget : (2993 / 5720 : ℝ) ≤ 1 - H)
    (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod 9) (t : ZMod 9) H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod 9) * (n : ZMod 9) = (b : ZMod 9))
    (hsum : ((9 : ℕ) : ℝ) * P s = D.mass 0 + D.mass x + D.mass y + D.mass z)
    (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E)
    (hx₃ : ((3 : ℕ) : ZMod 9) * (x : ZMod 9) = (b : ZMod 9))
    (hy₃ : ((3 : ℕ) : ZMod 9) * (y : ZMod 9) = (b : ZMod 9))
    (htx : tx ∈ T) (hhx : (2 * x + tx) % 9 = b) (hty : ty ∈ T) (hhy : (2 * y + ty) % 9 = b)
    (htz : tz ∈ T) (hhz : (4 * z + tz) % 9 = b) : P s ≤ Row26.bound s - 1 / 100000 := by
  unfold Row26.bound
  push_cast at hsum
  have hcx := repetition_height D hP hu hH hbudget (htail tx htx) hb hx hhx
  have hcy := repetition_height D hP hu hH hbudget (htail ty hty) hb hy hhy
  have hcz := repetition_height D hP hu hH hbudget (htail tz htz) hb hz hhz
  push_cast at hcx hcy hcz
  have hs₀ : (0 : ℝ) ≤ s := by linarith only [hs₁]
  have hlam : (133 / 5720 : ℝ) ≤ min a (min (1 - ((3 : ℕ) : ℝ) * s) s) := by
    push_cast
    exact le_min ha (le_min (by linarith only [hs₂]) (by linarith only [hs₁]))
  have hreflect {w : ℕ} (hw : w ∈ E) (hw₃ : ((3 : ℕ) : ZMod 9) * (w : ZMod 9) = (b : ZMod 9))
      (hcw : (2993 / 5720 : ℝ) ≤ 2 * D.height w) :
      D.mass 0 + 3 * D.mass w ≤ s - 133 / 5720 := by
    have h := zero_reflection D D hP hu hb hw (k := 3) (by norm_num) hw₃ hs₀ le_rfl
      (by linarith only [hs₂]) (by push_cast; linarith only [hs₂])
    have htrim : max 0 ((1 - s) / ((3 : ℕ) : ℝ) - D.height w) ≤ 0 :=
      max_le le_rfl (by push_cast; linarith only [hs₁, hcw])
    push_cast at h htrim
    linarith only [h, htrim, hlam]
  have hrx := hreflect hx hx₃ hcx
  have hry := hreflect hy hy₃ hcy
  have hpz := D.packing z hz
  have hmx := D.mass_nonneg x
  have hmy := D.mass_nonneg y
  rcases le_total (D.mass x) (D.mass y) with h | h
  · linarith only [hsum, hry, h, hmx, hmy, hpz, hcz, hs₁, hs₂]
  · linarith only [hsum, hrx, h, hmx, hmy, hpz, hcz, hs₁, hs₂]

private theorem ten_side_nine_reflected :
    ReflectedCapOn 9 (133 / 440) (fun s => Row26.bound s - 1 / 100000) := by
  intro U S P a s H u b E D hP hu hH ha has hs₁ hs₂ hbudget L A hmem htail hAE hb
  simp only [specialReflected, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ |
    ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  all_goals first
    | exact absurd h (by norm_num)
    | subst hAE
  · exact ten_side_nine_bound (x := 1) (y := 4) (z := 5) (tx := 1) (ty := 4) (tz := 1) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ten_side_nine_bound (x := 1) (y := 7) (z := 8) (tx := 1) (ty := 7) (tz := 7) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ten_side_nine_bound (x := 4) (y := 7) (z := 2) (tx := 4) (ty := 7) (tz := 4) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc]; ring)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ten_side_nine_bound (x := 2) (y := 8) (z := 1) (tx := 2) (ty := 8) (tz := 2) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc]; ring)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ten_side_nine_bound (x := 2) (y := 5) (z := 7) (tx := 2) (ty := 5) (tz := 5) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc])
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ten_side_nine_bound (x := 5) (y := 8) (z := 4) (tx := 5) (ty := 8) (tz := 8) D hP hu hH ha hs₁
      hs₂ hbudget htail hb (by rw [D.total]; simp [Finset.sum_insert, add_assoc]; ring)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


/-- The reflected supports leave a common saving below the ramp. -/
theorem ten_side_small_reflected {e : ℕ} (he : e ∈ ([9, 13, 17, 19] : List ℕ)) :
    ReflectedCapOn e (133 / 440) (fun s => Row26.bound s - 1 / 100000) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ten_side_nine_reflected
  · exact reflectedCap_thirteen_of_bounds (τ := 1 / 68640) le_rfl (by norm_num)
      (by intro s hs; linarith)
      (by intro s _ hs; unfold Row26.bound; linarith)
      (by intro s _ _; unfold Row26.bound; linarith)
  all_goals exact reflectedCapOn_of_absent fun _ _ _ h => by simp [specialReflected] at h

end Erdos361.Reciprocal
