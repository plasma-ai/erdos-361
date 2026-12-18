module

public import Erdos361.Certificates.T1Conductor.Geometry
public import Erdos361.UpperBound.Rows.Row10.ConductorLabels
import Erdos361.Certificates.T1Conductor.Cover
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The certified upper-cutoff conductor caps at orders seven through thirteen -/

@[expose] public section

open Filter

namespace Erdos361.Row10

open Certificates.T1Conductor

/-- A nonzero order-nine target on multiples of six is three or six. -/
private theorem target_nine {U : Ultrafilter ℕ} {t : ZMod 9} (ht : t ≠ 0)
    (h6 : ∀ᶠ n in U, 6 ∣ n) (h : ∀ᶠ n : ℕ in U, (n : ZMod 9) = t) : t = 3 ∨ t = 6 := by
  obtain ⟨n, hn6, hn⟩ := (h6.and h).exists
  have hm : t.val % 3 = 0 := by
    rw [← hn, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)]
    exact Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 6).trans hn6)
  have hlt := ZMod.val_lt t
  have hpos : 0 < t.val := Nat.pos_of_ne_zero fun hp => ht (by
    rw [← ZMod.natCast_zmod_val t, hp, Nat.cast_zero])
  have hval : t.val = 3 ∨ t.val = 6 := by omega
  rcases hval with h3 | h6'
  · left
    rw [← ZMod.natCast_zmod_val t, h3]
    rfl
  · right
    rw [← ZMod.natCast_zmod_val t, h6']
    rfl

/-- The target type supplied to the conductor checker is reached by multiplying by a unit. -/
private theorem target_unit {U : Ultrafilter ℕ} {e : ℕ} [NeZero e] (he : Supported e) {t : ZMod e}
    (ht : t ≠ 0) (h6 : ∀ᶠ n in U, 6 ∣ n) (h : ∀ᶠ n : ℕ in U, (n : ZMod e) = t) :
    ∃ q : (ZMod e)ˣ, (q : ZMod e) * (target e : ZMod e) = t := by
  by_cases h9 : e = 9
  · subst e
    rcases target_nine ht h6 h with rfl | rfl
    · exact ⟨1, by norm_num [target]⟩
    · let q : (ZMod 9)ˣ := ⟨2, 5, by decide, by decide⟩
      exact ⟨q, by decide⟩
  · have hp : Nat.Prime e := by
      rcases he with rfl | rfl | rfl | rfl
      · decide
      · exact (h9 rfl).elim
      · decide
      · decide
    let : Fact (Nat.Prime e) := ⟨hp⟩
    exact ⟨Units.mk0 t ht, by simp [target, h9]⟩

/-- At each certified gate, its conductor bounds the standing profile at the right endpoint. -/
theorem profile_le_of_upper_conductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {e : ℕ} {g : Gate} (he : Supported e) (hg : g ∈ gates e)
    (hP : StandingProfile U S P a) (h6 : ∀ᶠ n in U, 6 ∣ n)
    (hC : HasConductor U S e g.ceiling.val) : P g.cutoff.val ≤ (g.bound.val : ℝ) := by
  have he0 : 0 < e := by rcases he with rfl | rfl | rfl | rfl <;> decide
  let : NeZero e := ⟨he0.ne'⟩
  have hb : target e < e := by rcases he with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hlo, hhi, hC0, hCs, hsum, -⟩ := gate_geometry he hg
  have hs0 : (0 : ℝ) ≤ g.cutoff.val := by linarith
  have ht := hC.labelTail
  obtain ⟨t, ht0, htarget⟩ := exists_nonzero_conductor_target hP (by linarith) ht
  obtain ⟨q, hq⟩ := target_unit he ht0 h6 htarget
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs0 e
  have hrows := conductorProfileRows he0 hP hL hs0 hC0 hCs hsum htarget ht
  have hcap := cap he hg (wordRows_of_relabeling hrows hb q hq)
  rw [sum_relabeling, sum_labelMass hP.toIsProfile hL] at hcap
  exact le_of_mul_le_mul_left hcap (Nat.cast_pos.mpr he0)

end Erdos361.Row10
