module

public import Erdos361.UpperBound.Outer.Bands.TrimGeometry
public import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reciprocal window and padding for the Lev trim -/

@[expose] public section

namespace Erdos361

/-- Every open interval of width more than (d B) with upper endpoint at most
the cutoff contains the reciprocal of an arity in any specified class modulo (d). -/
theorem exists_recip_in_compressedBandWindow {k d : ℕ} {s l u : ℝ} (hd : 0 < d)
    (hu0 : 0 < u) (hu : u ≤ s) (hwidth : (d : ℝ)*bandBase k s < u-l) (r : ℕ) :
    ∃ H : ℕ, 0 < H ∧ H ≡ r [MOD d] ∧ (H : ℝ)*l < 1 ∧ 1 < (H : ℝ)*u := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hex : ∃ H : ℕ, H ≡ r [MOD d] ∧ 1 < (H : ℝ)*u := by
    obtain ⟨m, hm⟩ := exists_nat_gt (1/u)
    refine ⟨r+d*m, ?_, ?_⟩
    · show (r+d*m)%d = r%d
      exact Nat.add_mul_mod_self_left ..
    · apply (div_lt_iff₀ hu0).mp
      apply hm.trans_le
      exact_mod_cast (Nat.le_mul_of_pos_left m hd).trans (Nat.le_add_left _ _)
  let H := Nat.find hex
  obtain ⟨hHmod, hHu⟩ := Nat.find_spec hex
  change 1 < (H : ℝ)*u at hHu
  have hH0 : 0 < H := by
    by_contra! h
    have hz : H = 0 := by omega
    rw [hz, Nat.cast_zero, zero_mul] at hHu
    norm_num at hHu
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH0
  refine ⟨H, hH0, hHmod, ?_, hHu⟩
  rcases le_or_gt H (k+d) with hsmall | hlarge
  · have hl : l < 1 / ((k : ℝ)+d) := by
      linarith [sub_le_mul_bandBase k (by omega : 1 ≤ d) s]
    have hcap : (H : ℝ) ≤ (k : ℝ)+d := by exact_mod_cast hsmall
    calc (H : ℝ)*l < H*(1 / ((k : ℝ)+d)) := mul_lt_mul_of_pos_left hl hHr
      _ ≤ ((k : ℝ)+d)*(1 / ((k : ℝ)+d)) :=
        mul_le_mul_of_nonneg_right hcap (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  · let G := H-d
    have hG : k+1 ≤ G := by dsimp [G]; omega
    have hGH : G+d = H := Nat.sub_add_cancel (by omega)
    have hGmod : G ≡ r [MOD d] := by
      refine Eq.trans (show G%d = H%d from ?_) hHmod
      rw [← hGH, Nat.add_mod_right]
    have hGu : (G : ℝ)*u ≤ 1 := by
      by_contra! h
      exact Nat.find_min hex (show G < H by dsimp [G]; omega) ⟨hGmod, h⟩
    have hG' : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
    have hGk : (k : ℝ)+1 ≤ G := by exact_mod_cast hG
    have hHk : (k : ℝ)+2 ≤ H := by exact_mod_cast (show k+2 ≤ H by omega)
    have hprod : ((k : ℝ)+1)*((k : ℝ)+2) ≤ (G : ℝ)*H := by gcongr
    have hgap : (d : ℝ)/((G : ℝ)*H) ≤ (d : ℝ)*bandBase k s := by
      calc (d : ℝ)/((G : ℝ)*H) ≤ d/(((k : ℝ)+1)*((k : ℝ)+2)) :=
            div_le_div_of_nonneg_left hd'.le (by positivity) hprod
        _ = (d : ℝ)*(1/(((k : ℝ)+1)*((k : ℝ)+2))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hd'.le
    have heq : 1/(G : ℝ) - 1/(H : ℝ) = d/((G : ℝ)*H) := by
      have hsum : (G : ℝ)+d = H := by exact_mod_cast hGH
      field_simp
      linarith
    have huG : u ≤ 1/(G : ℝ) := by
      rw [le_div_iff₀ hG']
      linarith
    have hl : l < 1/(H : ℝ) := by linarith
    exact (mul_lt_mul_of_pos_left hl hHr).trans_eq (mul_one_div_cancel hHr.ne')

/-- A reciprocal in a compressed window yields strict Lev endpoint margins
whenever the compression allowance fits. -/
theorem lev_straddle_of_compressedWindow {H κ : ℕ} {a b t Γ : ℝ}
    (hu : 0 < (a+b+t)/2) (hΔ : 0 ≤ b-a-t)
    (hκ : 2*(κ : ℝ)*((a+b+t)/2) ≤ 1)
    (hΓ : 2*Γ*((a+b+t)/2) ≤ b-a-t)
    (hL : (H : ℝ)*((a+b-t)/2) < 1) (hR : 1 < (H : ℝ)*((a+b+t)/2)) :
    2*κ ≤ H ∧ (H : ℝ)*a+Γ < 1 ∧ 1 < (H : ℝ)*b-Γ := by
  have hHκ : (2*(κ : ℝ)) < H := lt_of_mul_lt_mul_right (hκ.trans_lt hR) hu.le
  have hallow : 2*Γ ≤ (H : ℝ)*(b-a-t) := by
    apply le_of_mul_le_mul_right _ hu
    have h := mul_le_mul_of_nonneg_right hR.le hΔ
    nlinarith
  have hHκ' : (2*κ : ℕ) ≤ H := by exact_mod_cast hHκ.le
  exact ⟨hHκ', by linarith, by linarith⟩

/-- An integer interval of width at least the period starting below the target
contains a point at or below the target in its class modulo that period. -/
theorem exists_pad_in_interval {x n A Z : ℕ} (hx : 0 < x) (hA : A ≤ n) (hwidth : A+x ≤ Z) :
    ∃ z : ℕ, A ≤ z ∧ z ≤ Z ∧ z ≤ n ∧ (n : ZMod x) = z := by
  let z := A+(n-A)%x
  have hmod := Nat.mod_lt (n-A) hx
  have hmodN := Nat.mod_le (n-A) x
  have hdecomp : n = z+x*((n-A)/x) := by
    have h := Nat.mod_add_div (n-A) x
    dsimp [z]
    omega
  refine ⟨z, by dsimp [z]; omega, by dsimp [z]; omega, by dsimp [z]; omega, ?_⟩
  nth_rewrite 1 [hdecomp]
  simp

end Erdos361
