module

public import Erdos361.Certificates.Row3Triples.Sound
public import Erdos361.UpperBound.Anchors.A15.TripledWidths

import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the facts of the tripled pair

The normalized label masses `w_r` of the prefix through `c = 67/220` (`T6.DenseMassData` under a
unit `v` carrying the target to `b`) obey the facts of `Certificates.Row3Triples` when the classes
of the `k`-fold sums of a core `B ∋ 0` have tails from `k H₁`, `H₁ = 153/440` (`tripled_facts`).
The floors, words and symmetric bounds are those of `A15`. A zero word, a word of present labels
summing to the target, charges the zero class against its tail from `H₁` (`zero_word_width`):
the receiver inequality with the zero label as receiver, split at `0`, counts the sums of the
word's members below `n` by their complements, zero-class holes below the tail, which avoid the
zero-class members of the prefix. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared A15 T6
open Certificates.Row3Triples (Facts gap mask)

/-- A word of present labels summing to the target charges the zero class and the word against
a zero-class tail from `H ≥ s`: `w_0 + ∑ w_{r_i} ≤ (k s - 1)₊ + H`. -/
theorem zero_word_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s H : ℝ}
    {d u k : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod d)) (hs : 0 ≤ s) (hH : s ≤ H)
    {b : ZMod d} (htail : ProfileTail U S (u : ZMod d) 0 H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b)
    (w : Fin k → ℕ) (hk : 1 ≤ k) (hw : ∀ i, w i ∈ E) (hres : (∑ i, (w i : ZMod d)) = b) :
    D.mass 0 + ∑ i, D.mass (w i) ≤ max 0 (k * s - 1) + H := by
  classical
  have hl := hP.le_atTop
  have hE : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    ((tendsto_nat_floor_mul_div_atTop hs).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hconst (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hl
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  have hμ0 : Tendsto (fun n : ℕ => (d : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ d 0).card / n) U
      (𝓝 (D.mass 0)) := by
    simpa only [Nat.cast_zero, mul_zero] using D.mass_limit 0
  have hsumlim : Tendsto (fun n : ℕ => (∑ i, (d : ℝ) *
      (labelMembers (S n) ⌊s * n⌋₊ d ((u : ZMod d)⁻¹ * (w i : ZMod d))).card) / n) U
      (𝓝 (∑ i, D.mass (w i))) := by
    simp only [Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => D.mass_limit (w i)
  -- The normalized labels of the word sum to the label of `n`.
  have hsum : ∀ᶠ n : ℕ in U, ∑ i, (u : ZMod d)⁻¹ * (w i : ZMod d) = (n : ZMod d) := by
    filter_upwards [hb] with n hn
    rw [← Finset.mul_sum, hres, ← hn, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
  have hpr : ∀ᶠ n : ℕ in U, ∀ i,
      (labelMembers (S n) ⌊s * n⌋₊ d ((u : ZMod d)⁻¹ * (w i : ZMod d))).Nonempty :=
    eventually_all.mpr fun i => (D.first_mem_min (w i) (hw i)).mono fun _ h => ⟨_, h.1⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- The receiver inequality with the zero label as receiver, split at `0`.
  have hbound : ∀ᶠ n : ℕ in U,
      (d : ℝ) * (labelMembers (S n) ⌊s * n⌋₊ d 0).card + ∑ i, (d : ℝ) *
        (labelMembers (S n) ⌊s * n⌋₊ d ((u : ZMod d)⁻¹ * (w i : ZMod d))).card ≤
      ⌊(H + ε) * n⌋₊ + max 0 ((k : ℝ) * ⌊s * n⌋₊ - n) + k * d := by
    filter_upwards [hpr, hP.omits, hsum, htail ε hε] with n hprₙ hnS hsumₙ htailₙ
    have key := receiverSplit (S n) n ⌊s * n⌋₊ d ⌊(H + ε) * n⌋₊ k
      (Fin.cons (0 : ZMod d) fun i => (u : ZMod d)⁻¹ * (w i : ZMod d) : Fin (k + 1) → ZMod d) hk
      hnS (by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add, hsumₙ])
      (fun i => by simp only [Fin.cons_succ]; exact hprₙ i)
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
      (fun z hKz _ hzr => htailₙ z (by rw [hzr, Fin.cons_zero, mul_zero]) (by
        have h₁ := Nat.lt_floor_add_one ((H + ε) * n)
        have h₂ : ((⌊(H + ε) * n⌋₊ + 1 : ℕ) : ℝ) ≤ z := by exact_mod_cast Nat.succ_le_of_lt hKz
        push_cast at h₂
        linarith))
      0 (Nat.zero_le _) (by rw [Fin.cons_zero, Nat.cast_zero]) fun _ _ => Nat.zero_le _
    rw [Fin.sum_univ_succ] at key
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_zero, sub_zero, add_zero] at key
    have keyR : (d : ℝ) * ((labelMembers (S n) ⌊s * n⌋₊ d 0).card + ∑ i,
        ((labelMembers (S n) ⌊s * n⌋₊ d ((u : ZMod d)⁻¹ * (w i : ZMod d))).card : ℝ)) ≤
        ⌊(H + ε) * n⌋₊ + max 0 ((k : ℝ) * ⌊s * n⌋₊ - n) + k * d := by
      exact_mod_cast key
    rw [← Finset.mul_sum]
    linarith
  have hK : Tendsto (fun n : ℕ => (⌊(H + ε) * n⌋₊ : ℝ) / n) U (𝓝 (H + ε)) :=
    ((tendsto_nat_floor_mul_div_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).mono_left hl
  have := le_of_eventually_le_div (tendsto_add_div hμ0 hsumlim)
    (tendsto_add_div (tendsto_add_div hK (tendsto_max_div (hconst 0)
      (tendsto_sub_div (tendsto_mul_div (k : ℝ) hE) hone))) (hconst _)) hbound
  linarith

/-- The facts of the tripled pair of row 3 hold for the label masses of the prefix through
`c = 67/220` when the classes of the `k`-fold sums of a core `B ∋ 0`, read from the masks, have
tails from `k H₁`. -/
theorem tripled_facts {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {e t v : ℕ} {E : Finset ℕ} {masks : List ℕ} {B : Finset (ZMod e)}
    (D : DenseMassData U S P a (67 / 220) e v E) (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (he : 0 < e) (hE : E ⊆ Finset.Ioo 0 e) (hv : IsUnit (v : ZMod e))
    (hnorm : ∀ᶠ n : ℕ in U, (v : ZMod e) * (n : ZMod e) = t) (h0 : 0 ∈ B)
    (hmask : ∀ k i : ℕ, 0 < k → (mask masks k).testBit i = true → (i : ZMod e) ∈ k • B)
    (htail : ∀ k : ℕ, 0 < k → ∀ r ∈ k • B, ProfileTail U S (v : ZMod e) r (k * (153 / 440))) :
    Facts e t masks E D.mass D.height := by
  -- The residue `gap e t x` completes `x` to the target.
  have hgap (x : ℕ) : (x : ZMod e) + (gap e t x : ZMod e) = t := by
    have hlt := Nat.mod_lt x he
    change (x : ZMod e) + (((t + e - x % e) % e : ℕ) : ZMod e) = t
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_mod]
    ring
  refine ⟨D.mass_nonneg, fun r hr => Finset.mem_Ioo.mp (hE hr), ?_, fun r hr => (D.height_mem r hr).1,
    D.packing, fun r hr q k hq hk hbit => ?_, fun r hr q hq hqr f hf => ?_,
    fun w hw hwE k hk hbit => ?_, fun w hw hwE hsum => ?_⟩
  · -- The zero label.
    have h := D.zero_mass
    have hmin : 0 ≤ min a (67 / 220 : ℝ) := le_min ha (by norm_num)
    linarith
  · -- `q` copies of a label leave a class of `k`-fold sums.
    have hword := first_word_ge_of_tail D hP hv (by positivity) (htail k hk _ (hmask k _ hk hbit))
      hnorm (fun _ : Fin q => r) (fun _ => hr) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul]
        exact hgap (q * r))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hword
    linarith
  · -- `q` copies of a label hit the target.
    have hhit := congrArg (Nat.cast : ℕ → ZMod e) hqr
    rw [ZMod.natCast_mod, Nat.cast_mul] at hhit
    exact width_le_symmetric D hP (by norm_num) he hq hv hnorm hr hf hhit
  · -- A word leaves a class of `k`-fold sums.
    have h := word_width_le_of_tail D hP hv (by positivity) (htail k hk _ (hmask k _ hk hbit)) hnorm
      (fun i : Fin w.length => w[i.1]) (fun i => hwE _ (List.getElem_mem _)) (by
        rw [← Nat.cast_sum, Fin.sum_univ_getElem]
        exact hgap w.sum)
    rwa [Fin.sum_univ_fun_getElem] at h
  · -- A zero word.
    have hhit := congrArg (Nat.cast : ℕ → ZMod e) hsum
    rw [ZMod.natCast_mod] at hhit
    have h := zero_word_width D hP hv (by norm_num) (by norm_num : (67 / 220 : ℝ) ≤ 153 / 440)
      (by simpa using htail 1 one_pos 0 (by simpa using h0)) hnorm (fun i : Fin w.length => w[i.1])
      (List.length_pos_iff.mpr hw) (fun i => hwE _ (List.getElem_mem _)) (by
        rw [← Nat.cast_sum, Fin.sum_univ_getElem]
        exact hhit)
    rwa [Fin.sum_univ_fun_getElem] at h

end Erdos361.Row3
