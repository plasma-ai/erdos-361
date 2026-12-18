module

public import Erdos361.Certificates.Row17Dense.Checker
import Erdos361.Certificates.Dense.Sound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The dense-prefix kernel checks imply the bounds on real label costs -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Dense.Kernel (next_le firstHit firstHit_eq floorWidth load mem_iff sum_eq weight)
open Kernel

private theorem floor_cost {d b r : ℕ} {w : ℕ → ℝ} {z : ℝ} {E : Finset ℕ} (hr : r ∈ E)
    (hw : 0 ≤ w r)
    (hword : ∀ word : List ℕ, (∀ x ∈ word, x ∈ E) → word.sum % d = b → 1 - z ≤ (word.map w).sum) :
    (1 - z) * ((floorWidth d b r).val : ℝ) ≤ w r := by
  unfold floorWidth
  cases hh : firstHit d b r with
  | none => simpa [NQ.val, NQ.den] using hw
  | some h =>
    rw [firstHit_eq] at hh
    have hp : 0 < h := by
      have := List.mem_range'_1.mp (List.mem_of_find?_eq_some hh)
      omega
    have hhit : ((h * r % d) == b) = true :=
      List.find?_some (p := fun k => k * r % d == b) (a := h) hh
    have hit : (h * r) % d = b := Nat.eq_of_beq_eq_true hhit
    have hcost := hword (List.replicate h r) (fun x hx => by
      simpa [List.eq_of_mem_replicate hx] using hr) (by simpa [nsmul_eq_mul] using hit)
    simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hcost
    have hpos : (0 : ℝ) < h := by exact_mod_cast hp
    rw [NQ.val_ofFrac _ hp]
    push_cast
    rw [mul_one_div, div_le_iff₀ hpos]
    simpa [mul_comm] using hcost

private theorem cast_residualGain (d b : ℕ) (c : Cert) (E : List ℕ) :
    ((residualGain d b c E).val : ℝ) =
      (E.map fun r => ((c.scale - load r c.words : ℕ) : ℝ) * ((floorWidth d b r).val : ℝ)).sum := by
  induction E with
  | nil => norm_num [residualGain, NQ.val_ofNat]
  | cons r E ih =>
    rw [residualGain, NQ.val_add, NQ.val_nsmul, Nat.sub_eq, List.map_cons, List.sum_cons]
    push_cast
    rw [ih]

private theorem packing_sound {d b : ℕ} {E : List ℕ} {c : Cert}
    (h : packingOK d b E c = true) (hE : E.Nodup) {z : ℝ} {w : ℕ → ℝ}
    (hw : ∀ r ∈ E.toFinset, 0 ≤ w r)
    (hword : ∀ word : List ℕ, (∀ r ∈ word, r ∈ E.toFinset) → word.sum % d = b →
      1 - z ≤ (word.map w).sum) :
    (1 - z) * ((gain d b E c).val : ℝ) ≤ ∑ r ∈ E.toFinset, w r := by
  simp only [packingOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true, mem_iff] at h
  obtain ⟨⟨hscale, hwords⟩, hloads⟩ := h
  have hscale' : (0 : ℝ) < c.scale := by exact_mod_cast hscale
  let f := fun r => (1 - z) * ((floorWidth d b r).val : ℝ)
  have hfloor : ∀ r ∈ E.toFinset, f r ≤ w r := fun r hr => floor_cost hr (hw r hr) hword
  have hsub : ∀ p ∈ c.words, ∀ r ∈ p.1, r ∈ E.toFinset := fun p hp r hr =>
    List.mem_toFinset.mpr ((hwords p hp).1 r hr)
  have hT : ∀ p ∈ c.words, 1 - z ≤ (p.1.map w).sum := fun p hp => hword p.1 (hsub p hp) (by
    change Nat.mod p.1.sum d = b
    simpa only [sum_eq] using Nat.eq_of_beq_eq_true (hwords p hp).2)
  have hweighted : (1 - z) * (weight c.words : ℝ) ≤
      ∑ r ∈ E.toFinset, (load r c.words : ℝ) * w r := by
    have hscaled (words : List (List ℕ × ℕ)) : (1 - z) * (weight words : ℝ) =
        (words.map fun p => (p.2 : ℝ) * (1 - z)).sum := by
      rw [Dense.Kernel.cast_weight]
      induction words with
      | nil => simp
      | cons p words ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add, ih]
        ring
    rw [← Dense.sum_words_eq_sum_load (L := E.toFinset) w]
    rw [hscaled]
    refine List.sum_le_sum fun p hp => ?_
    rw [← Dense.sum_map_eq_sum_count (hsub p hp)]
    exact mul_le_mul_of_nonneg_left (hT p hp) (Nat.cast_nonneg p.2)
  have hresidual : (1 - z) * ((residualGain d b c E).val : ℝ) ≤
      ∑ r ∈ E.toFinset, (c.scale - load r c.words : ℝ) * w r := by
    rw [cast_residualGain, ← List.sum_toFinset _ hE, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hl := hloads r (List.mem_toFinset.mp hr)
    rw [Nat.cast_sub hl, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hfloor r hr) (sub_nonneg.mpr (by exact_mod_cast hl))
  rw [gain, NQ.val_divNat, NQ.val_add, NQ.val_ofNat]
  push_cast
  rw [← mul_div_assoc, div_le_iff₀ hscale', mul_add]
  calc (1 - z) * ↑(weight c.words) + (1 - z) * ↑(residualGain d b c E).val
      ≤ ∑ r ∈ E.toFinset,
        ((c.scale - load r c.words : ℝ) * w r + (load r c.words : ℝ) * w r) := by
          rw [Finset.sum_add_distrib]
          linarith
    _ = (∑ r ∈ E.toFinset, w r) * (c.scale : ℝ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring

private theorem cast_ceilingQ {d : ℕ} (hd : 0 < d) (hc : 0 ≤ ceiling d) :
    ((ceilingQ d).val : ℝ) = ceiling d := by
  have hden : 0 < Nat.mul 1600 d := Nat.mul_pos (by decide) hd
  rw [ceilingQ, NQ.val_tsub, NQ.val_add, NQ.val_ofFrac _ hden,
    NQ.val_ofFrac _ (by decide : 0 < 1679), NQ.val_ofFrac _ (by decide : 0 < 20)]
  simp only [Nat.mul_eq, Rat.cast_max, Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_zero, Nat.cast_mul, Nat.cast_ofNat]
  push_cast
  rw [show (1679 / (1600 * (d : ℝ)) + (d : ℝ) / 1679 - 1 / 20) = ceiling d by unfold ceiling; ring,
    max_eq_left hc]

private theorem corner_sound {d k : ℕ} {g s z : NQ} (h : cornerOK d k g s z = true) :
    ((k : ℝ) + 1) * (s.val : ℝ) + (d : ℝ) / 14 + (z.val : ℝ) * (g.val : ℝ) ≤
      ((3 * (d : ℝ)) / 7) * (s.val : ℝ) + (z.val : ℝ) / 2 + (g.val : ℝ) := by
  rw [cornerOK, NQ.le_iff] at h
  simp only [NQ.val_add, NQ.val_nsmul, NQ.val_mul, NQ.val_ofFrac _ (by decide : 0 < 7),
    NQ.val_ofFrac _ (by decide : 0 < 14), NQ.val_ofFrac _ (by decide : 0 < 2), Nat.mul_eq] at h
  have hR := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hR
  linarith

private theorem corners_sound {d k : ℕ} {g : NQ} (hd : 0 < d) (h : cornersOK d k g = true)
    {s z : ℝ} (hs₀ : 13 / 36 ≤ s) (hs₁ : s ≤ 2 / 5) (hz₀ : 0 ≤ z) (hz₁ : z ≤ ceiling d) :
    ((k : ℝ) + 1) * s - z / 2 - (1 - z) * (g.val : ℝ) ≤ (d : ℝ) * ((3 * s - 1 / 2) / 7) := by
  simp only [cornersOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₀₀, h₁₀⟩, h₀₁⟩, h₁₁⟩ := h
  have hcast := cast_ceilingQ hd (hz₀.trans hz₁)
  have ha := corner_sound h₀₀
  have hb := corner_sound h₁₀
  have hc := corner_sound h₀₁
  have he := corner_sound h₁₁
  have hlo : ((NQ.ofFrac 13 36).val : ℝ) = 13 / 36 := by norm_num [NQ.val, NQ.ofFrac, NQ.den]
  have hhi : ((NQ.ofFrac 2 5).val : ℝ) = 2 / 5 := by norm_num [NQ.val, NQ.ofFrac, NQ.den]
  have hz : ((NQ.ofNat 0).val : ℝ) = 0 := by norm_num [NQ.val_ofNat]
  simp only [hlo, hhi, hz, hcast, zero_mul, zero_div, add_zero] at ha hb hc he
  rcases le_total 0 ((k : ℝ) + 1 - 3 * (d : ℝ) / 7) with hS | hS <;>
    rcases le_total 0 ((g.val : ℝ) - 1 / 2) with hZ | hZ
  · nlinarith [mul_le_mul_of_nonneg_left hs₁ hS, mul_le_mul_of_nonneg_left hz₁ hZ]
  · nlinarith [mul_le_mul_of_nonneg_left hs₁ hS, mul_le_mul_of_nonpos_left hz₀ hZ]
  · nlinarith [mul_le_mul_of_nonpos_left hs₀ hS, mul_le_mul_of_nonneg_left hz₁ hZ]
  · nlinarith [mul_le_mul_of_nonpos_left hs₀ hS, mul_le_mul_of_nonpos_left hz₀ hZ]

private theorem ordinary_sound {d b : ℕ} {E : List ℕ} {c : Cert} (hd : 0 < d) (hE : E.Nodup)
    (hp : packingOK d b E c = true) (hc : cornersOK d E.length (gain d b E c) = true) :
    Cap d b E.toFinset := by
  intro s z hs₀ hs₁ hz₀ hz₁ w hw hword
  refine Or.inl ?_
  have hpacking := packing_sound hp hE hw hword
  have hcorners := corners_sound hd hc hs₀ hs₁ hz₀ hz₁
  rw [List.toFinset_card_of_nodup hE]
  linarith

private theorem pure_sound {d b : ℕ} {E : List ℕ} (hd : 0 < d) (hE : E.Nodup)
    (h : pureOK d b E = true) : Cap d b E.toFinset := by
  have hc := (Bool.and_eq_true_iff.mp h).2
  have hp : packingOK d b E pureCert = true := by
    simp [packingOK, pureCert, Dense.Kernel.load, List.all_eq_true]
  exact @ordinary_sound d b E pureCert hd hE hp hc

/-- The order-seven conductor after the exceptional contraction is below its own ceiling. -/
theorem contraction_ceiling : 3 * ceiling 14 / 2 < ceiling 7 := by norm_num [ceiling]

/-- The conductor is small enough for the two-slot omission throughout the cutoff band. -/
theorem ceiling_lt_fifth {d : ℕ} (hlo : 7 ≤ d) (hhi : d ≤ 20) : ceiling d < 1 / 5 := by
  interval_cases d <;> norm_num [ceiling]

private theorem custom_sound {d b : ℕ} {E : List ℕ} {c : Cert} (hd : 0 < d) (hE : E.Nodup)
    (h : customOK d b E c = true) : Cap d b E.toFinset := by
  unfold customOK at h
  split at h
  · rename_i hex
    have heq : d = 14 ∧ b = 2 ∧ E = [3, 5, 7, 10, 12] := by
      rw [exceptional, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hex
      exact ⟨Nat.eq_of_beq_eq_true hex.1.1, Nat.eq_of_beq_eq_true hex.1.2, hex.2⟩
    rcases heq with ⟨rfl, rfl, rfl⟩
    intro s z _ _ hz₀ hz₁ w hw hword
    right
    refine ⟨⟨rfl, rfl, by decide⟩, ?_⟩
    obtain ⟨hp, hg⟩ := Bool.and_eq_true_iff.mp h
    let L : List ℕ := [3, 5, 10, 12]
    change packingOK 14 2 L c = true at hp
    change NQ.le (NQ.ofNat 1) (gain 14 2 L c) = true at hg
    have hsub : L.toFinset ⊆ ([3, 5, 7, 10, 12] : List ℕ).toFinset := by decide
    have hcost := packing_sound hp (by decide : L.Nodup) (fun r hr => hw r (hsub hr))
      (fun word hs hb => hword word (fun r hr => hsub (hs r hr)) hb)
    have hweight : (1 : ℝ) ≤ ((gain 14 2 L c).val : ℝ) := by
      exact_mod_cast (NQ.val_ofNat 1 ▸ (NQ.le_iff _ _).mp hg)
    have hz : 1 - z ≥ 0 := by linarith [ceiling_lt_fifth (d := 14) (by decide) (by decide)]
    have hbound := (mul_le_mul_of_nonneg_left hweight hz).trans hcost
    have hsum : ∑ r ∈ ([3, 5, 7, 10, 12] : List ℕ).toFinset, w r =
        w 7 + ∑ r ∈ L.toFinset, w r := by
      rw [show ([3, 5, 7, 10, 12] : List ℕ).toFinset = insert 7 L.toFinset by decide,
        Finset.sum_insert (by decide)]
    rw [hsum, show ([3, 5, 7, 10, 12] : List ℕ).toFinset.card = 5 by decide]
    push_cast
    linarith
  · exact ordinary_sound hd hE (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp h).2

/-- A list of supports is certified if every increasing support satisfies the dense cap. -/
def Covers (d b : ℕ) (rows : List (List ℕ)) : Prop :=
  ∀ E ∈ rows, E.Nodup → Cap d b E.toFinset

/-- A checked stream settles every support on the level. -/
theorem checkRows_sound {d b : ℕ} (hd : 0 < d) {rows : List (List ℕ)} {cs : List Cert}
    (h : checkRows d b rows cs = true) : Covers d b rows := by
  induction rows generalizing cs with
  | nil => simp [Covers]
  | cons E rows ih =>
    have hdef : checkRows d b (E :: rows) cs =
        (if pureOK d b E then checkRows d b rows cs else
          match cs with
          | [] => false
          | c :: rest => customOK d b E c && checkRows d b rows rest) := by
      cases cs <;> rfl
    rw [hdef] at h
    split at h
    · rename_i hp
      intro E' hmem hnodup
      rcases List.mem_cons.mp hmem with rfl | ht
      · exact pure_sound hd hnodup hp
      · exact ih h E' ht hnodup
    · cases cs with
      | nil => simp at h
      | cons c cs =>
        obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp h
        intro E' hmem hnodup
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact custom_sound hd hnodup hc
        · exact ih hr E' ht hnodup

/-- If a level is empty, so are all higher levels. -/
theorem level_eq_nil_of_ge {d b j k : ℕ} (h : level d b j = []) (hjk : j ≤ k) : level d b k = [] := by
  induction hjk with
  | refl => exact h
  | step _ ih => simp [level, ih]

/-- A proved initial slice and the remaining suffix certify the complete list. -/
theorem covers_of_take_drop {d b n : ℕ} {rows : List (List ℕ)}
    (ht : Covers d b (rows.take n)) (hd : Covers d b (rows.drop n)) : Covers d b rows := by
  intro E hE hnd
  rw [← List.take_append_drop n rows, List.mem_append] at hE
  exact hE.elim (fun h => ht E h hnd) (fun h => hd E h hnd)

/-- A checked slice certifies its suffix when the following suffix is already covered. -/
theorem covers_of_segment {d b start count : ℕ} {rows : List (List ℕ)}
    (hs : Covers d b ((rows.drop start).take count))
    (ht : Covers d b (rows.drop (start + count))) : Covers d b (rows.drop start) := by
  exact covers_of_take_drop hs (by simpa only [List.drop_drop] using ht)

/-- The levels generate every increasing list of nonzero labels that omits the target in two slots. -/
theorem mem_level {d b : ℕ} :
    ∀ E : List ℕ, E.Pairwise (· < ·) → (∀ x ∈ E, 0 < x ∧ x < d) →
      (∀ x ∈ 0 :: E, ∀ y ∈ 0 :: E, (x + y) % d ≠ b) → E ∈ level d b E.length := by
  intro E
  induction E using List.reverseRecOn with
  | nil => intro _ _ _; simp [level]
  | append_singleton E r ih =>
    intro hsorted hrange hadm
    rw [List.pairwise_append] at hsorted
    have hlt : ∀ x ∈ E, x < r := fun x hx => hsorted.2.2 x hx r (by simp)
    have hr := hrange r (by simp)
    have hl := ih hsorted.1 (fun x hx => hrange x (by simp [hx])) fun x hx y hy =>
      hadm x (by simp at hx ⊢; tauto) y (by simp at hy ⊢; tauto)
    rw [List.length_append, List.length_singleton, level, List.mem_flatMap]
    refine ⟨E, hl, List.mem_filterMap.mpr ⟨r, ?_, ?_⟩⟩
    · have := next_le hr.1 hlt
      rw [List.mem_range'_1, Nat.sub_eq]
      omega
    · have hext : extendsOK d b E r = true := by
        rw [extendsOK, List.all_eq_true]
        intro x hx
        rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.add_eq]
        intro hb
        exact hadm x (by simp at hx ⊢; tauto) r (by simp) (Nat.eq_of_beq_eq_true hb)
      rw [hext, Bool.cond_true]

end Erdos361.Certificates.Row17Dense
