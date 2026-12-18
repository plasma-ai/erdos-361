module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeCaps
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
public import Erdos361.UpperBound.Rows.Row20.Basic

import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Mathlib.Algebra.Field.ZMod
import Erdos361.UpperBound.Rows.T6.DenseMass
import Erdos361.UpperBound.Shared.Triples
import Erdos361.Certificates.Dense.Sound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical width rows from the normalized tails of a cyclic quotient -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20.TripledPrime

open Shared A15 T6 Erdos361.Certificates.T6TripledWidths

variable {p : ℕ} {H : ℕ → ℚ} {b : ℕ}

private theorem exists_label_data [NeZero p] {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {v : ℕ} (hP : StandingProfile U S P a) (hv : IsUnit (v : ZMod p)) :
    ∃ E : Finset ℕ, E ⊆ Finset.Ioo 0 p ∧ Nonempty (DenseMassData U S P a anchor p v E) := by
  classical
  obtain ⟨F, hF⟩ := exists_eventually_eq_of_finite U (fun n => denseLabels (S n) ⌊anchor * n⌋₊ p v)
  obtain ⟨n, hn⟩ := hF.exists
  have hF₀ : 0 ∈ F := by
    rw [← hn, denseLabels]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, (S n).zero_mem⟩, by simp⟩
  let E := (F.image ZMod.val).erase 0
  have hE : E ⊆ Finset.Ioo 0 p := by
    intro r hr
    obtain ⟨hr₀, hrF⟩ := Finset.mem_erase.mp hr
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hrF
    exact Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hr₀, b.val_lt⟩
  have hf₀ : (0 : ℕ) ∈ F.image ZMod.val := Finset.mem_image.mpr ⟨0, hF₀, ZMod.val_zero⟩
  have hf : (insert 0 E).image (Nat.cast : ℕ → ZMod p) = F := by
    rw [show insert 0 E = F.image ZMod.val from Finset.insert_erase hf₀, Finset.image_image]
    have hid : (Nat.cast : ℕ → ZMod p) ∘ ZMod.val = id := by
      funext r
      exact ZMod.natCast_zmod_val r
    rw [hid, Finset.image_id]
  refine ⟨E, hE, denseMassData_of_labels hP (by norm_num [anchor]) (NeZero.pos p) hv hE ?_⟩
  exact hF.mono fun _ h => h.trans hf.symm

private theorem tailIndex_mem {C : Finset (ZMod p)} {r : ZMod p} (hk : 0 < tailIndex C r) :
    r ∈ sumFinset (fun _ : Fin (tailIndex C r) => C) := by
  have transport (k : ℕ) (he : tailIndex C r = k) (hm : r ∈ sumFinset (fun _ : Fin k => C)) :
      r ∈ sumFinset (fun _ : Fin (tailIndex C r) => C) :=
    (congrArg (fun j : ℕ => r ∈ sumFinset (fun _ : Fin j => C)) he).mpr hm
  by_cases h₁ : r ∈ C
  · apply transport 1 (by simp [tailIndex, h₁])
    change r ∈ (0 : Finset (ZMod p)) + C
    simpa only [zero_add] using h₁
  by_cases h₂ : r ∈ C + C
  · apply transport 2 (by simp [tailIndex, h₁, h₂])
    change r ∈ (0 : Finset (ZMod p)) + C + C
    simpa only [zero_add] using h₂
  by_cases h₃ : r ∈ C + C + C
  · apply transport 3 (by simp [tailIndex, h₁, h₂, h₃])
    change r ∈ (0 : Finset (ZMod p)) + C + C + C
    simpa only [zero_add] using h₃
  simp [tailIndex, h₁, h₂, h₃] at hk

private theorem support_exclusions {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {v : ℕ} {E : Finset ℕ} {C : Finset (ZMod p)}
    (D : DenseMassData U S P a anchor p v E) (hP : StandingProfile U S P a)
    (hv : IsUnit (v : ZMod p)) (hb : ∀ᶠ n : ℕ in U, (v : ZMod p) * (n : ZMod p) = b)
    (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH₁ : (H 1 : ℝ) + 2 * anchor < 1) (hH₂ : (H 2 : ℝ) + anchor < 1)
    (hTail : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
      ProfileTail U S (v : ZMod p) r (H k : ℝ)) :
    (∀ r ∈ E, (b : ZMod p) - (r : ZMod p) ∉ C + C) ∧
      ∀ r ∈ E, ∀ s ∈ E, (b : ZMod p) - ((r : ZMod p) + s) ∉ C := by
  constructor
  · intro r hr hbad
    have hbad' : (b : ZMod p) - (r : ZMod p) ∈ sumFinset (fun _ : Fin 2 => C) := by
      change (b : ZMod p) - (r : ZMod p) ∈ (0 : Finset (ZMod p)) + C + C
      simpa only [zero_add] using hbad
    have hlo := first_word_ge_of_tail D hP hv (hH₀ 2 (by decide)) (hTail 2 (by decide) _ hbad') hb
      (fun _ : Fin 1 => r) (fun _ => hr) (by simp)
    have hhi := (D.height_mem r hr).2
    simp only [Fin.sum_univ_one] at hlo
    linarith only [hlo, hhi, hH₂]
  · intro r hr s hs hbad
    have hbad' : (b : ZMod p) - ((r : ZMod p) + s) ∈ sumFinset (fun _ : Fin 1 => C) := by
      change (b : ZMod p) - ((r : ZMod p) + s) ∈ (0 : Finset (ZMod p)) + C
      simpa only [zero_add] using hbad
    have hmem (i : Fin 2) : (![r, s] : Fin 2 → ℕ) i ∈ E := by fin_cases i <;> assumption
    have hlo := first_word_ge_of_tail D hP hv (hH₀ 1 (by decide)) (hTail 1 (by decide) _ hbad') hb
      (![r, s] : Fin 2 → ℕ) hmem (by simp [Fin.sum_univ_two])
    have hrhi := (D.height_mem r hr).2
    have hshi := (D.height_mem s hs).2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hlo
    linarith only [hlo, hrhi, hshi, hH₁]

private theorem pureArity_checked [NeZero p] (hb : (b : ZMod p) ≠ 0) {r : ℕ} (hrt : (r : ZMod p) ≠ b) :
    pureArity p b r = 0 ∨
      2 ≤ pureArity p b r ∧ ((pureArity p b r : ℕ) : ZMod p) * (r : ZMod p) = b := by
  have hbig (h : ℕ) (hhit : (h : ZMod p) * (r : ZMod p) = b) : 2 ≤ h := by
    by_contra! hlt
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · exact hb (by simpa only [Nat.cast_zero, zero_mul] using hhit.symm)
    · exact hrt (by simpa only [Nat.cast_one, one_mul] using hhit)
  unfold pureArity
  split_ifs with hg
  · have hhit : (((b : ZMod p) * (r : ZMod p)⁻¹).val : ZMod p) * (r : ZMod p) = b := by
      rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime r p).mpr hg),
        mul_one]
    exact Or.inr ⟨hbig _ hhit, hhit⟩
  · cases hfind : (List.range' 1 p).find? (fun h => h * r % p == b % p) with
    | none => exact Or.inl rfl
    | some h =>
      have hhit : (h : ZMod p) * (r : ZMod p) = b := by
        have hc := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.eq_of_beq_eq_true
          (List.find?_some (p := fun h => h * r % p == b % p) hfind))
        simpa only [ZMod.natCast_mod, Nat.cast_mul] using hc
      exact Or.inr ⟨hbig _ hhit, hhit⟩

private theorem cap_of_floor [NeZero p] {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {v : ℕ} {E : Finset ℕ} {C : Finset (ZMod p)}
    (D : DenseMassData U S P a anchor p v E) (hP : StandingProfile U S P a) {F : ℚ} (hF : (F : ℝ) ≤ a)
    (hF₀ : 0 ≤ F) (hv : IsUnit (v : ZMod p)) (hb : ∀ᶠ n : ℕ in U, (v : ZMod p) * (n : ZMod p) = b)
    (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hTail : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
      ProfileTail U S (v : ZMod p) r (H k : ℝ))
    (hb₀ : (b : ZMod p) ≠ 0) {r h : ℕ} (hr : r ∈ E)
    (hrt : (r : ZMod p) ≠ b) (hh : 0 < h) :
    D.mass r ≤ (capAt F b H C r h : ℝ) := by
  have hscale : (F : ℝ) ≤ D.height r := hF.trans (first_height_ge_minimum D hP hr)
  let k := tailIndex C ((b : ZMod p) - (h : ZMod p) * (r : ZMod p))
  have hfloor : (floorAt F b H C r h : ℝ) ≤ D.height r := by
    change ((if k = 0 then F else max F ((1 - H k) / h) : ℚ) : ℝ) ≤ D.height r
    by_cases hk : k = 0
    · simpa only [ite_eq_left hk] using hscale
    have hk₀ := Nat.pos_of_ne_zero hk
    have hreach := tailIndex_mem hk₀
    have htail := hTail k hk₀ _ hreach
    have hkc := hH₀ k hk₀
    have hlo := first_word_ge_of_tail D hP hv hkc htail hb (fun _ : Fin h => r) (fun _ => hr) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    simp only [ite_eq_right hk, Rat.cast_max, max_le_iff, Rat.cast_div, Rat.cast_sub, Rat.cast_one,
      Rat.cast_natCast]
    exact ⟨hscale, (div_le_iff₀ hh').mpr (by linarith only [hlo])⟩
  have hs : 0 ≤ anchor := by norm_num [anchor]
  have hPacking := (D.packing r hr).trans (sub_le_sub_left hfloor anchor)
  rcases pureArity_checked hb₀ hrt with hnone | ⟨hhit₀, hhit⟩
  · have hf₀ : (0 : ℚ) ≤ floorAt F b H C r h := by
      simp only [floorAt]
      split_ifs
      · exact hF₀
      · exact hF₀.trans (le_max_left _ _)
    have hcap : capAt F b H C r h = scoreCutoff - floorAt F b H C r h := by
      simp only [capAt, hnone, Nat.cast_zero, div_zero]
      exact min_eq_left (le_max_of_le_left (by linarith only [hf₀]))
    rw [hcap]
    simpa [scoreCutoff, anchor] using hPacking
  · have hSym := width_le_symmetric D hP hs (NeZero.pos p) hhit₀ hv hb hr hfloor hhit
    simpa [capAt, scoreCutoff, anchor] using le_min hPacking hSym

private theorem bound_checked_cap [NeZero p] {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {v : ℕ} {E : Finset ℕ} {C : Finset (ZMod p)}
    (D : DenseMassData U S P a anchor p v E) (hP : StandingProfile U S P a) {F : ℚ}
    (hF : (F : ℝ) ≤ a) (hF₀ : 0 ≤ F) (haU : a ≤ highStart) (hv : IsUnit (v : ZMod p))
    (hb : ∀ᶠ n : ℕ in U, (v : ZMod p) * (n : ZMod p) = b) (hC₀ : 0 ∈ C)
    (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hTail : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
      ProfileTail U S (v : ZMod p) r (H k : ℝ))
    (hb₀ : (b : ZMod p) ≠ 0) (hE : E ⊆ Finset.Ioo 0 p) (hSingle : ∀ r ∈ E, (b : ZMod p) - (r : ZMod p) ∉ C + C)
    {r : ℕ} (hr : r ∈ insert 0 E) {cap : ℚ} (hc : capOK F b H C r cap = true) : D.mass r ≤ (cap : ℝ) := by
  rcases Finset.mem_insert.mp hr with rfl | hrE
  · have hcut : a ≤ anchor := haU.trans (by norm_num [highStart, anchor])
    have hz := D.zero_mass
    rw [min_eq_left hcut] at hz
    have hr : scoreCutoff - F ≤ cap := by simpa [capOK] using hc
    have hr' : ((scoreCutoff - F : ℚ) : ℝ) ≤ (cap : ℝ) := Rat.cast_le.mpr hr
    push_cast at hr'
    norm_num [scoreCutoff] at hr'
    norm_num [anchor] at hz
    linarith only [hz, hF, hr']
  · obtain ⟨hr₀, hr₁⟩ := Finset.mem_Ioo.mp (hE hrE)
    have hnot := hSingle r hrE
    have hrt : (r : ZMod p) ≠ b := by
      intro h
      apply hnot
      rw [h, sub_self]
      exact Finset.mem_add.mpr ⟨0, hC₀, 0, hC₀, zero_add _⟩
    simp only [capOK, ite_eq_right hr₀.ne', ite_eq_right hnot] at hc
    obtain ⟨h, hmem, hcap⟩ := List.any_eq_true.mp hc
    have hh : 0 < h := (List.mem_range'_1.mp hmem).1
    exact (cap_of_floor D hP hF hF₀ hv hb hH₀ hTail hb₀ hrE hrt hh).trans (Rat.cast_le.mpr (of_decide_eq_true hcap))

private theorem word_get_sum {β : Type*} [AddCommMonoid β] (word : List ℕ) (f : ℕ → β) :
    (∑ i : Fin word.length, f word[(i : ℕ)]) = (word.map f).sum := by
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]

private theorem word_coeff_sum (row : WordRow) (l : List ℕ) (hl : l.Nodup) (h₀ : 0 ∈ l)
    (hw : ∀ r ∈ row.word, r ∈ l) (f : ℕ → ℝ) :
    (l.map fun r => (row.coeff r : ℝ) * f r).sum =
      (row.word.map f).sum + if row.receiver then 2 * f 0 else 0 := by
  rw [← List.sum_toFinset _ hl, Erdos361.Certificates.Dense.sum_map_eq_sum_count
    (fun r hr => List.mem_toFinset.mpr (hw r hr)) f]
  cases hrec : row.receiver
  · simp [WordRow.coeff, hrec]
  · have hzero : ∑ r ∈ l.toFinset, (if r = 0 then (2 : ℝ) else 0) * f r = 2 * f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hne
        simp [hne]
      · exact fun h => (h (List.mem_toFinset.mpr h₀)).elim
    simpa [WordRow.coeff, hrec, add_mul, Finset.sum_add_distrib] using
      (show (∑ r ∈ l.toFinset, ((row.word.count r : ℝ) + (if r = 0 then (2 : ℝ) else 0)) * f r) =
          (∑ r ∈ l.toFinset, (row.word.count r : ℝ) * f r) + 2 * f 0 from by
        simp only [add_mul, Finset.sum_add_distrib, hzero])

/-- The physical score bound supplied by a normalized core listed in checked tables, at
minimum scales above the tables' scale floor. -/
theorem profile_le_of_table_core [NeZero p] {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {v : ℕ} {l : List ℕ} {F : ℚ} {T : WidthTables} (hP : StandingProfile U S P a)
    (hF : (F : ℝ) ≤ a) (hF₀ : 0 ≤ F) (haU : a ≤ highStart) (hT : T.OK)
    (checks : WidthChecksOn F T p H) (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH : anchor ≤ (H 1 : ℝ)) (hH₁ : (H 1 : ℝ) + 2 * anchor < 1)
    (hH₂ : (H 2 : ℝ) + anchor < 1)
    (hkey : ⟨p, b, l⟩ ∈ T.keys) (hb₀ : (b : ZMod p) ≠ 0) (hC₀ : 0 ∈ coreSet p l) (hv : IsUnit (v : ZMod p))
    (hb : ∀ᶠ n : ℕ in U, (v : ZMod p) * (n : ZMod p) = b)
    (hTail : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => coreSet p l),
      ProfileTail U S (v : ZMod p) r (H k : ℝ)) : P anchor ≤ benchmark := by
  classical
  have hp' : (0 : ℝ) < p := by exact_mod_cast (NeZero.pos p)
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_label_data hP hv
  obtain ⟨hSingle, hPair⟩ := support_exclusions D hP hv hb hH₀ hH₁ hH₂ hTail
  have hcap {r : ℕ} (hr : r ∈ insert 0 E) {c : ℚ} (hc : capOK F b H (coreSet p l) r c = true) :
      D.mass r ≤ (c : ℝ) :=
    bound_checked_cap D hP hF hF₀ haU hv hb hC₀ hH₀ hTail hb₀ hE hSingle hr hc
  have hRng : insert 0 E ⊆ Finset.range p := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.mem_range.mpr (NeZero.pos p)
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hr)).2
  have hcases : (∃ c ∈ T.ordinary, c.key = ⟨p, b, l⟩) ∨ ∃ batch ∈ T.batches, batch.1.key = ⟨p, b, l⟩ := by
    rcases WidthTables.key_cases hkey with h | h | ⟨c, hc, hce⟩
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨batch, hb', hbk⟩ := checks.proper_batch hc (congrArg CoreKey.order hce)
      exact Or.inr ⟨batch, hb', hbk.trans hce⟩
  rcases hcases with ⟨c, hc, hce⟩ | ⟨batch, hb', hbe⟩
  · have ho : c.key.order = p := congrArg CoreKey.order hce
    have ht : c.key.target = b := congrArg CoreKey.target hce
    have hCL : c.key.support = l := congrArg CoreKey.support hce
    have hcheck := List.all_eq_true.mp hT.ordinary c hc
    simp only [ordinaryOK, Bool.and_eq_true, Nat.blt_eq] at hcheck
    have hd : (0 : ℝ) < c.denominator := by exact_mod_cast hcheck.1.1.2
    let w (r : ℕ) := if r ∈ insert 0 E then D.mass r else 0
    have hwidth (r : ℕ) (hr : r < c.key.order) : (c.denominator : ℝ) * w r ≤ c.cap r := by
      by_cases hm : r ∈ insert 0 E
      · have hcp := checks.ordinary_cap hc ho (ho ▸ hr)
        rw [hCL, ht] at hcp
        have hp := hcap hm hcp
        push_cast at hp
        have hp' := (le_div_iff₀ hd).mp hp
        simpa only [w, ite_eq_left hm, mul_comm] using hp'
      · simp only [w, ite_eq_right hm, mul_zero]
        exact Nat.cast_nonneg _
    have hscore := ordinary_sound (List.all_eq_true.mp hT.ordinary c hc) hwidth
    rw [ho, ← Finset.mul_sum] at hscore
    have hcount : (∑ r ∈ Finset.range p, w r) = p * P anchor := by
      have ht : (p : ℝ) * P anchor = ∑ r ∈ insert 0 E, D.mass r := by simpa using D.total
      rw [ht]
      calc
        _ = ∑ r ∈ insert 0 E, w r := (Finset.sum_subset hRng (fun _ _ hr => ite_eq_right hr)).symm
        _ = _ := Finset.sum_congr rfl fun _ hr => ite_eq_left hr
    rw [hcount] at hscore
    have hnorm : (c.denominator : ℝ) * (p * P anchor) / c.denominator / p = P anchor := by
      field_simp
    exact (hnorm ▸ hscore).le
  · have ho : batch.1.order = p := congrArg CoreKey.order hbe
    have ht : batch.1.target = b := congrArg CoreKey.target hbe
    have hCL : batch.1.support = l := congrArg CoreKey.support hbe
    let labels := E.sort (· ≤ ·)
    have hsort : labels.Pairwise (· < ·) := Erdos361.Certificates.Dense.sort_pairwise E
    have hlabels (r : ℕ) : r ∈ labels ↔ r ∈ E := Finset.mem_sort _
    have hnorm (r : ℕ) (hr : r ∈ batch.1.support) : (r : ZMod p) ∈ coreSet p l := by
      rw [← hCL]
      exact Finset.mem_image.mpr ⟨r, List.mem_toFinset.mpr hr, rfl⟩
    have hSingle' (r : ℕ) (hr : r ∈ labels) (x : ℕ) (hx : x ∈ batch.1.support) (y : ℕ) (hy : y ∈ batch.1.support) :
        (r + x + y) % batch.1.order ≠ batch.1.target := by
      intro hz
      have hcast := congrArg (fun z : ℕ => (z : ZMod p)) (show (r + x + y) % p = b by simpa [ho, ht] using hz)
      simp only [ZMod.natCast_mod, Nat.cast_add] at hcast
      apply hSingle _ ((hlabels r).mp hr)
      exact Finset.mem_add.mpr ⟨x, hnorm x hx, y, hnorm y hy, by rw [← hcast]; ring⟩
    have hPair' (x : ℕ) (hx : x ∈ labels) (y : ℕ) (hy : y ∈ labels) (z : ℕ) (hz : z ∈ batch.1.support) :
        (x + y + z) % batch.1.order ≠ batch.1.target := by
      intro h
      have hcast := congrArg (fun w : ℕ => (w : ZMod p)) (show (x + y + z) % p = b by simpa [ho, ht] using h)
      simp only [ZMod.natCast_mod, Nat.cast_add] at hcast
      apply hPair x ((hlabels x).mp hx) y ((hlabels y).mp hy)
      rw [← hcast, add_sub_cancel_left]
      exact hnorm z hz
    have hrange (r : ℕ) (hr : r ∈ labels) : 0 < r ∧ r < batch.1.order := by
      rw [ho]
      exact Finset.mem_Ioo.mp (hE ((hlabels r).mp hr))
    rcases checks.secondary_lookup hb' ho hsort hrange hSingle' hPair' with
      ⟨c, hc, hce⟩ | ⟨pc, hpc, hpo, hpd, hpcaps, hsub, hshort⟩
    swap
    · have hcheck := List.all_eq_true.mp hT.proper pc hpc
      simp only [properOK, Bool.and_eq_true, Nat.blt_eq] at hcheck
      have hd : (0 : ℝ) < batch.1.denominator := by
        rw [← hpd]
        exact_mod_cast hcheck.1.1.1.2
      let m (i : ℕ) := (batch.1.denominator : ℝ) * D.mass i
      have hcols : (0 :: labels).toFinset = insert 0 E := by rw [List.toFinset_cons, Finset.sort_toFinset]
      have hcolsN : (0 :: labels).Nodup :=
        List.nodup_cons.mpr ⟨fun h => (Nat.lt_irrefl 0) (hrange 0 h).1, Finset.sort_nodup _ _⟩
      have hwidth (r : ℕ) (hr : r ∈ 0 :: labels) : m r ≤ pc.1.cap r := by
        have hm : r ∈ insert 0 E := hcols ▸ List.mem_toFinset.mpr hr
        have hp := checks.repaired_cap hb' ho (Finset.mem_range.mp (hRng hm))
        rw [hCL, ht] at hp
        have hp' := hcap hm hp
        push_cast at hp'
        have hcapEq : pc.1.cap r = batch.1.cap r := by rw [Core.cap, Core.cap, hpcaps]
        rw [hcapEq]
        simpa [m, mul_comm] using (le_div_iff₀ hd).mp hp'
      have hscore := proper_sound (List.all_eq_true.mp hT.proper pc hpc) hsub hshort hwidth
      have hmass : ((0 :: labels).map m).sum = (batch.1.denominator : ℝ) * (p * P anchor) := by
        rw [← List.sum_toFinset _ hcolsN, hcols]
        change (∑ r ∈ insert 0 E, (batch.1.denominator : ℝ) * D.mass r) = (batch.1.denominator : ℝ) * (p * P anchor)
        rw [← Finset.mul_sum]
        exact congrArg (fun z : ℝ => (batch.1.denominator : ℝ) * z) (by simpa using D.total.symm)
      rw [hmass, hpd, hpo, ho] at hscore
      have hnorm : (batch.1.denominator : ℝ) * (p * P anchor) / batch.1.denominator / p = P anchor := by
        field_simp
      exact (hnorm ▸ hscore).le
    have hcols : c.columns.toFinset = insert 0 E := by rw [Case.columns, hce, List.toFinset_cons, Finset.sort_toFinset]
    have hcolsN : c.columns.Nodup := by
      rw [Case.columns, hce, List.nodup_cons]
      exact ⟨fun h => (Nat.lt_irrefl 0) (hrange 0 h).1, Finset.sort_nodup _ _⟩
    have hcheck' := List.all_eq_true.mp (List.all_eq_true.mp hT.batches batch hb') c hc
    have hcheck := hcheck'
    simp only [caseOK, Bool.and_eq_true, Nat.blt_eq] at hcheck
    have hd : (0 : ℝ) < batch.1.denominator := by exact_mod_cast hcheck.1.1.2
    let m (i : ℕ) := (batch.1.denominator : ℝ) * D.mass i
    have hwidth (r : ℕ) (hr : r ∈ c.columns) : m r ≤ batch.1.cap r := by
      have hm : r ∈ insert 0 E := hcols ▸ List.mem_toFinset.mpr hr
      have hp := checks.repaired_cap hb' ho (Finset.mem_range.mp (hRng hm))
      rw [hCL, ht] at hp
      have hp' := hcap hm hp
      push_cast at hp'
      simpa [m, mul_comm] using (le_div_iff₀ hd).mp hp'
    have hrows : WidthRows batch.1 c m := by
      refine ⟨fun r _ => mul_nonneg hd.le (D.mass_nonneg r), hwidth, ?_⟩
      cases hcase : c.witness with
      | impossible _ => exact True.intro
      | direct => exact True.intro
      | dual row divisor =>
        have hvalid := hcheck.2
        simp only [hcase, Bool.and_eq_true] at hvalid
        have htrue := hvalid.1.1
        simp only [WordRow.valid, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at htrue
        have hWord (i : ℕ) (hi : i ∈ row.word) : i ∈ E := by
          have hi' := List.contains_iff_mem.mp (List.all_eq_true.mp htrue.1.2 i hi)
          exact (hlabels i).mp (hce ▸ hi')
        let w (i : Fin row.word.length) := row.word[(i : ℕ)]
        have hW (i : Fin row.word.length) : w i ∈ E := hWord _ (List.getElem_mem i.isLt)
        have hsum : (∑ i, (w i : ZMod p)) = (row.word.sum : ZMod p) := by
          rw [Nat.cast_list_sum]
          exact word_get_sum row.word (Nat.cast : ℕ → ZMod p)
        have hsumMass : (∑ i, D.mass (w i)) = (row.word.map D.mass).sum := word_get_sum row.word D.mass
        have hrow := checks.repaired_row hb' ho hc hcase
        simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, hCL, ht] at hrow
        have hBound : (rowBound b H (coreSet p l) row : ℝ) ≤ (row.bound batch.1 : ℝ) / batch.1.denominator := by
          exact_mod_cast hrow.2
        have hRowWidth : (row.word.map D.mass).sum + (if row.receiver then 2 * D.mass 0 else 0) ≤
            (rowBound b H (coreSet p l) row : ℝ) := by
          cases hrec : row.receiver
          · have hk : 0 < tailIndex (coreSet p l) ((b : ZMod p) - (row.word.sum : ZMod p)) := by
              simpa only [hrec, Bool.false_or, decide_eq_true_eq] using hrow.1
            let k := tailIndex (coreSet p l) ((b : ZMod p) - (row.word.sum : ZMod p))
            have hh := hTail k hk _ (tailIndex_mem hk)
            have hpos := hH₀ k hk
            have hwidth' := word_width_le_of_tail D hP hv hpos hh hb w hW (by rw [hsum]; ring)
            rw [hsumMass] at hwidth'
            simpa [rowBound, hrec, scoreCutoff, anchor, k] using hwidth'
          · have htarget := htrue.2
            simp [hrec, ho, ht] at htarget
            have hcast := congrArg (fun i : ℕ => (i : ZMod p)) htarget
            simp only [ZMod.natCast_mod] at hcast
            have hCz : (0 : ZMod p) ∈ sumFinset (fun _ : Fin 1 => coreSet p l) := by
              change (0 : ZMod p) ∈ (0 : Finset (ZMod p)) + coreSet p l
              simpa only [zero_add] using hC₀
            have ht₀ : ProfileTail U S (v : ZMod p) (0 : ZMod p) (H 1 : ℝ) := by
              exact hTail 1 (by decide) _ hCz
            have hValue := zero_receiver_word_width D hP hv (by norm_num [anchor]) (by norm_num [anchor])
              hH ht₀ hb w hW (hsum.trans hcast)
            rw [hsumMass] at hValue
            simpa [rowBound, hrec, scoreCutoff, anchor, add_comm] using hValue
        have hWordColumns (i : ℕ) (hi : i ∈ row.word) : i ∈ c.columns :=
          List.mem_toFinset.mp (hcols.symm ▸ Finset.mem_insert_of_mem (hWord i hi))
        change (c.columns.map fun i => (row.coeff i : ℝ) * m i).sum ≤ (row.bound batch.1 : ℝ)
        rw [word_coeff_sum row c.columns hcolsN (by simp [Case.columns]) hWordColumns m]
        have hscaled := mul_le_mul_of_nonneg_left (hRowWidth.trans hBound) hd.le
        have hmult : (batch.1.denominator : ℝ) * ((row.bound batch.1 : ℝ) / batch.1.denominator) = row.bound batch.1 := by
          field_simp
        rw [hmult] at hscaled
        simp only [m, List.sum_map_mul_left]
        cases hrec : row.receiver <;> simp [hrec] at hscaled ⊢ <;> linarith
    have hscore := case_sound hcheck' hrows
    have hmass : (c.columns.map m).sum = (batch.1.denominator : ℝ) * (p * P anchor) := by
      rw [← List.sum_toFinset _ hcolsN, hcols]
      change (∑ r ∈ insert 0 E, (batch.1.denominator : ℝ) * D.mass r) = (batch.1.denominator : ℝ) * (p * P anchor)
      rw [← Finset.mul_sum]
      exact congrArg (fun z : ℝ => (batch.1.denominator : ℝ) * z) (by simpa using D.total.symm)
    rw [hmass, ho] at hscore
    have hnorm : (batch.1.denominator : ℝ) * (p * P anchor) / batch.1.denominator / p = P anchor := by
      field_simp
    exact (hnorm ▸ hscore).le

/-- The physical score bound supplied by a checked normalized core of the ramp tables. -/
theorem profile_le_of_normalized_core [NeZero p] {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {v : ℕ} {l : List ℕ} (hP : StandingProfile U S P a) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (checks : WidthChecks p H) (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH : anchor ≤ (H 1 : ℝ)) (hH₁ : (H 1 : ℝ) + 2 * anchor < 1)
    (hH₂ : (H 2 : ℝ) + anchor < 1)
    (hkey : ⟨p, b, l⟩ ∈ knownKeys) (hb₀ : (b : ZMod p) ≠ 0) (hC₀ : 0 ∈ coreSet p l) (hv : IsUnit (v : ZMod p))
    (hb : ∀ᶠ n : ℕ in U, (v : ZMod p) * (n : ZMod p) = b)
    (hTail : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => coreSet p l),
      ProfileTail U S (v : ZMod p) r (H k : ℝ)) : P anchor ≤ benchmark :=
  profile_le_of_table_core hP (by simpa [scaleFloor, shortStart] using ha) (by norm_num [scaleFloor]) haU
    globalTables_ok checks hH₀ hH hH₁ hH₂ (globalTables_keys ▸ hkey) hb₀ hC₀ hv hb hTail

/-- A core for a fixed nonzero target supplies the normalized
certificate and all of its complementary tails. -/
theorem normalize_tails [Fact p.Prime] {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {q : ℕ} (hcover : levelCovered p 1 q = true)
    {C : Finset (ZMod p)} {b : ZMod p} (hcard : C.card = q + 1) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (hraw : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod p) r (H k : ℝ)) :
    ∃ (l : List ℕ) (v : ℕ), ⟨p, 1, l⟩ ∈ knownKeys ∧ 0 ∈ coreSet p l ∧ IsUnit (v : ZMod p) ∧
      (∀ᶠ n : ℕ in U, (v : ZMod p) * (n : ZMod p) = 1) ∧
      ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => coreSet p l),
        ProfileTail U S (v : ZMod p) r (H k : ℝ) := by
  have hb : b ≠ 0 := by
    intro h
    have h₂ : (0 : ZMod p) ∈ C + C := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
    exact hmiss (h.symm ▸ (Finset.mem_add.mpr ⟨0, h₂, 0, hzero, zero_add _⟩ : (0 : ZMod p) ∈ C + C + C))
  obtain ⟨l, hl, hkey⟩ := coverPrimeOfNonzeroTarget hcover hb hcard hzero hmiss
  let v := (b⁻¹).val
  let ψ : ZMod p →+ ZMod p :=
    { toFun := fun z => b⁻¹ * z
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  have hv : (v : ZMod p) = b⁻¹ := ZMod.natCast_zmod_val _
  have hunit : IsUnit (v : ZMod p) := hv.symm ▸ isUnit_iff_ne_zero.mpr (inv_ne_zero hb)
  have hC : coreSet p l = C.image ψ := by
    rw [coreSet, hl, Finset.image_image]
    refine congrArg (fun f : ZMod p → ZMod p => C.image f) ?_
    funext z
    exact ZMod.natCast_zmod_val _
  have hbn : ∀ᶠ n : ℕ in U, (v : ZMod p) * (n : ZMod p) = 1 :=
    hbEvent.mono fun _ h => by rw [hv, h, inv_mul_cancel₀ hb]
  refine ⟨l, v, hkey, ?_, hunit, hbn, ?_⟩
  · rw [hC, ← ψ.map_zero]
    exact Finset.mem_image_of_mem _ hzero
  · intro k hk r hr
    have himage : (sumFinset (fun _ : Fin k => C)).image ψ = sumFinset (fun _ : Fin k => coreSet p l) := by
      rw [OpenMathAgents.image_sumFinset ψ, hC]
    obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp (himage.symm ▸ hr)
    apply (hraw k hk q hq).transport le_rfl
    intro z hz
    rw [one_mul]
    apply mul_left_cancel₀ (inv_ne_zero hb)
    rw [hv] at hz
    exact hz.trans hqr.symm

end Erdos361.Row20.TripledPrime
