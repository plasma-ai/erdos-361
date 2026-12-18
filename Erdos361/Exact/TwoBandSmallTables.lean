module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeOrbit
public import Erdos361.UpperBound.Rows.Row20.ShortTripledSearch
import all Erdos361.UpperBound.Rows.Row20.ShortTripledPrime
import all Erdos361.UpperBound.Rows.Row20.ShortTripledSearch
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.T6.DenseMass
import Erdos361.Certificates.Dense.Sound
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict width bounds for tripled pairs at the two plateaus

The ordinary, proper and weighted scores are strictly below the
benchmark. Normalizing the sum of the label masses preserves the
strict inequality at the anchor.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20.TripledPrime

open Shared A15 T6 Erdos361.Certificates.T6TripledWidths

variable {p : ℕ} {H : ℕ → ℚ} {b : ℕ}

/-- The physical score bound supplied by a normalized core listed in checked tables, at
minimum scales above the tables' scale floor. -/
theorem profile_lt_of_table_core [NeZero p] {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {v : ℕ} {l : List ℕ} {F : ℚ} {T : WidthTables} (hP : StandingProfile U S P a)
    (hF : (F : ℝ) ≤ a) (hF₀ : 0 ≤ F) (haU : a ≤ highStart) (hT : T.OK)
    (checks : WidthChecksOn F T p H) (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH : anchor ≤ (H 1 : ℝ)) (hH₁ : (H 1 : ℝ) + 2 * anchor < 1)
    (hH₂ : (H 2 : ℝ) + anchor < 1)
    (hkey : ⟨p, b, l⟩ ∈ T.keys) (hb₀ : (b : ZMod p) ≠ 0) (hC₀ : 0 ∈ coreSet p l) (hv : IsUnit (v : ZMod p))
    (hb : ∀ᶠ n : ℕ in U, (v : ZMod p) * (n : ZMod p) = b)
    (hTail : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => coreSet p l),
      ProfileTail U S (v : ZMod p) r (H k : ℝ)) : P anchor < benchmark := by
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
    exact hnorm ▸ hscore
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
      exact hnorm ▸ hscore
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
    exact hnorm ▸ hscore

/-- The physical score bound supplied by a checked normalized core of the ramp tables. -/
theorem profile_lt_of_normalized_core [NeZero p] {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {v : ℕ} {l : List ℕ} (hP : StandingProfile U S P a) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (checks : WidthChecks p H) (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH : anchor ≤ (H 1 : ℝ)) (hH₁ : (H 1 : ℝ) + 2 * anchor < 1)
    (hH₂ : (H 2 : ℝ) + anchor < 1)
    (hkey : ⟨p, b, l⟩ ∈ knownKeys) (hb₀ : (b : ZMod p) ≠ 0) (hC₀ : 0 ∈ coreSet p l) (hv : IsUnit (v : ZMod p))
    (hb : ∀ᶠ n : ℕ in U, (v : ZMod p) * (n : ZMod p) = b)
    (hTail : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => coreSet p l),
      ProfileTail U S (v : ZMod p) r (H k : ℝ)) : P anchor < benchmark :=
  profile_lt_of_table_core hP (by simpa [scaleFloor, shortStart] using ha) (by norm_num [scaleFloor]) haU
    globalTables_ok checks hH₀ hH hH₁ hH₂ (globalTables_keys ▸ hkey) hb₀ hC₀ hv hb hTail

/-- A core whose target a unit carries to a searched representative satisfies the checked
width bounds of its order, in tables listing every known key of the order. -/
theorem profile_lt_of_searched_core {d k t w₀ : ℕ} [NeZero d] {H : ℕ → ℚ} {F : ℚ} {T : WidthTables}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hF : (F : ℝ) ≤ a) (hF₀ : 0 ≤ F) (haU : a ≤ highStart)
    (hT : T.OK) (hkeys : ∀ key ∈ knownKeys, key.order = d → key ∈ T.keys)
    (checks : WidthChecksOn F T d H) (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH : anchor ≤ (H 1 : ℝ)) (hH₁ : (H 1 : ℝ) + 2 * anchor < 1) (hH₂ : (H 2 : ℝ) + anchor < 1)
    (hsearch : coreSearch d t k = true) (ht : t < d) (hw₀ : IsUnit (w₀ : ZMod d))
    {C : Finset (ZMod d)} {b : ZMod d} (hcard : C.card = k + 1) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C)) (hwb : (w₀ : ZMod d) * b = t)
    (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod d) = b)
    (hraw : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => C),
      ProfileTail U S (1 : ZMod d) r (H j : ℝ)) : P anchor < benchmark := by
  classical
  let ψ : ZMod d →+ ZMod d := AddMonoidHom.mulLeft (w₀ : ZMod d)
  have hinj : Function.Injective ψ := fun _ _ h => hw₀.mul_left_cancel h
  let C₁ := C.image ψ
  have hcard₁ : C₁.card = k + 1 := (Finset.card_image_of_injective _ hinj).trans hcard
  have hzero₁ : 0 ∈ C₁ := Finset.mem_image.mpr ⟨0, hzero, map_zero ψ⟩
  have htriple : C₁ + C₁ + C₁ = (C + C + C).image ψ := by
    rw [Finset.image_add, Finset.image_add]
  have hmiss₁ : (t : ZMod d) ∉ C₁ + C₁ + C₁ := by
    rw [htriple, ← hwb]
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    exact hmiss (hinj he ▸ hx)
  have haper₁ : ∀ g : ZMod d, g +ᵥ (C₁ + C₁ + C₁) = C₁ + C₁ + C₁ → g = 0 := by
    rw [htriple]
    exact aperiodic_image_unit hw₀ haper
  obtain ⟨c, hc, w, ho, hw, htgt, hsupp⟩ := coverSearch hsearch ht hcard₁ hzero₁ hmiss₁ haper₁
  have hU : IsUnit ((w : ZMod d) * w₀) := hw.mul hw₀
  let φ : ZMod d →+ ZMod d := AddMonoidHom.mulLeft ((w : ZMod d) * w₀)
  let v := ((w : ZMod d) * w₀).val
  have hv : (v : ZMod d) = (w : ZMod d) * w₀ := ZMod.natCast_zmod_val _
  have hC : coreSet d c.support = C.image φ := by
    rw [coreSet, hsupp, Finset.image_image]
    apply congrArg (fun f : ZMod d → ZMod d => C.image f)
    funext z
    change (w : ZMod d) * ((w₀ : ZMod d) * z) = (w : ZMod d) * w₀ * z
    rw [mul_assoc]
  have hkey : (⟨d, c.target, c.support⟩ : CoreKey) ∈ T.keys := by
    rw [← ho]
    exact hkeys _ hc ho
  have hb₀ : (c.target : ZMod d) ≠ 0 := by
    intro h
    have hb : b = 0 := hU.mul_left_cancel (by rw [mul_zero, mul_assoc, hwb, ← htgt, h])
    have hz : (0 : ZMod d) ∈ C + C := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
    exact hmiss (hb ▸ Finset.mem_add.mpr ⟨0, hz, 0, hzero, zero_add _⟩)
  have hC₀ : 0 ∈ coreSet d c.support := by
    rw [hC]
    exact Finset.mem_image.mpr ⟨0, hzero, map_zero φ⟩
  have hnorm : ∀ᶠ n : ℕ in U, (v : ZMod d) * (n : ZMod d) = c.target :=
    hbEvent.mono fun _ hn => by rw [hv, hn, htgt, ← hwb, mul_assoc]
  have hTail (j : ℕ) (hj : 0 < j) (r : ZMod d) (hr : r ∈ sumFinset (fun _ : Fin j => coreSet d c.support)) :
      ProfileTail U S (v : ZMod d) r (H j : ℝ) := by
    have hImage : (sumFinset (fun _ : Fin j => C)).image φ = sumFinset (fun _ : Fin j => coreSet d c.support) := by
      rw [OpenMathAgents.image_sumFinset φ, hC]
    obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp (hImage.symm ▸ hr)
    apply (hraw j hj q hq).transport le_rfl
    intro z hz
    rw [one_mul]
    apply hU.mul_left_cancel
    rw [hv] at hz
    exact hz.trans hqr.symm
  exact profile_lt_of_table_core hP hF hF₀ haU hT checks hH₀ hH hH₁ hH₂ hkey hb₀ hC₀ (hv ▸ hU) hnorm hTail

/-- A core on a class of multiples whose targets are covered by searched representatives
satisfies the checked width bounds of its order, in tables listing every known key of the
order. -/
theorem profile_lt_of_covered_table_core {m e k : ℕ} [NeZero e] {H : ℕ → ℚ} {F : ℚ} {T : WidthTables}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hF : (F : ℝ) ≤ a) (hF₀ : 0 ≤ F) (haU : a ≤ highStart)
    (hT : T.OK) (hkeys : ∀ key ∈ knownKeys, key.order = e → key ∈ T.keys)
    (checks : WidthChecksOn F T e H) (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH : anchor ≤ (H 1 : ℝ)) (hH₁ : (H 1 : ℝ) + 2 * anchor < 1) (hH₂ : (H 2 : ℝ) + anchor < 1)
    {reps : List ℕ} (hcovered : targetsCovered m e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    {C : Finset (ZMod e)} {b : ZMod e} (hcard : C.card = k + 1) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C)) (hclass : ∀ᶠ n : ℕ in U, m ∣ n)
    (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hraw : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => C),
      ProfileTail U S (1 : ZMod e) r (H j : ℝ)) : P anchor < benchmark := by
  have hz : (0 : ZMod e) ∈ C + C := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, zero_add _⟩
  have hb : b ≠ 0 := by
    rintro rfl
    exact hmiss (Finset.mem_add.mpr ⟨0, hz, 0, hzero, zero_add _⟩)
  obtain ⟨n, hn, hnb⟩ := (hclass.and hbEvent).exists
  obtain ⟨w₀, t₀, ht₀, hw₀, hwb⟩ := exists_unit_rep hcovered hn hb hnb
  obtain ⟨hlt, hcore⟩ := hsearch t₀ ht₀
  exact profile_lt_of_searched_core hP hF hF₀ haU hT hkeys checks hH₀ hH hH₁ hH₂ hcore hlt hw₀ hcard hzero
    hmiss haper hwb hbEvent hraw

/-- A core on a class of multiples whose targets are covered by searched representatives
satisfies the checked width bounds of its order in the ramp tables. -/
theorem profile_lt_of_covered_core {m e k : ℕ} [NeZero e] {H : ℕ → ℚ}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (checks : WidthChecks e H) (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH : anchor ≤ (H 1 : ℝ)) (hH₁ : (H 1 : ℝ) + 2 * anchor < 1) (hH₂ : (H 2 : ℝ) + anchor < 1)
    {reps : List ℕ} (hcovered : targetsCovered m e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    {C : Finset (ZMod e)} {b : ZMod e} (hcard : C.card = k + 1) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C)) (hclass : ∀ᶠ n : ℕ in U, m ∣ n)
    (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hraw : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => C),
      ProfileTail U S (1 : ZMod e) r (H j : ℝ)) : P anchor < benchmark :=
  profile_lt_of_covered_table_core hP (by simpa [scaleFloor, shortStart] using ha) (by norm_num [scaleFloor])
    haU globalTables_ok (fun _ hk _ => globalTables_keys ▸ hk) checks hH₀ hH hH₁ hH₂ hcovered hsearch hcard
    hzero hmiss haper hclass hbEvent hraw

/-- At an extremal prime order, checked widths at heights with the three
complementary gaps exclude every core with full tails. -/
theorem profile_lt_of_progression_core {p : ℕ} [Fact p.Prime] {H : ℕ → ℚ}
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hp : p ∈ primeProgressionOrders) (hP : StandingProfile U S P a) (ha : shortStart ≤ a)
    (haU : a ≤ highStart) (checks : WidthChecks p H) (hH₀ : ∀ k : ℕ, 0 < k → 0 ≤ (H k : ℝ))
    (hH : anchor ≤ (H 1 : ℝ)) (hH₁ : (H 1 : ℝ) + 2 * anchor < 1) (hH₂ : (H 2 : ℝ) + anchor < 1)
    {C : Finset (ZMod p)} {b : ZMod p} (hcard : C.card = (p + 1) / 3) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (hraw : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod p) r (H k : ℝ)) : P anchor < benchmark := by
  obtain ⟨_, l, v, hkey, htarget, hC₀, hv, hb, hTail⟩ :=
    normalize_progression_tails hp hcard hzero hmiss hbEvent hraw
  exact profile_lt_of_normalized_core hP ha haU checks hH₀ hH hH₁ hH₂ hkey htarget hC₀ hv hb hTail

end Erdos361.Row20.TripledPrime
