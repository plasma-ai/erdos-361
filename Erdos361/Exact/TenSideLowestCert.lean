module

public import Erdos361.Exact.TenSideLowestCertChecks
import all Erdos361.Certificates.Row3Triples.Sound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! # Strict tripled-pair bounds at the end of the order-ten plateau -/

@[expose] public section

namespace Erdos361.Certificates.Row3Triples

open Row3Caps (val_cut val_mu val_one)
open T6TripledWidths (CoreKey knownKeys)

/-- The checked rows bound the mass by the leaf cost, which is strictly
below the benchmark at both cap leaves and weighted leaves. -/
private theorem strictTree_sound {K : Key} {E : Finset ℕ} {m height : ℕ → ℝ}
    (hF : Facts K.order K.target K.masks E m height) (he : 0 < K.order)
    (hcap : ∀ r ∈ insert 0 E, m r ≤ ((K.caps.getD r (NQ.ofNat 0)).val : ℝ)) :
    ∀ (t : Tree) (present absent : List ℕ), treeOK K present absent t = true →
      strictTree K absent t = true → (∀ r ∈ present, r ∈ E) →
      (∀ r ∈ absent, r ∉ E ∧ r ≠ 0) → ∑ r ∈ insert 0 E, m r < K.order * (3 / 55) := by
  classical
  intro t
  induction t with
  | bound =>
    intro present absent _ hs _ habs
    simp only [strictTree, NQ.lt_iff] at hs
    have h := (Rat.cast_lt (K := ℝ)).mpr hs
    rw [cast_val_foldr_add, NQ.val_nsmul, val_mu, List.map_map] at h
    push_cast at h
    rw [sum_eq_columns he hF.range habs m]
    refine lt_of_le_of_lt ?_ h
    rw [sum_columns]
    refine Finset.sum_le_sum fun r _ => ?_
    simp only [Function.comp_apply]
    split_ifs with hr
    · exact hcap r hr
    · exact_mod_cast NQ.val_nonneg _
  | negative word depth =>
    intro present absent hOK _ hpres _
    simp only [treeOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, List.contains_iff_mem, Nat.ble_eq, NQ.lt_iff] at hOK
    obtain ⟨⟨⟨⟨⟨hne, hall⟩, h1⟩, -⟩, hbit⟩, hlt⟩ := hOK
    have hw := hF.word word hne (fun x hx => hpres x (hall x hx)) depth h1 hbit
    have hsum : 0 ≤ (word.map m).sum := List.sum_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact hF.nonneg y
    have hlt' := (Rat.cast_lt (K := ℝ)).mpr hlt
    rw [val_wordValue, val_one] at hlt'
    push_cast at hlt'
    linarith
  | dual den rows =>
    intro present absent hOK hs hpres habs
    simp only [treeOK, Bool.and_eq_true, List.all_eq_true] at hOK
    obtain ⟨⟨⟨-, hvalid⟩, hload⟩, -⟩ := hOK
    let bins := (insert 0 E).filter fun r => m r ≠ 0
    have hbins : ∑ r ∈ bins, m r = ∑ r ∈ insert 0 E, m r :=
      Finset.sum_filter_of_ne fun _ _ h => h
    have hdual := mul_sum_le_of_dual_finset rows bins (fun p => (p.weight : ℝ))
      (fun p r => (p.coeff r : ℝ)) (fun p => ((p.bound K.caps).val : ℝ)) m (den : ℝ)
      (fun r _ => hF.nonneg r) (fun p _ => Nat.cast_nonneg _)
      (fun p hp => by
        refine le_trans ?_ (row_sound hF hcap hpres (hvalid p hp) bins)
        exact Finset.sum_le_sum fun r hr => by rw [ite_eq_left (Finset.mem_filter.mp hr).1])
      (fun r hr => by
        obtain ⟨hr, hne⟩ := Finset.mem_filter.mp hr
        have hrl : r ∈ columns K.order absent := by
          simp only [columns, List.mem_filter, List.mem_range, Bool.not_eq_true',
            Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
          rcases Finset.mem_insert.mp hr with rfl | hr
          · exact ⟨he, fun h => (habs 0 h).2 rfl⟩
          · exact ⟨(hF.range r hr).2, fun h => (habs r h).1 hr⟩
        have h := hload r hrl
        simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
        rcases h with h | h
        · have hc := hcap r hr
          simp only [NQ.val, h, Nat.cast_zero, zero_div, Rat.cast_zero] at hc
          exact absurd (le_antisymm hc (hF.nonneg r)) hne
        · have h' : (den : ℝ) ≤ (((rows.map fun p => p.weight * p.coeff r).sum : ℕ) : ℝ) := by
            exact_mod_cast h
          rw [cast_list_sum, List.map_map] at h'
          simpa [Function.comp_def] using h')
    simp only [strictTree, NQ.lt_iff] at hs
    have h := (Rat.cast_lt (K := ℝ)).mpr hs
    rw [cast_val_foldr_add, List.map_map, NQ.val_nsmul, NQ.val_nsmul, val_mu] at h
    simp only [Function.comp_def, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast] at h
    push_cast at h
    rw [← hbins]
    exact lt_of_mul_lt_mul_left (hdual.trans_lt h) (Nat.cast_nonneg _)
  | split r yes no ihyes ihno =>
    intro present absent hOK hs hpres habs
    simp only [treeOK, Bool.and_eq_true, Nat.ble_eq] at hOK
    simp only [strictTree, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨⟨hr1, -⟩, -⟩, -⟩, hyes⟩, hno⟩ := hOK
    by_cases hr : r ∈ E
    · exact ihyes _ _ hyes hs.1 (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hr
        · exact hpres x hx) habs
    · exact ihno _ _ hno hs.2 hpres fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hr, by omega⟩
        · exact habs x hx

/-- Every listed key gives a strict bound for every choice of present labels. -/
private theorem listed_sound_strict {e t : ℕ} {l : List ℕ} (h : listed e t l = true)
    {E : Finset ℕ} {m height : ℕ → ℝ} (hF : Facts e t (masksOf e l) E m height) :
    ∑ r ∈ insert 0 E, m r < e * (3 / 55) := by
  obtain ⟨K, hK, hmatch⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmatch
  have hok := List.all_eq_true.mp allKeys_ok K hK
  have hs := List.all_eq_true.mp strict_keys K hK
  simp only [keyOK, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.beq_eq, beq_iff_eq, NQ.le_iff, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨he, -⟩, -⟩, -⟩, hmasks⟩, hcut⟩, hcaps⟩, htree⟩ := hok
  rw [← show K.masks = masksOf K.order K.support from hmasks] at hF
  have hcap : ∀ r ∈ insert 0 E, m r ≤ ((K.caps.getD r (NQ.ofNat 0)).val : ℝ) := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · have := (Rat.cast_le (K := ℝ)).mpr hcut
      rw [val_cut] at this
      push_cast at this
      linarith [hF.zero]
    · have hr' := hF.range r hr
      rcases hcaps r hr'.2 with h | h
      · omega
      · exact (le_capOf hF hr).trans (by exact_mod_cast h)
  exact strictTree_sound hF he hcap K.tree [] [] htree hs (by simp) (by simp)

/-- The tripled width tables for row 3 have strict bounds. -/
theorem known_sound_strict {e t : ℕ} {l : List ℕ} (he : e ∈ tableOrders)
    (hkey : (⟨e, t, l⟩ : CoreKey) ∈ knownKeys) {E : Finset ℕ} {m height : ℕ → ℝ}
    (hF : Facts e t (masksOf e l) E m height) : ∑ r ∈ insert 0 E, m r < e * (3 / 55) := by
  have h := List.all_eq_true.mp known_listed _ hkey
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem.mpr he] at h
  exact listed_sound_strict (h.resolve_left (by simp)) hF

/-- The order-50 cores with target 10 have strict bounds. -/
theorem core50_sound_strict {l : List ℕ} (hl : l ∈ T6Order50.cores)
    {E : Finset ℕ} {m height : ℕ → ℝ} (hF : Facts 50 10 (masksOf 50 l) E m height) :
    ∑ r ∈ insert 0 E, m r < 50 * (3 / 55) := by
  have h := List.all_eq_true.mp cores_listed l hl
  exact_mod_cast listed_sound_strict h hF

end Erdos361.Certificates.Row3Triples
