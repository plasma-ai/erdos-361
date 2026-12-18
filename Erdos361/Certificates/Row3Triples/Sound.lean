module

public import Erdos361.Certificates.Dual
public import Erdos361.Certificates.Row3Caps.Sound
public import Erdos361.Certificates.Row3Triples.Checker
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! # The tripled pair of row 3: soundness

The facts of a key (`Facts`) are those of the label masses `m` and first heights of a prefix
through `c = 67/220` under tails from `k H₁` in the classes of the `k`-fold core sums: the floors,
packing, the symmetric bound, the words and the zero words. A checked key bounds the total mass
of the present labels and zero by `μ e` (`keyOK_sound`). -/

@[expose] public section

namespace Erdos361.Certificates.Row3Triples

open Row3Caps (cut mu one val_cut val_mu val_one)

/-- The facts of the masses `m` and first heights `height` of the present labels `E` of a key of
order `e` and target `b`, with the masks `masks` of the `k`-fold core sums. -/
structure Facts (e b : ℕ) (masks : List ℕ) (E : Finset ℕ) (m height : ℕ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ m r
  range : ∀ r ∈ E, 0 < r ∧ r < e
  zero : m 0 ≤ 67 / 220
  height_nonneg : ∀ r ∈ E, 0 ≤ height r
  pack : ∀ r ∈ E, m r ≤ 67 / 220 - height r
  floor : ∀ r ∈ E, ∀ q k : ℕ, 0 < q → 0 < k → (mask masks k).testBit (gap e b (q * r)) = true →
    1 - k * (153 / 440) ≤ q * height r
  symmetric : ∀ r ∈ E, ∀ q : ℕ, 2 ≤ q → q * r % e = b → ∀ f : ℝ, f ≤ height r →
    m r ≤ max (67 / 220 - 1 / (q : ℝ)) (1 / (q : ℝ) - f)
  word : ∀ w : List ℕ, w ≠ [] → (∀ x ∈ w, x ∈ E) → ∀ k : ℕ, 0 < k →
    (mask masks k).testBit (gap e b w.sum) = true →
    (w.map m).sum ≤ w.length * (67 / 220) - 1 + k * (153 / 440)
  zeroWord : ∀ w : List ℕ, w ≠ [] → (∀ x ∈ w, x ∈ E) → w.sum % e = b →
    m 0 + (w.map m).sum ≤ max 0 ((w.length : ℝ) * (67 / 220) - 1) + 153 / 440

theorem val_tail (k : ℕ) : (tail k).val = k * (153 / 440) := by
  rw [NQ.val, NQ.den]
  simp only [tail, Nat.mul_eq]
  push_cast
  ring

theorem val_wordValue (m k : ℕ) : (wordValue m k).val = m * (67 / 220) + k * (153 / 440) := by
  rw [wordValue, NQ.val_add, NQ.val_nsmul, val_cut, val_tail]

private theorem val_frac (a d : ℕ) (hd : 0 < d) : (⟨a, Nat.sub d 1⟩ : NQ).val = a / d :=
  NQ.val_ofFrac a hd

private theorem val_foldr_add (l : List NQ) : (l.foldr NQ.add (NQ.ofNat 0)).val = (l.map NQ.val).sum := by
  induction l with
  | nil => simp [NQ.val_ofNat]
  | cons a l ih => rw [List.foldr_cons, NQ.val_add, ih, List.map_cons, List.sum_cons]

private theorem cast_val_foldr_add (l : List NQ) :
    ((l.foldr NQ.add (NQ.ofNat 0)).val : ℝ) = (l.map fun q => (q.val : ℝ)).sum := by
  induction l with
  | nil => simp [NQ.val_ofNat]
  | cons a l ih => rw [List.foldr_cons, NQ.val_add, Rat.cast_add, ih, List.map_cons, List.sum_cons]

private theorem cast_list_sum (l : List ℕ) : ((l.sum : ℕ) : ℝ) = (l.map fun x : ℕ => (x : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.sum_cons, Nat.cast_add, ih, List.map_cons, List.sum_cons]

private theorem foldr_max_le {L : List ℕ} {f : ℕ → NQ} {h : ℝ} (h0 : 0 ≤ h)
    (hf : ∀ i ∈ L, ((f i).val : ℝ) ≤ h) :
    ((L.foldr (fun i acc => NQ.max (f i) acc) (NQ.ofNat 0)).val : ℝ) ≤ h := by
  induction L with
  | nil => simpa [NQ.val_ofNat] using h0
  | cons i L ih =>
    rw [List.foldr_cons, NQ.val_max, Rat.cast_max]
    exact max_le (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

private theorem le_foldr_min {L : List ℕ} {g : ℕ → Bool} {s : ℕ → NQ} {init : NQ} {x : ℝ}
    (hinit : x ≤ init.val) (hs : ∀ i ∈ L, g i = true → x ≤ (s i).val) :
    x ≤ ((L.foldr (fun i acc => cond (g i) (NQ.min (s i) acc) acc) init).val : ℝ) := by
  induction L with
  | nil => exact hinit
  | cons i L ih =>
    have ih' := ih fun j hj => hs j (by simp [hj])
    rw [List.foldr_cons]
    cases hg : g i
    · exact ih'
    · rw [Bool.cond_true, NQ.val_min, Rat.cast_min]
      exact le_min (hs i (by simp) hg) ih'

variable {e b : ℕ} {masks : List ℕ} {E : Finset ℕ} {m height : ℕ → ℝ}

/-- The floor of a present label is at most its first height. -/
theorem floorOf_le (hF : Facts e b masks E m height) {r : ℕ} (hr : r ∈ E) :
    ((floorOf e b masks r).val : ℝ) ≤ height r := by
  apply foldr_max_le (hF.height_nonneg r hr)
  intro i _
  have hq : 0 < 440 * (i + 1) := by omega
  unfold floorAt
  simp only [Nat.mul_eq]
  cases h₁ : Nat.testBit (mask masks 1) (gap e b ((i + 1) * r))
  · cases h₂ : Nat.testBit (mask masks 2) (gap e b ((i + 1) * r))
    · simpa [NQ.val_ofNat] using hF.height_nonneg r hr
    · have hfl := hF.floor r hr (i + 1) 2 (by omega) (by omega) h₂
      rw [Bool.cond_false, Bool.cond_true, val_frac _ _ hq]
      push_cast at hfl ⊢
      rw [div_le_iff₀ (by positivity)]
      nlinarith
  · have hfl := hF.floor r hr (i + 1) 1 (by omega) (by omega) h₁
    rw [Bool.cond_true, val_frac _ _ hq]
    push_cast at hfl ⊢
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- The cap of a present label bounds its mass. -/
theorem le_capOf (hF : Facts e b masks E m height) {r : ℕ} (hr : r ∈ E) :
    m r ≤ (capOf e b masks r).val := by
  have hf := floorOf_le hF hr
  apply le_foldr_min
  · rw [NQ.val_tsub, val_cut]
    push_cast
    linarith [hF.pack r hr, le_max_left (67 / 220 - ((floorOf e b masks r).val : ℝ)) 0]
  · intro i _ hg
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hg
    have hs := hF.symmetric r hr (i + 1) (by omega) hg.2 _ hf
    have hq : (0 : ℕ) < i + 1 := by omega
    rw [symmetric, NQ.val_max, NQ.val_tsub, NQ.val_tsub, val_cut, val_frac _ _ hq]
    push_cast at hs ⊢
    exact hs.trans (max_le_max (le_max_left _ _) (le_max_left _ _))

private theorem sum_count_le {S : Finset ℕ} (w : List ℕ) {g : ℕ → ℝ} (hg : ∀ r, 0 ≤ g r) :
    ∑ r ∈ S, (w.count r : ℝ) * g r ≤ (w.map g).sum := by
  classical
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  calc ∑ r ∈ S, (w.count r : ℝ) * g r ≤ ∑ r ∈ S ∪ w.toFinset, (w.count r : ℝ) * g r :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun r _ _ => mul_nonneg (Nat.cast_nonneg _) (hg r)
    _ = ∑ r ∈ w.toFinset, (w.count r : ℝ) * g r := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro r _ hr
        rw [List.count_eq_zero_of_not_mem (by simpa using hr), Nat.cast_zero, zero_mul]

private theorem sum_columns (n : ℕ) (absent : List ℕ) (f : ℕ → ℝ) :
    ((columns n absent).map f).sum =
      ∑ r ∈ (Finset.range n).filter (fun r => absent.contains r = false), f r := by
  rw [columns, ← List.sum_toFinset _ (List.nodup_range.filter _)]
  congr 1
  ext r
  simp

/-- The mass of zero and the present labels, as a function on all labels. -/
private theorem sum_eq_columns {n : ℕ} (hn : 0 < n) (hE : ∀ r ∈ E, 0 < r ∧ r < n)
    {absent : List ℕ} (habs : ∀ r ∈ absent, r ∉ E ∧ r ≠ 0) (m : ℕ → ℝ) :
    ∑ r ∈ insert 0 E, m r = ∑ r ∈ (Finset.range n).filter (fun r => absent.contains r = false),
      if r ∈ insert 0 E then m r else 0 := by
  classical
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
  intro r hr
  rw [Finset.mem_filter, Finset.mem_range, Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact ⟨hn, fun h => (habs 0 h).2 rfl⟩
  · exact ⟨(hE r hr).2, fun h => (habs r h).1 hr⟩

/-- A valid row bounds its weighted masses, zero outside zero and the present labels. -/
private theorem row_sound {K : Key} (hF : Facts K.order K.target K.masks E m height)
    (hcap : ∀ r ∈ insert 0 E, m r ≤ ((K.caps.getD r (NQ.ofNat 0)).val : ℝ))
    {present : List ℕ} (hpres : ∀ r ∈ present, r ∈ E) {p : Row}
    (hp : p.valid K.order K.target K.masks present = true) (S : Finset ℕ) :
    ∑ r ∈ S, (p.coeff r : ℝ) * (if r ∈ insert 0 E then m r else 0) ≤
      ((p.bound K.caps).val : ℝ) := by
  classical
  set m' : ℕ → ℝ := fun r => if r ∈ insert 0 E then m r else 0 with hm'
  have hm'0 (r : ℕ) : 0 ≤ m' r := by
    simp only [hm']
    split_ifs
    · exact hF.nonneg r
    · exact le_rfl
  have hmE {w : List ℕ} (hw : ∀ x ∈ w, x ∈ E) : w.map m' = w.map m :=
    List.map_congr_left fun x hx => by simp [hm', hw x hx]
  rcases p with ⟨kind, labels, depth, weight⟩
  match kind, hp with
  | 0, hp =>
    simp only [Row.valid, Nat.beq_eq, List.length_eq_one_iff] at hp
    obtain ⟨l, rfl⟩ := hp
    have hc (r : ℕ) : (({ kind := 0, labels := [l], depth := depth, weight := weight } : Row).coeff r : ℝ) =
        ([l].count r : ℝ) := by
      simp [Row.coeff]
    simp only [hc]
    refine (sum_count_le [l] hm'0).trans ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Row.bound,
      List.headD_cons]
    simp only [hm']
    split_ifs with h
    · exact hcap l h
    · exact_mod_cast NQ.val_nonneg _
  | 1, hp =>
    simp only [Row.valid, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, List.contains_iff_mem, Nat.ble_eq, NQ.le_iff] at hp
    obtain ⟨⟨⟨⟨⟨hne, hall⟩, h1⟩, -⟩, hbit⟩, hone⟩ := hp
    have hw : ∀ x ∈ labels, x ∈ E := fun x hx => hpres x (hall x hx)
    have hc (r : ℕ) : (({ kind := 1, labels := labels, depth := depth, weight := weight } : Row).coeff r : ℝ) =
        (labels.count r : ℝ) := by
      simp [Row.coeff]
    simp only [hc]
    refine (sum_count_le labels hm'0).trans ?_
    rw [hmE hw]
    have hword := hF.word labels hne hw depth h1 hbit
    simp only [Row.bound, NQ.val_tsub, val_wordValue, val_one]
    push_cast
    exact hword.trans (le_trans (le_of_eq (by ring)) (le_max_left _ _))
  | 2, hp =>
    simp only [Row.valid, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, List.contains_iff_mem, Nat.beq_eq] at hp
    obtain ⟨⟨hne, hall⟩, hsum⟩ := hp
    have hw : ∀ x ∈ labels, x ∈ E := fun x hx => hpres x (hall x hx)
    have hc (r : ℕ) : (({ kind := 2, labels := labels, depth := depth, weight := weight } : Row).coeff r : ℝ) =
        (labels.count r : ℝ) + if r = 0 then 1 else 0 := by
      by_cases hr : r = 0 <;> simp [Row.coeff, hr]
    simp only [hc, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    have h₁ := sum_count_le (S := S) labels hm'0
    rw [hmE hw] at h₁
    have h₂ : ∑ r ∈ S, (if r = 0 then m' r else 0) ≤ m 0 := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · simp [hm']
      · exact hF.nonneg 0
    have hzero := hF.zeroWord labels hne hw hsum
    simp only [Row.bound, NQ.val_add, NQ.val_tsub, NQ.val_nsmul, val_cut, val_one, val_tail]
    push_cast
    rw [max_comm] at hzero
    linarith
  | n + 3, hp => simp [Row.valid] at hp

/-- A checked tree bounds the total mass of zero and the present labels by `μ e`. -/
theorem treeOK_sound {K : Key} (hF : Facts K.order K.target K.masks E m height)
    (he : 0 < K.order)
    (hcap : ∀ r ∈ insert 0 E, m r ≤ ((K.caps.getD r (NQ.ofNat 0)).val : ℝ)) :
    ∀ (t : Tree) (present absent : List ℕ), treeOK K present absent t = true →
      (∀ r ∈ present, r ∈ E) → (∀ r ∈ absent, r ∉ E ∧ r ≠ 0) →
      ∑ r ∈ insert 0 E, m r ≤ K.order * (3 / 55) := by
  classical
  intro t
  induction t with
  | bound =>
    intro present absent hOK hpres habs
    simp only [treeOK, NQ.le_iff] at hOK
    have hOK' := (Rat.cast_le (K := ℝ)).mpr hOK
    rw [cast_val_foldr_add, NQ.val_nsmul, val_mu, List.map_map] at hOK'
    push_cast at hOK'
    rw [sum_eq_columns he hF.range habs m]
    calc _ ≤ ∑ r ∈ (Finset.range K.order).filter (fun r => absent.contains r = false),
          ((K.caps.getD r (NQ.ofNat 0)).val : ℝ) := Finset.sum_le_sum fun r _ => by
            split_ifs with h
            · exact hcap r h
            · exact_mod_cast NQ.val_nonneg _
      _ = ((columns K.order absent).map fun r => ((K.caps.getD r (NQ.ofNat 0)).val : ℝ)).sum :=
          (sum_columns _ _ _).symm
      _ ≤ _ := hOK'
  | negative word depth =>
    intro present absent hOK hpres habs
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
    intro present absent hOK hpres habs
    simp only [treeOK, Bool.and_eq_true, Nat.ble_eq, NQ.le_iff, List.all_eq_true] at hOK
    obtain ⟨⟨⟨hden, hvalid⟩, hload⟩, hbound⟩ := hOK
    set m' : ℕ → ℝ := fun r => if r ∈ insert 0 E then m r else 0 with hm'
    have hm'0 (r : ℕ) : 0 ≤ m' r := by
      simp only [hm']
      split_ifs
      · exact hF.nonneg r
      · exact le_rfl
    set cols := (Finset.range K.order).filter (fun r => absent.contains r = false)
    set bins := cols.filter (fun r => (K.caps.getD r (NQ.ofNat 0)).num ≠ 0)
    have hbins : ∑ r ∈ bins, m' r = ∑ r ∈ cols, m' r := by
      apply Finset.sum_filter_of_ne
      intro r _ hr hnum
      apply hr
      have hval : (K.caps.getD r (NQ.ofNat 0)).val = 0 := by rw [NQ.val, hnum]; simp
      by_cases hE : r ∈ insert 0 E
      · have := hcap r hE
        rw [hval, Rat.cast_zero] at this
        simp only [hm', hE, ite_true]
        exact le_antisymm this (hF.nonneg r)
      · rw [Finset.mem_insert, not_or] at hE
        simp [hm', hE.1, hE.2]
    have hdual := mul_sum_le_of_dual_finset rows bins (fun p => (p.weight : ℝ))
      (fun p r => (p.coeff r : ℝ)) (fun p => ((p.bound K.caps).val : ℝ)) m' (den : ℝ)
      (fun r _ => hm'0 r) (fun p _ => Nat.cast_nonneg _)
      (fun p hp => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun r _ _ => mul_nonneg (Nat.cast_nonneg _) (hm'0 r)).trans
          (row_sound hF hcap hpres (hvalid p hp) cols))
      (fun r hr => by
        obtain ⟨hrc, hnum⟩ := Finset.mem_filter.mp hr
        have hrl : r ∈ columns K.order absent := by
          rw [columns, List.mem_filter, List.mem_range]
          obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hrc
          exact ⟨Finset.mem_range.mp hr1, by simpa using hr2⟩
        have h := hload r hrl
        simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
        rcases h with h | h
        · exact absurd h hnum
        · have h' : ((den : ℕ) : ℝ) ≤ (((rows.map fun p => p.weight * p.coeff r).sum : ℕ) : ℝ) := by
            exact_mod_cast h
          rw [cast_list_sum, List.map_map] at h'
          simpa [Function.comp_def] using h')
    have hbound' := (Rat.cast_le (K := ℝ)).mpr hbound
    rw [cast_val_foldr_add, List.map_map, NQ.val_nsmul, NQ.val_nsmul, val_mu] at hbound'
    simp only [Function.comp_def, NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast] at hbound'
    push_cast at hbound'
    have hden' : (0 : ℝ) < den := by exact_mod_cast hden
    rw [sum_eq_columns he hF.range habs m, ← hbins]
    have := hdual.trans hbound'
    nlinarith
  | split r yes no ihyes ihno =>
    intro present absent hOK hpres habs
    simp only [treeOK, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hOK
    obtain ⟨⟨⟨⟨⟨hr1, -⟩, -⟩, -⟩, hyes⟩, hno⟩ := hOK
    by_cases hr : r ∈ E
    · exact ihyes _ _ hyes (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hr
        · exact hpres x hx) habs
    · exact ihno _ _ hno hpres fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hr, by omega⟩
        · exact habs x hx

/-- **Soundness.** A checked key bounds the total mass of zero and the present labels by `μ e`. -/
theorem keyOK_sound {K : Key} (hK : keyOK K = true) {E : Finset ℕ} {m height : ℕ → ℝ}
    (hF : Facts K.order K.target K.masks E m height) :
    ∑ r ∈ insert 0 E, m r ≤ K.order * (3 / 55) := by
  simp only [keyOK, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq,
    NQ.le_iff, List.mem_range] at hK
  obtain ⟨⟨⟨⟨⟨⟨⟨he, -⟩, -⟩, -⟩, -⟩, hcut⟩, hcaps⟩, htree⟩ := hK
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
  exact treeOK_sound hF he hcap K.tree [] [] htree (by simp) (by simp)

end Erdos361.Certificates.Row3Triples
