module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.Trim
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.LinearCombination

/-! # Quotient tools of the FixedLarge upper ranges

The upper ranges use the actual stabilizer quotient of an omitted word with `j` slots
through `E` and `h` slots through `T` (`word_quotient`), the count of the members of an interval
in one residue class (`card_filter_class_le`, `card_le_of_labels`), and the Lev word of
`Anchors/Trim.lean` whose class condition is `(h + j) ρ = 0` rather than `d ∣ h + j`
(`levWord_not_straddle`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row0Ranges

/-! ## The actual stabilizer quotient of a word -/

/-- The iterated sumset of a family is its finite sum. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- Reducing the residues modulo `x` to a divisor `e` gives the residues modulo `e`. -/
private theorem image_cast_rowResidues {S : AddSubmonoid ℕ} {x e : ℕ} (hex : e ∣ x) (E : ℕ) :
    (rowResidues S x E).image (ZMod.cast : ZMod x → ZMod e) = rowResidues S e E := by
  classical
  unfold rowResidues
  rw [Finset.image_image]
  exact Finset.image_congr fun z _ => ZMod.cast_natCast hex z

/-- **The actual stabilizer quotient of a word**. An omitted word
with `j` slots through `E` and `h` slots through `T`, within the budget `n + x` for a positive
member `x`, has a quotient of order `e ∣ x` in which the word of labels `j C₀ + h C₁` omits the
target and is aperiodic. Kneser's theorem bounds the ranks, and each slot has at most
`|labels| · x / e` residues modulo `x`. -/
theorem word_quotient {S : AddSubmonoid ℕ} {n x E T j h : ℕ} (hxS : x ∈ S) (hx : 0 < x)
    (hn : n ∉ S) (hjh : 1 ≤ j + h) (hbudget : j * E + h * T + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧
      Aperiodic (j • rowResidues S e E + h • rowResidues S e T) ∧
      (n : ZMod e) ∉ j • rowResidues S e E + h • rowResidues S e T ∧
      j * (rowResidues S e E).card + h * (rowResidues S e T).card + 2 ≤ e + j + h ∧
      (1 ≤ j → (rowResidues S x E).card * e ≤ (rowResidues S e E).card * x) ∧
      (1 ≤ h → (rowResidues S x T).card * e ≤ (rowResidues S e T).card * x) := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  let T' : Fin (j + h) → ℕ := Fin.append (fun _ : Fin j => E) (fun _ : Fin h => T)
  let R := fun i => rowResidues S x (T' i)
  have hT : ∑ i, T' i = j * E + h * T := by
    simp [T', Fin.sum_univ_add]
  have hmiss := Shared.wordOmission S n x _ T' hn hxS hx (by rw [hT]; exact hbudget)
  obtain ⟨e, hex, he, hpre, haper, -, hrank, hcard⟩ :=
    Shared.kneserZModQuotient x _ R hjh (fun i => ⟨0, zero_mem_rowResidues S x (T' i)⟩)
  have hR (i : Fin (j + h)) : (R i).image (ZMod.cast : ZMod x → ZMod e) =
      rowResidues S e (T' i) := image_cast_rowResidues hex (T' i)
  have hword : sumFinset (fun i => (R i).image (ZMod.cast : ZMod x → ZMod e)) =
      j • rowResidues S e E + h • rowResidues S e T := by
    rw [sumFinset_eq_sum, Fin.sum_univ_add]
    simp [hR, T', Fin.append_left, Fin.append_right]
  have hcast : ((n : ZMod x).cast : ZMod e) = (n : ZMod e) := ZMod.cast_natCast hex n
  have hnot : (n : ZMod e) ∉ j • rowResidues S e E + h • rowResidues S e T := by
    rw [← hword, ← hcast]
    exact fun h' => hmiss ((hpre _).mpr h')
  refine ⟨e, he, hex, by rw [← hword]; exact haper, hnot, ?_, fun hj => ?_, fun hh => ?_⟩
  · have h' := hrank _ hmiss
    simp only [hR, T', Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h'
    omega
  · have h' := hcard (Fin.castAdd h ⟨0, hj⟩)
    rw [hR] at h'
    simp only [R, T', Fin.append_left] at h'
    exact h'
  · have h' := hcard (Fin.natAdd j ⟨0, hh⟩)
    rw [hR] at h'
    simp only [R, T', Fin.append_right] at h'
    exact h'

/-! ## Counting by residue class -/

/-- **Host count.** A set of naturals in `[lo, hi]` has at most `(hi - lo) / c + 1` members in
each class modulo `c`. -/
theorem card_filter_class_le {X : Finset ℕ} {lo hi c : ℕ}
    (hX : X ⊆ Finset.Icc lo hi) (r : ZMod c) :
    (X.filter (fun z : ℕ => (z : ZMod c) = r)).card ≤ (hi - lo) / c + 1 := by
  classical
  have h := Finset.card_le_card_of_injOn (fun z : ℕ => (z - lo) / c)
    (s := X.filter (fun z : ℕ => (z : ZMod c) = r)) (t := Finset.range ((hi - lo) / c + 1))
    (by
      intro z hz
      have := Finset.mem_Icc.mp (hX (Finset.mem_filter.mp hz).1)
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))))
    (by
      intro z hz z' hz' hzz'
      replace hz := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      replace hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz')
      have hlo := (Finset.mem_Icc.mp (hX hz.1)).1
      have hlo' := (Finset.mem_Icc.mp (hX hz'.1)).1
      have hmod : z - lo ≡ z' - lo [MOD c] := by
        refine Nat.ModEq.add_right_cancel' lo ?_
        rw [Nat.sub_add_cancel hlo, Nat.sub_add_cancel hlo']
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (hz.2.trans hz'.2.symm)
      have h₁ := Nat.div_add_mod (z - lo) c
      have h₂ := Nat.div_add_mod (z' - lo) c
      simp only at hzz'
      rw [hzz', hmod] at h₁
      omega)
  simpa using h

/-- **Fiberwise count.** If the labels modulo `c` of `X ⊆ [lo, hi]` lie in `A ∋ u`, then `X` has
at most `(|A| - 1)((hi - lo) / c + 1)` members outside the class `u`. -/
theorem card_le_of_labels {X : Finset ℕ} {lo hi c : ℕ}
    (hX : X ⊆ Finset.Icc lo hi) {A : Finset (ZMod c)} (hA : ∀ z ∈ X, (z : ZMod c) ∈ A)
    {u : ZMod c} (hu : u ∈ A) :
    X.card ≤ (A.card - 1) * ((hi - lo) / c + 1) +
      (X.filter (fun z : ℕ => (z : ZMod c) = u)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ℕ => (z : ZMod c)) (t := A)
    (by intro z hz; exact hA z hz), ← Finset.add_sum_erase A _ hu]
  have hrest : ∑ r ∈ A.erase u, (X.filter (fun z : ℕ => (z : ZMod c) = r)).card ≤
      (A.card - 1) * ((hi - lo) / c + 1) := by
    calc _ ≤ ∑ _r ∈ A.erase u, ((hi - lo) / c + 1) :=
          Finset.sum_le_sum fun r _ => card_filter_class_le hX r
      _ = _ := by rw [Finset.sum_const, Finset.card_erase_of_mem hu, smul_eq_mul]
  omega

/-- **Fiberwise count, all classes.** If the labels modulo `c` of `X ⊆ [lo, hi]` lie in a
nonempty `A`, then `|X| ≤ |A| ((hi - lo) / c + 1)`. -/
theorem card_le_card_labels_mul {X : Finset ℕ} {lo hi c : ℕ}
    (hX : X ⊆ Finset.Icc lo hi) {A : Finset (ZMod c)} (hA : ∀ z ∈ X, (z : ZMod c) ∈ A)
    {u : ZMod c} (hu : u ∈ A) : X.card ≤ A.card * ((hi - lo) / c + 1) := by
  have h₁ := card_le_of_labels hX hA hu
  have h₂ := card_filter_class_le hX u
  have h₃ : 1 ≤ A.card := Finset.card_pos.mpr ⟨u, hu⟩
  calc X.card ≤ (A.card - 1) * ((hi - lo) / c + 1) + ((hi - lo) / c + 1) := by omega
    _ = A.card * ((hi - lo) / c + 1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h₃]

/-! ## Lev words -/

/-- **A Lev word cannot straddle the target.** As `Anchors.lev_word_not_straddle`, with the class
condition `(h + e) ρ = 0` in `ZMod d`, so that a donor in the class `0` admits every word. -/
theorem levWord_not_straddle {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {X : ℕ → Finset ℕ}
    {lo hi g : ℕ → ℕ} {d h e m : ℕ} {ρ : ZMod d} {a w α ζ : ℝ} (hU : (U : Filter ℕ) ≤ atTop)
    (hS : ∀ᶠ n in U, n ∉ S n ∧ d ∣ n ∧ lo n ∈ S n ∧ hi n ∈ S n ∧ (∀ x ∈ X n, x ∈ S n) ∧
      (lo n : ZMod d) = ρ ∧ (hi n : ZMod d) = ρ)
    (hint : ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → h * lo n + g n ≤ z →
      z + g n ≤ h * hi n → z ∈ h • X n)
    (hlo : Tendsto (fun n => (lo n : ℝ) / n) U (𝓝 a))
    (hhi : Tendsto (fun n => (hi n : ℝ) / n) U (𝓝 (a + w)))
    (hα : Tendsto (fun n => ((h * lo n + g n : ℕ) : ℝ) / n) U (𝓝 α))
    (hζ : Tendsto (fun n => ((h * hi n : ℕ) : ℝ) / n - ((g n : ℕ) : ℝ) / n) U (𝓝 ζ))
    (hρ : ((h + e : ℕ) : ZMod d) * ρ = 0) (hm : m ≤ e) :
    1 ≤ α + e * a + m * w ∨ ζ + e * a + m * w ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hlow, hhigh⟩ := hcon
  -- The added copies `t n = (e - m) lo n + m hi n`.
  have ht : Tendsto (fun n => (((e - m) * lo n + m * hi n : ℕ) : ℝ) / n) U
      (𝓝 (e * a + m * w)) := by
    have hsum := (hlo.const_mul ((e : ℝ) - m)).add (hhi.const_mul (m : ℝ))
    rw [show ((e : ℝ) - m) * a + m * (a + w) = e * a + m * w by ring] at hsum
    refine Tendsto.congr (fun n => ?_) hsum
    push_cast [Nat.cast_sub hm]
    ring
  obtain ⟨n, ⟨hnS, hdn, hloS, hhiS, hXS, hloρ, hhiρ⟩, hintn, hl, hh, hn0⟩ :=
    (hS.and (hint.and (((hα.add ht).eventually
      (gt_mem_nhds (show α + (e * a + m * w) < 1 by linarith))).and
      (((hζ.add ht).eventually (lt_mem_nhds (show 1 < ζ + (e * a + m * w) by linarith))).and
        (hU (eventually_gt_atTop 0)))))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [← add_div, div_lt_one hn'] at hl
  rw [← sub_div, ← add_div, one_lt_div hn'] at hh
  have hl' : h * lo n + g n + ((e - m) * lo n + m * hi n) < n := by exact_mod_cast hl
  have hh' : n + g n < h * hi n + ((e - m) * lo n + m * hi n) := by
    have : (n : ℝ) + g n < (h * hi n : ℕ) + (((e - m) * lo n + m * hi n : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  -- The target minus the added copies lies in the Lev interval.
  set t := (e - m) * lo n + m * hi n with ht_def
  have htn : t ≤ n := by omega
  have hz : n - t ∈ h • X n := by
    refine hintn (n - t) ?_ (by omega) (by omega)
    rw [Nat.cast_sub htn, (ZMod.natCast_eq_zero_iff n d).mpr hdn, ht_def]
    push_cast [Nat.cast_sub hm] at hρ ⊢
    rw [hloρ, hhiρ]
    linear_combination (-1 : ZMod d) * hρ
  have htS : t ∈ S n := by
    refine (S n).add_mem ?_ ?_
    · simpa [smul_eq_mul] using (S n).nsmul_mem hloS (e - m)
    · simpa [smul_eq_mul] using (S n).nsmul_mem hhiS m
  have hmem := (S n).add_mem (Anchors.mem_of_mem_nsmul hXS hz) htS
  rw [Nat.sub_add_cancel htn] at hmem
  exact hnS hmem

end Erdos361.Row0Ranges
