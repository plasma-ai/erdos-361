module

public import Erdos361.UpperBound.Rows.T5b.Widths
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Endpoint equality in the moving width certificates

Keep the unused mass of the zero label in the sum of the row and
the weighted caps. At the final cutoff this gives a strict estimate
unless a cell reaches the benchmark. Such a cell can also force
the zero label to occupy its entire width.
-/

@[expose] public section

namespace Erdos361.Certificates.MovingWidths

private theorem cell_load {st : Setting} {b : ℕ} {C : List ℕ} {c : Cell} (hc : cellOK st b C c = true)
    {s : ℝ} {E : Finset ℕ} (hE₀ : 0 ∉ E)
    (hE : ∀ r ∈ E, r ∈ c.caps.map Prod.fst)
    (hexact : c.exact = true → ∀ r ∈ c.caps.map Prod.fst, r ∈ E)
    (hw : match c.row with
      | none => True
      | some w => ∀ r ∈ w.word, r ∈ E)
    {m y : ℕ → ℝ} (hf : Facts st b C s E m y) :
    0 < c.divisor ∧ (c.divisor : ℝ) * (m 0 + ∑ r ∈ E, m r) +
      ((c.divisor - c.coeff 0 : ℕ) : ℝ) * (st.zeroCap.val s - m 0) ≤ c.loadReal st s := by
  simp only [cellOK, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, hd⟩, hnd⟩, hcaps⟩, hrow⟩, -⟩, -⟩ := hc
  refine ⟨hd, ?_⟩
  have hrowle := hf.row_le hE₀ (c := c) hrow hw
  have hzero := sub_mul_le (d := c.divisor) (c := c.coeff 0) (hf.nonneg 0) le_rfl
  have hlabels : ∑ r ∈ E, ((c.divisor : ℝ) - c.coeff r) * m r ≤
      (c.caps.map fun x => ((c.divisor - c.coeff x.1 : ℕ) : ℝ) *
        c.partReal (capReal st x.2 s)).sum :=
    sum_le_list _ _ c.caps E hnd hE
      (fun x hx hxE => by
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        unfold Cell.partReal
        split_ifs with hex
        · exact absurd (hexact hex x.1 (List.mem_map_of_mem hx)) hxE
        · exact le_max_right _ _)
      (fun x hx hxE => sub_mul_le (hf.nonneg _) (by
        have hcap := hf.cap_le hxE (hcaps x hx).2
        unfold Cell.partReal
        split_ifs
        · exact hcap
        · exact hcap.trans (le_max_left _ _)))
  have hsplit : (c.divisor : ℝ) * (m 0 + ∑ r ∈ E, m r) =
      ((c.coeff 0 : ℝ) * m 0 + ∑ r ∈ E, (c.coeff r : ℝ) * m r) +
        (((c.divisor : ℝ) - c.coeff 0) * m 0 + ∑ r ∈ E, ((c.divisor : ℝ) - c.coeff r) * m r) := by
    have h₁ : ∑ r ∈ E, (c.divisor : ℝ) * m r = ∑ r ∈ E, (c.coeff r : ℝ) * m r +
        ∑ r ∈ E, ((c.divisor : ℝ) - c.coeff r) * m r := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [mul_add, Finset.mul_sum, h₁]
    ring
  rw [hsplit]
  unfold Cell.loadReal
  linarith only [hrowle, hzero, hlabels]

private theorem core_load_at_cutoff {st : Setting} {start finish : NQ} {K : CoreCert}
    (hK : coreOK st start finish K = true) {s : ℝ} (hs0 : (start.val : ℝ) ≤ s)
    (hs1 : s ≤ finish.val) (h2 : s + (st.height 2).val s < 1)
    (h1 : 2 * s + (st.height 1).val s < 1) {E : Finset ℕ} (hE : ∀ r ∈ E, 0 < r ∧ r < st.order)
    {m y : ℕ → ℝ} (hf : Facts st K.target K.support s E m y) :
    ∃ cs ∈ K.cases, ∃ c ∈ cs, cellOK st K.target K.support c = true ∧
      (c.s0.val : ℝ) ≤ s ∧ s ≤ c.s1.val ∧
      0 < c.divisor ∧ (c.divisor : ℝ) * (m 0 + ∑ r ∈ E, m r) +
      ((c.divisor - c.coeff 0 : ℕ) : ℝ) * (st.zeroCap.val s - m 0) ≤ c.loadReal st s := by
  simp only [coreOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hK
  obtain ⟨⟨⟨-, hlen⟩, hcases⟩, hcover⟩ := hK
  let l := (eligible st.order K.target K.support).filter fun r => decide (r ∈ E)
  have hsingle : ∀ r ∈ E, inMultiple st.order K.support 2 (comp st.order K.target r) = false := by
    intro r hr
    by_contra hin
    have h := hf.tail [r] (by simpa using hr) 2 (by norm_num) hlen
      (by simpa using Bool.not_eq_false _ |>.mp hin)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    linarith [hf.height_le hr]
  have hmem : ∀ r, r ∈ l ↔ r ∈ E := by
    intro r
    simp only [l, eligible, List.mem_filter, List.mem_range'_1, decide_eq_true_eq,
      Bool.not_eq_true']
    constructor
    · exact fun h => h.2
    · intro hr
      obtain ⟨h0, he⟩ := hE r hr
      exact ⟨⟨⟨h0, by omega⟩, hsingle r hr⟩, hr⟩
  have hpair : pairFree st.order K.target K.support l = true := by
    simp only [pairFree, List.all_eq_true, Bool.not_eq_true']
    intro r hr t ht
    by_contra hin
    have hr' := (hmem r).mp hr
    have ht' := (hmem t).mp ht
    have h := hf.tail [r, t] (by simp [hr', ht']) 1 le_rfl (by omega)
      (by simpa using Bool.not_eq_false _ |>.mp hin)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    linarith [hf.height_le hr', hf.height_le ht']
  have hsub : l ∈ (eligible st.order K.target K.support).sublists.filter
      (pairFree st.order K.target K.support) :=
    List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist, hpair⟩
  obtain ⟨cs, hcs, hcov⟩ := List.any_eq_true.mp (hcover l hsub)
  obtain ⟨hcells, hchain⟩ := hcases cs hcs
  obtain ⟨c, hc, hc₀, hc₁⟩ := chainOK_sound hchain hs0 hs1
  have hcovc := List.all_eq_true.mp hcov c hc
  simp only [Cell.covers, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcovc
  obtain ⟨⟨hlab, hex⟩, hword⟩ := hcovc
  refine ⟨cs, hcs, c, hc, hcells c hc, hc₀, hc₁, ?_⟩
  refine cell_load (hcells c hc) (fun h => lt_irrefl 0 (hE 0 h).1)
    (fun r hr => hlab r ((hmem r).mpr hr)) (fun hx r hr => (hmem r).mp ?_) ?_ hf
  · simp only [hx, Bool.not_true, Bool.false_or, List.all_eq_true, List.contains_iff_mem] at hex
    exact hex r hr
  rcases hrow : c.row with _ | w
  · trivial
  · simp only [hrow, List.all_eq_true, List.contains_iff_mem] at hword
    exact fun r hr => (hmem r).mp (hword r hr)

/-- Some covering cell pays for both the total mass and the unused zero width. -/
theorem core_load {st : Setting} {start finish : NQ} {K : CoreCert}
    (hK : coreOK st start finish K = true) {s : ℝ} (hs0 : (start.val : ℝ) ≤ s)
    (hs1 : s ≤ finish.val) (h2 : s + (st.height 2).val s < 1)
    (h1 : 2 * s + (st.height 1).val s < 1) {E : Finset ℕ} (hE : ∀ r ∈ E, 0 < r ∧ r < st.order)
    {m y : ℕ → ℝ} (hf : Facts st K.target K.support s E m y) :
    ∃ cs ∈ K.cases, ∃ c ∈ cs, 0 < c.divisor ∧ (c.divisor : ℝ) * (m 0 + ∑ r ∈ E, m r) +
      ((c.divisor - c.coeff 0 : ℕ) : ℝ) * (st.zeroCap.val s - m 0) ≤ c.loadReal st s := by
  obtain ⟨cs, hcs, c, hc, -, -, -, h⟩ := core_load_at_cutoff hK hs0 hs1 h2 h1 hE hf
  exact ⟨cs, hcs, c, hc, h⟩

end Erdos361.Certificates.MovingWidths

open Filter Topology
open OpenMathAgents (sumFinset)

namespace Erdos361.T5b

open Shared A15 T6 Certificates Certificates.MovingWidths

/-- The zero label is unchanged under multiplication by a unit. -/
theorem profile_load_of_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {st : Setting} {start finish : NQ} {K : CoreCert} {u : ℕ} (hP : StandingProfile U S P a)
    (hK : coreOK st start finish K = true) (hu : IsUnit (u : ZMod st.order))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod st.order) * (n : ZMod st.order) = K.target)
    (hC₀ : 0 ∈ K.support) (hs0 : (start.val : ℝ) ≤ s) (hs1 : s ≤ finish.val) (hs : 0 ≤ s)
    (hH : ∀ k, 1 ≤ k → k ≤ st.heights.length → 0 ≤ (st.height k).val s)
    (hsH : s ≤ (st.height 1).val s) (h2 : s + (st.height 2).val s < 1)
    (h1 : 2 * s + (st.height 1).val s < 1)
    (htail : ∀ k, 1 ≤ k → k ≤ st.heights.length →
      ∀ r ∈ sumFinset (fun _ : Fin k => coreSet st.order K.support),
        ProfileTail U S (u : ZMod st.order) r ((st.height k).val s))
    (hfloor : st.floor.val s ≤ a) (hzero : s - min a s ≤ st.zeroCap.val s) :
    ∃ μ lam : ZMod st.order → ℝ, LabelProfile U S s st.order μ lam ∧
      ∃ cs ∈ K.cases, ∃ c ∈ cs, 0 < c.divisor ∧
        (c.divisor : ℝ) * (st.order * P s) ≤ c.loadReal st s ∧
        (c.divisor : ℝ) * (st.order * P s) +
          ((c.divisor - c.coeff 0 : ℕ) : ℝ) * (st.zeroCap.val s - μ 0) ≤ c.loadReal st s := by
  have hK' := hK
  simp only [coreOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hK'
  obtain ⟨⟨⟨he, hlen⟩, -⟩, -⟩ := hK'
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hs he hu
  have hf := widthFacts D hP he hu hb hC₀ hs (by linarith) (by omega) hH hsH htail hfloor hzero
  obtain ⟨cs, hcs, c, hc, hd, hload⟩ := core_load hK hs0 hs1 h2 h1
    (fun r hr => Finset.mem_Ioo.mp (hE hr)) hf
  have h0 : 0 ∉ E := fun h => (lt_irrefl 0 (Finset.mem_Ioo.mp (hE h)).1)
  have : NeZero st.order := ⟨he.ne'⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs st.order
  have hμ : μ 0 = D.mass 0 := tendsto_nhds_unique (hL.mass 0) (by simpa using D.mass_limit 0)
  refine ⟨μ, lam, hL, cs, hcs, c, hc, hd, ?_⟩
  rw [D.total, Finset.sum_insert h0, hμ]
  exact ⟨(le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hf.zero))).trans hload, hload⟩

/-- A strict load check at the right endpoint gives a strict profile bound. -/
theorem profile_lt_of_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {st : Setting} {start finish : NQ} {K : CoreCert} {u : ℕ} (hP : StandingProfile U S P a)
    (hK : coreOK st start finish K = true) (hu : IsUnit (u : ZMod st.order))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod st.order) * (n : ZMod st.order) = K.target)
    (hC₀ : 0 ∈ K.support) (hs0 : (start.val : ℝ) ≤ s) (hs1 : s = finish.val) (hs : 0 ≤ s)
    (hH : ∀ k, 1 ≤ k → k ≤ st.heights.length → 0 ≤ (st.height k).val s)
    (hsH : s ≤ (st.height 1).val s) (h2 : s + (st.height 2).val s < 1)
    (h1 : 2 * s + (st.height 1).val s < 1)
    (htail : ∀ k, 1 ≤ k → k ≤ st.heights.length →
      ∀ r ∈ sumFinset (fun _ : Fin k => coreSet st.order K.support),
        ProfileTail U S (u : ZMod st.order) r ((st.height k).val s))
    (hfloor : st.floor.val s ≤ a) (hzero : s - min a s ≤ st.zeroCap.val s)
    (hstrict : ∀ cs ∈ K.cases, ∀ c ∈ cs,
      SQ.le (SQ.nsmul c.divisor (st.bench.at finish)) (c.load st finish) = false) :
    st.order * P s < st.bench.val s := by
  obtain ⟨-, -, -, cs, hcs, c, hc, hd, hload, -⟩ :=
    profile_load_of_core hP hK hu hb hC₀ hs0 hs1.le hs hH hsH h2 h1 htail hfloor hzero
  have hlt : (c.load st finish).val < (SQ.nsmul c.divisor (st.bench.at finish)).val := by
    exact lt_of_not_ge fun h => Bool.false_ne_true ((hstrict cs hcs c hc).symm.trans
      ((SQ.le_iff _ _).mpr h))
  have hlt' := (Rat.cast_lt (K := ℝ)).mpr hlt
  rw [cast_load, SQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, Affine.cast_at, ← hs1] at hlt'
  exact lt_of_mul_lt_mul_left (hload.trans_lt hlt') (Nat.cast_nonneg _)

end Erdos361.T5b
