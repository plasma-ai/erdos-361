module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Dense words on the right-hand order-seven ramp -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

/-- Reflect the sum of the remaining slots about the target. The first slot
and the reflected sum are disjoint in one residue class. Translate both by
the upper endpoint of the sum to keep the reflections nonnegative. -/
private theorem seven_right_word_finite {S : AddSubmonoid ℕ} {n E d k x : ℕ}
    {y : Fin k → ℕ} {p : ZMod d} {r : Fin k → ZMod d}
    {A : Finset ℕ} {B : Fin k → Finset ℕ} (hd : 0 < d) (hk : 1 ≤ k)
    (hn : n ∉ S) (ht : (n : ZMod d) = p + ∑ i, r i)
    (hA : ∀ z ∈ A, x ≤ z ∧ z ≤ E ∧ z ∈ S ∧ (z : ZMod d) = p)
    (hB : ∀ i, ∀ z ∈ B i, y i ≤ z ∧ z ≤ E ∧ z ∈ S ∧ (z : ZMod d) = r i)
    (hne : ∀ i, (B i).Nonempty) :
    d * (A.card + ∑ i, (B i).card) + min (x + k * E) n + ∑ i, y i ≤
      max (E + ∑ i, y i) n + k * E + d * k := by
  let T := sumFinset B
  let Y := ∑ i, y i
  let V := k * E
  have hT (z : ℕ) (hz : z ∈ T) :
      Y ≤ z ∧ z ≤ V ∧ z ∈ S ∧ (z : ZMod d) = ∑ i, r i := by
    obtain ⟨w, hw, rfl⟩ := (mem_sumFinset_iff _ _).mp hz
    refine ⟨Finset.sum_le_sum fun i _ => (hB i _ (hw i)).1, ?_,
      S.sum_mem fun i _ => (hB i _ (hw i)).2.2.1, ?_⟩
    · have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hB i _ (hw i)).2.1
      simpa [V] using h
    · rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => (hB i _ (hw i)).2.2.2
  let L := A.image (fun z => z + V)
  let R := T.image (fun z => n + V - z)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hz'
    have hv' := (hT v hv).2.1
    exact hn ((show u + v = n by omega) ▸ S.add_mem (hA _ hu).2.2.1 (hT _ hv).2.2.1)
  have hcard := card_mul_le_of_same_label (lo := min (x + V) n)
    (hi := max (E + Y) n + V - Y) hd (L ∪ R) (p + (V : ZMod d)) (by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hu₀, hu₁, _, hu'⟩ := hA u hu
        exact ⟨by omega, by omega, by rw [Nat.cast_add, hu']⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hv₀, hv₁, _, hv'⟩ := hT v hv
        refine ⟨by omega, by omega, ?_⟩
        rw [Nat.cast_sub (by omega), Nat.cast_add, ht, hv']
        abel)
  have hLcard : L.card = A.card := Finset.card_image_of_injective _
    (fun _ _ h => Nat.add_right_cancel h)
  have hRcard : R.card = T.card := by
    apply Finset.card_image_of_injOn
    intro u hu v hv h
    change n + V - u = n + V - v at h
    have hu' := (hT u hu).2.1
    have hv' := (hT v hv).2.1
    omega
  rw [Finset.card_union_of_disjoint hdisj, hLcard, hRcard] at hcard
  obtain ⟨z, hz⟩ := OpenMathAgents.sumFinset_nonempty B hne
  have hY := (hT z hz).1.trans (hT z hz).2.1
  have hg : (∑ i, (B i).card) + 1 ≤ T.card + k := by
    have h := Shared.sumsetGrowth k B hk hne
    unfold T
    omega
  have hsum := Nat.mul_le_mul_left d hg
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add] at hsum
  rw [Nat.mul_add] at hcard ⊢
  change d * A.card + d * (∑ i, (B i).card) + min (x + V) n + Y ≤ max (E + Y) n + V + d * k
  omega

/-- Pass the reflection bound to the limiting masses and least scales. -/
private theorem seven_right_word_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d k : ℕ} [NeZero d] {μ lam : ZMod d → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s d μ lam)
    (hs : 0 ≤ s) (hk : 1 ≤ k) (p : ZMod d) (r : Fin k → ZMod d)
    (ht : ∀ᶠ n : ℕ in U, (n : ZMod d) = p + ∑ i, r i)
    (hp : 0 < μ p) (hr : ∀ i, 0 < μ (r i)) :
    μ p + (∑ i, μ (r i)) + min (lam p + k * s) 1 + ∑ i, lam (r i) ≤
      max (s + ∑ i, lam (r i)) 1 + k * s := by
  classical
  let E (n : ℕ) := ⌊s * n⌋₊
  let A (n : ℕ) := labelMembers (S n) (E n) d p
  let B (n : ℕ) (i : Fin k) := labelMembers (S n) (E n) d (r i)
  obtain ⟨x, hx, hX⟩ := hL.least p hp
  choose y hy hY using fun i => hL.least (r i) (hr i)
  have hm := (hL.mass p).add (tendsto_finsetSum Finset.univ fun i _ => hL.mass (r i))
  have hmin := tendsto_finsetSum Finset.univ fun i _ => hY i
  have hE := tendsto_floor_mul_div hP.le_atTop hs
  have hV := hE.const_mul (k : ℝ)
  have h1 := tendsto_const_nhds (x := (1 : ℝ)) (f := (U : Filter ℕ))
  have herror : Tendsto (fun n : ℕ => ((d : ℝ) * k) / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
  have hleft := (hm.add ((hX.add hV).min h1)).add hmin
  have hright := (((hE.add hmin).max h1).add hV).add herror
  rw [add_zero] at hright
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [hP.omits, ht, hx, eventually_all.2 hy, hP.le_atTop (eventually_gt_atTop 0)]
    with n hn ht' hx' hy' hn'
  have hA (z : ℕ) (hz : z ∈ A n) : x n ≤ z ∧ z ≤ E n ∧ z ∈ S n ∧ (z : ZMod d) = p :=
    ⟨hx'.2 z hz, (mem_labelMembers.mp hz).2⟩
  have hB (i : Fin k) (z : ℕ) (hz : z ∈ B n i) :
      y i n ≤ z ∧ z ≤ E n ∧ z ∈ S n ∧ (z : ZMod d) = r i :=
    ⟨(hy' i).2 z hz, (mem_labelMembers.mp hz).2⟩
  have hfin := seven_right_word_finite (y := fun i => y i n) (NeZero.pos d) hk hn ht'
    hA hB (fun i => ⟨_, (hy' i).1⟩)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  have h := div_le_div_of_nonneg_right (Nat.cast_le.mpr hfin) hnR.le
  simpa only [A, B, E, Nat.cast_add, Nat.cast_mul, Nat.cast_min, Nat.cast_max, Nat.cast_sum,
    add_div, ← min_div_div_right hnR.le, ← max_div_div_right hnR.le, div_self hnR.ne',
    mul_div_assoc, mul_add, Finset.sum_div, Finset.mul_sum] using h

/-- For a word of full labels the occupied widths add up to the whole
available width. Its upper endpoint exceeds one, so the reflection
bound forces the lower endpoint to be at least one. -/
theorem seven_right_word {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {d : ℕ} [NeZero d] {μ lam : ZMod d → ℝ} {b : ZMod d}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s d μ lam)
    (htarget : ∀ᶠ n : ℕ in U, (n : ZMod d) = b) (hs : 13 / 36 ≤ s)
    (word : List (ZMod d)) (hlen : 3 ≤ word.length) (hsum : word.sum = b)
    (hfull : ∀ r ∈ word, 0 < μ r ∧ lam r + μ r = s) : 1 ≤ (word.map lam).sum := by
  obtain _ | ⟨p, w⟩ := word
  · simp at hlen
  simp only [List.length_cons] at hlen
  let r (i : Fin w.length) := w.get i
  have ht : ∀ᶠ n : ℕ in U, (n : ZMod d) = p + ∑ i, r i := by
    rw [← List.sum_ofFn, show List.ofFn r = w from List.ofFn_get w, ← List.sum_cons, hsum]
    exact htarget
  obtain ⟨hp, hwp⟩ := hfull p List.mem_cons_self
  have hr (i : Fin w.length) := hfull (r i) (List.mem_cons_of_mem _ (List.get_mem w i))
  have h := seven_right_word_bound hP hL (by linarith) (by omega) p r ht hp (fun i => (hr i).1)
  have hμ : 0 < ∑ i, μ (r i) :=
    Finset.sum_pos (fun i _ => (hr i).1) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hw : (∑ i, lam (r i)) + ∑ i, μ (r i) = w.length * s := by
    rw [← Finset.sum_add_distrib]
    simp only [(fun i => (hr i).2), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have ht' : 1 < s + w.length * s := by
    have hlen' : (2 : ℝ) ≤ w.length := by exact_mod_cast (show 2 ≤ w.length by omega)
    linarith only [hs, mul_le_mul_of_nonneg_right hlen' (by linarith only [hs] : 0 ≤ s)]
  have heq : (∑ i, lam (r i)) = (w.map lam).sum := by
    rw [← List.sum_ofFn, show List.ofFn (fun i => lam (r i)) = w.map lam from
      List.ofFn_getElem_eq_map w lam]
  rw [List.map_cons, List.sum_cons, ← heq]
  rw [min_def, max_def] at h
  split_ifs at h <;> linarith

end Erdos361.Reciprocal
