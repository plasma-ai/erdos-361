module

public import Erdos361.Exact.FourRight
import Erdos361.Exact.FifthsFour
import all Erdos361.Exact.FourCount
import Erdos361.Exact.OuterPairs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# All maximizers on the order-four intervals

At the lower cutoff the two odd representatives vary freely.
At the reflected cutoff every pair contributes one site. An even
pair contributes its multiple of four. An odd pair contributes
its larger site, except for the pair at distance two from the
midpoint, where either choice works.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

def fourPick (n : ℕ) (b : Bool) (y : ℕ) : ℕ :=
  if 4 ∣ y ∨ (b = true ∧ y + 2 = n / 2) then y else n - y

/-- The Boolean selects the smaller member of the exceptional pair. -/
def fourReflected (N n : ℕ) (b : Bool) : Finset ℕ :=
  multiplesInInterval N 4 ∪ (Ioc N (n / 2)).image (fourPick n b)

def FourMaximizers (N n : ℕ) : Prop :=
  (∀ A : Finset ℕ, A ⊆ Icc 1 N ∧ Avoids A n ∧ A.card = intervalMaximumSize N n ↔
    ∃ x y : ℕ, x % 4 = 1 ∧ y % 4 = 3 ∧ x ≤ N ∧ y ≤ N ∧
      A = insert x (insert y (multiplesInInterval N 4))) ∧
  (∀ A : Finset ℕ, A ⊆ Icc 1 (n - N - 1) ∧ Avoids A n ∧
    A.card = intervalMaximumSize (n - N - 1) n ↔ ∃ b : Bool, A = fourReflected N n b)

private theorem four_pick {n N y : ℕ} (b : Bool) (hy : y ∈ Ioc N (n / 2)) :
    N < fourPick n b y ∧ fourPick n b y ≤ n - N - 1 ∧
      min (fourPick n b y) (n - fourPick n b y) = y := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hy
  unfold fourPick
  split <;> omega

private theorem four_reflected_count {n N : ℕ} (hN : 2 * N + 1 ≤ n) (b : Bool) :
    fourReflected N n b ⊆ Icc 1 (n - N - 1) ∧
      (fourReflected N n b).card = n / 2 - N + N / 4 := by
  have hsub := multiplesInInterval_subset N (by decide : 0 < 4)
  have hinj : Set.InjOn (fourPick n b) (Ioc N (n / 2) : Finset ℕ) := by
    intro x hx y hy he
    rw [← (four_pick b hx).2.2, ← (four_pick b hy).2.2, he]
  have hd : Disjoint (multiplesInInterval N 4) ((Ioc N (n / 2)).image (fourPick n b)) := by
    apply disjoint_left.mpr
    intro x hx hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact (four_pick b hy).1.not_ge (mem_Icc.mp (hsub hx)).2
  constructor
  · intro z hz
    rcases mem_union.mp hz with h | h
    · exact Icc_subset_Icc le_rfl (by omega : N ≤ n - N - 1) (hsub h)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      obtain ⟨hl, hu, _⟩ := four_pick b hy
      exact mem_Icc.mpr ⟨by omega, hu⟩
  · rw [fourReflected, card_union_of_disjoint hd, card_image_of_injOn hinj, Nat.card_Ioc,
      multiplesInInterval_card N (by decide : 0 < 4), Nat.add_comm]

theorem four_reflected_distinct {n N : ℕ} (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n)
    (hN : N + 2 < n / 2) : fourReflected N n true ≠ fourReflected N n false := by
  let y := n / 2 - 2
  have hy : y ∈ Ioc N (n / 2) := by unfold y; exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have he : y + 2 = n / 2 := by unfold y; omega
  have hm : y ∈ fourReflected N n true :=
    mem_union.mpr (Or.inr (mem_image.mpr ⟨y, hy, by simp [fourPick, he]⟩))
  intro h
  rw [h] at hm
  rcases mem_union.mp hm with h | h
  · have := (mem_Icc.mp (multiplesInInterval_subset N (by decide : 0 < 4) h)).2
    omega
  · obtain ⟨x, hx, hxy⟩ := mem_image.mp h
    have := mem_Ioc.mp hx
    simp only [fourPick, Bool.false_eq_true, false_and, or_false] at hxy
    split at hxy <;> omega

/-- Two distinct odd terms cost at least n - 2. Every further term
costs at least four, so a hit would need both sides of one pair. -/
private theorem four_reflected_avoids {n N : ℕ} (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n)
    (hn : 100000 ≤ n) (b : Bool) : Avoids (fourReflected N n b) n := by
  let A := fourReflected N n b
  have houter {x : ℕ} (hx : x ∈ A) (hd : ¬ 4 ∣ x) :
      x % 2 = 1 ∧ n / 2 ≤ x + 2 ∧ x = fourPick n b (min x (n - x)) := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact (hd (dvd_mul_right 4 i)).elim
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
      have := (mem_Ioc.mp hy).2
      rw [(four_pick b hy).2.2]
      refine ⟨?_, ?_, rfl⟩ <;> unfold fourPick at hd ⊢ <;>
        split <;> rename_i h <;> simp only [h, ↓reduceIte] at hd <;> omega
  intro B hB hs
  have hb := mem_powerset.mp hB
  obtain ⟨x, hx, hx4⟩ : ∃ x ∈ B, ¬ 4 ∣ x := by
    by_contra! h
    exact h4 (hs ▸ dvd_sum h)
  obtain ⟨hx2, hxL, hxp⟩ := houter (hb hx) hx4
  have hrest := (sum_erase_add _ (fun z => z) hx).trans hs
  obtain ⟨y, hy, hy4⟩ : ∃ y ∈ B.erase x, ¬ 4 ∣ y := by
    by_contra! h
    have hd : 4 ∣ ∑ y ∈ B.erase x, y := dvd_sum h
    omega
  obtain ⟨hyx, hyB⟩ := mem_erase.mp hy
  obtain ⟨hy2, hyL, hyp⟩ := houter (hb hyB) hy4
  have hsum := sum_erase_add _ (fun z => z) hy
  have hne : x + y ≠ n := by
    intro he
    have heq : min x (n - x) = min y (n - y) := by omega
    rw [heq] at hxp
    exact hyx (hyp.trans hxp.symm)
  have hsmall : (∑ z ∈ (B.erase x).erase y, z) = 2 := by omega
  have hdiv : 4 ∣ ∑ z ∈ (B.erase x).erase y, z := by
    apply dvd_sum
    intro z hz
    by_contra h
    have := (houter (hb (mem_erase.mp (mem_erase.mp hz).2).2) h).2.1
    have hle : z ≤ ∑ w ∈ (B.erase x).erase y, w :=
      single_le_sum (f := fun w => w) (fun _ _ => Nat.zero_le _) hz
    omega
  omega

/-- A prefix exception rules out all three pairs of its residue
nearest the midpoint. At most two pairs can be empty. -/
private theorem four_reflected_prefix {n N : ℕ} {A : Finset ℕ}
    (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n) (hl : n ≤ 3 * N) (hu : 20 * N ≤ 9 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n) (hd : FourDense N n (A ∩ Icc 1 N))
    (hs : n / 2 - N + N / 4 ≤ A.card) :
    A ∩ Icc 1 N = multiplesInInterval N 4 ∧ ∀ y ∈ Ioc N (n / 2), y ∈ A ∨ n - y ∈ A := by
  have hn : 100000 ≤ n := by unfold FourDense at hd; omega
  let E := (Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)
  have hp : A.card + E.card ≤ (A ∩ Icc 1 N).card + (n / 2 - N) :=
    outer_pairs (by omega) hA ha
  have hav : Avoids (A ∩ Icc 1 N) n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have hbound := four_upper h2 h4 (by omega) hu inter_subset_right hav hd
  have hsub : A ∩ Icc 1 N ⊆ multiplesInInterval N 4 := by
    intro x hx
    obtain ⟨hxa, hxi⟩ := mem_inter.mp hx
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp hxi
    by_cases hx4 : 4 ∣ x
    · exact mem_image.mpr ⟨x / 4, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hd' := hd.mono inter_subset_left
    have hodd := four_odd h2 h4 (by omega) hu ha hd' hxa hxN hx4
    have hmiss {z : ℕ} (h1 : n / 2 ≤ z + 10) (h2 : z ≤ n / 2 + 10)
        (hz : z % 4 = x % 4) : z ∉ A := by
      intro hzA
      have hout : z ∉ multiplesInInterval N 4 := fun h =>
        (show N < z by omega).not_ge (mem_Icc.mp (multiplesInInterval_subset _ (by decide) h)).2
      exact four_pair (by omega) ha hd' hxa hzA (by omega) hx4 hout (by omega) (by omega)
    let y := if x % 4 = n / 2 % 4 then n / 2 - 8 else n / 2 - 10
    have hy : n / 2 ≤ y + 10 ∧ y + 8 ≤ n / 2 ∧ y % 4 = x % 4 := by
      unfold y
      split <;> omega
    have hempty (z : ℕ) (hz : z = y ∨ z = y + 4 ∨ z = y + 8) : z ∈ E := by
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,
        hmiss (by omega) (by omega) (by omega), hmiss (by omega) (by omega) (by omega)⟩
    have hem : {y, y + 4, y + 8} ⊆ E :=
      insert_subset (hempty _ (by simp)) (insert_subset (hempty _ (by simp))
        (singleton_subset_iff.mpr (hempty _ (by simp))))
    have hc := card_le_card hem
    rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton] at hc
    omega
  have hm := multiplesInInterval_card N (by decide : 0 < 4)
  have := card_le_card hsub
  refine ⟨eq_of_subset_of_card_le hsub (by omega), ?_⟩
  intro y hy
  by_contra! h
  have := card_pos.mpr (show E.Nonempty from ⟨y, mem_filter.mpr ⟨hy, h⟩⟩)
  omega

/-- An odd term at least four below the midpoint prevents both
choices in the pair four places farther up. -/
private theorem four_reflected_shape {n N : ℕ} {A : Finset ℕ}
    (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n) (hl : n ≤ 3 * N) (hu : 20 * N ≤ 9 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n) (hd : FourDense N n (A ∩ Icc 1 N))
    (hs : A.card = n / 2 - N + N / 4) :
    ∃ b : Bool, A = fourReflected N n b := by
  have hn : 100000 ≤ n := by unfold FourDense at hd; omega
  obtain ⟨hp, hc⟩ := four_reflected_prefix h2 h4 hl hu hA ha hd hs.ge
  have hm : multiplesInInterval N 4 ⊆ A := hp ▸ inter_subset_left
  have hnot {x : ℕ} (hx : x % 4 = 2) : x ∉ A := by
    intro hxA
    have hxN := (mem_Icc.mp (hA hxA)).2
    have hout : {x} ⊆ A \ multiplesInInterval N 4 := by
      refine singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hxA, ?_⟩)
      intro h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      omega
    have hd' := hd.mono inter_subset_left
    unfold FourDense at hd'
    refine forbid_deficit_of_multiples (k := 5) (by decide) ha hout ?_ ?_ (by omega) ?_
    all_goals rw [sum_singleton]; omega
  have hodd {y : ℕ} (hy : N < y) (hy2 : y % 2 = 1) (hy4 : y + 4 ≤ n / 2) : y ∉ A := by
    intro hyA
    have hbad {x : ℕ} (hx : x ∈ A) (h : x = y + 4 ∨ x = n - (y + 4)) : False := by
      let z := n - (x + y)
      have hz : z ∈ A := by
        apply hm
        unfold z
        exact mem_image.mpr ⟨(n - (x + y)) / 4, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      apply ha {x, y, z} (mem_powerset.mpr (insert_subset hx
        (insert_subset hyA (singleton_subset_iff.mpr hz))))
      unfold z
      rw [sum_insert (by simp only [mem_insert, mem_singleton]; omega), sum_pair (by omega)]
      omega
    rcases hc (y + 4) (mem_Ioc.mpr ⟨by omega, hy4⟩) with h | h
    · exact hbad h (Or.inl rfl)
    · exact hbad h (Or.inr rfl)
  let b := decide (n / 2 - 2 ∈ A)
  have hc' := (four_reflected_count (N := N) (n := n) (by omega) b).2
  refine ⟨b, (eq_of_subset_of_card_le (union_subset hm ?_) (hs.trans hc'.symm).le).symm⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  have hpair := hc y hy
  obtain ⟨hyN, hyh⟩ := mem_Ioc.mp hy
  unfold fourPick
  split
  · rename_i h
    rcases h with h | ⟨hb, he⟩
    · exact hpair.resolve_right (hnot (by omega))
    · rw [show y = n / 2 - 2 by omega]
      exact of_decide_eq_true hb
  · rename_i h
    by_cases he : y = n / 2
    · rw [show n - y = y by omega, or_self] at hpair
      rwa [show n - y = y by omega]
    apply hpair.resolve_left
    intro hyA
    have hy2 : y % 2 = 1 := by
      by_contra hbad
      exact hnot (by omega) hyA
    by_cases hy4 : y + 4 ≤ n / 2
    · exact hodd hyN hy2 hy4 hyA
    apply h
    right
    refine ⟨?_, by omega⟩
    unfold b
    rw [show n / 2 - 2 = y by omega]
    exact decide_eq_true hyA

/-- The classification applies to any sequence of integer cutoffs
with a limit in the interval controlled by the quarter bound. -/
theorem four_maximizers_of_control {d : ℕ} {s : ℝ} {M : ℕ → ℕ} (hd : 6 ∣ d)
    (hl : 1 / 3 < s) (hu : s < 9 / 20) (hc : FourControl d s)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, d ∣ n → ¬ 4 ∣ n → FourMaximizers (M n) n := by
  have hs : 1 / 4 < s := by linarith
  filter_upwards [four_stability hd hs hu hc hM, four_exact_of_control hd hs hu hc hM,
    eventually_ge_atTop 100000, hM.eventually (lt_mem_nhds hl),
    hM.eventually (gt_mem_nhds hu)] with n hstable hex hn hlo hhi
  intro hdn h4
  have h2 : 2 ∣ n := (by decide : 2 ∣ 6).trans (hd.trans hdn)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  have hL : n ≤ 3 * M n := by exact_mod_cast (show (n : ℝ) ≤ 3 * M n by linarith)
  have hH : 20 * M n ≤ 9 * n := by exact_mod_cast (show 20 * (M n : ℝ) ≤ 9 * n by linarith)
  obtain ⟨hlow, hhigh⟩ := hex hdn h4
  specialize hstable hdn h4
  constructor
  · intro A
    rw [hlow]
    constructor
    · rintro ⟨hA, ha, he⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := fifths_four h2 h4 (by omega) hH hA ha
        (hstable A hA ha (by omega)) he.ge
      exact ⟨x, y, hx, hy, (mem_Icc.mp (hA (by simp))).2, (mem_Icc.mp (hA (by simp))).2, rfl⟩
    · rintro ⟨x, y, hx, hy, hxN, hyN, rfl⟩
      exact fifths_four_witness h2 h4 hx hy hxN hyN
  · intro A
    rw [hhigh]
    constructor
    · rintro ⟨hA, ha, he⟩
      have := outer_pairs (by omega) hA ha
      have hav : Avoids (A ∩ Icc 1 (M n)) n := fun B hB =>
        ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
      exact four_reflected_shape h2 h4 hL hH hA ha
        (hstable _ inter_subset_right hav (by omega)) he
    · rintro ⟨b, rfl⟩
      obtain ⟨hsub, hcard⟩ := four_reflected_count (N := M n) (n := n) (by omega) b
      exact ⟨hsub, four_reflected_avoids h2 h4 hn b, hcard⟩

theorem four_maximizers {M : ℕ → ℕ} {s : ℝ} (hl : 1 / 3 < s) (hu : s < 2 / 5)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 30 ∣ n → ¬ 4 ∣ n → FourMaximizers (M n) n :=
  four_maximizers_of_control (by decide) hl (by linarith) (four_control hl hu) hM

theorem four_maximizers_right {M : ℕ → ℕ} {s : ℝ} (hl : 2 / 5 < s) (hu : s < 5 / 12)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 210 ∣ n → ¬ 4 ∣ n → FourMaximizers (M n) n :=
  four_maximizers_of_control (by decide) (by linarith) (by linarith) (four_control_right hl hu) hM

end Erdos361.Reciprocal
