module

public import Erdos361.UpperBound.General.OrderNineWeights
public import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.ConductorBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted singleton rows for the order-nine conductor -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361

/-- The multiplicities of all labels in a word add to its length. -/
private theorem sum_nine_counts (w : List (ZMod 9)) : ∑ r : ZMod 9, w.count r = w.length := by
  rw [← List.sum_toFinset_count_eq_length w]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ hr
  exact List.count_eq_zero.2 (by simpa using hr)

/-- The cover's multiplicity identity holds for any real-valued weight of a label. -/
private theorem orderNine_weighted_sum {L : Finset (ZMod 9)} {b : ZMod 9}
    {word : Fin 9 → List (ZMod 9)} {weight : Fin 9 → ℕ}
    (hcover : OrderNineSingletonCover L b word weight) (μ : ZMod 9 → ℝ) :
    (∑ i, (weight i : ℝ) * ∑ r : ZMod 9, ((word i).count r : ℝ) * μ r) = 12 * ∑ r ∈ L, μ r := by
  have hmul (r : ZMod 9) : (∑ i, (weight i : ℝ) * ((word i).count r : ℝ)) =
      if r ∈ L then 12 else 0 := by
    have h := hcover.2.1 r
    by_cases hr : r ∈ L <;> simp only [hr, ↓reduceIte] at h ⊢ <;> exact_mod_cast h
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hmul, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp

/-- **Singleton contribution.** With an order-nine singleton cover and the deficit rows for its
nonzero-weight words, the total singleton mass is at most `|L| * s` minus the total word weight
times `1 - w`. -/
theorem orderNineSingletonMass_le {L : Finset (ZMod 9)} {b : ZMod 9}
    {word : Fin 9 → List (ZMod 9)} {weight : Fin 9 → ℕ} {s w : ℝ} (μ : ZMod 9 → ℝ)
    (hcover : OrderNineSingletonCover L b word weight)
    (hrow : ∀ i, 0 < weight i → (∑ r : ZMod 9, ((word i).count r : ℝ) * μ r) ≤
      (word i).length * s - (1 - w)) :
    ∑ r ∈ L, μ r ≤ (L.card : ℝ) * s - ((∑ i, (weight i : ℝ)) / 12) * (1 - w) := by
  have hweighted := Finset.sum_le_sum (s := Finset.univ) fun i _ => by
    by_cases hpos : 0 < weight i
    · exact mul_le_mul_of_nonneg_left (hrow i hpos) (Nat.cast_nonneg (weight i))
    · simp [Nat.eq_zero_of_not_pos hpos]
  have hlen (i : Fin 9) : (∑ r : ZMod 9, ((word i).count r : ℝ)) = (word i).length := by
    exact_mod_cast sum_nine_counts (word i)
  have htotal := orderNine_weighted_sum hcover (fun _ => (1 : ℝ))
  simp only [mul_one, hlen, Finset.sum_const, nsmul_eq_mul] at htotal
  rw [orderNine_weighted_sum hcover μ] at hweighted
  have hfactor (i : Fin 9) : (weight i : ℝ) * ((word i).length * s - (1 - w)) =
      ((weight i : ℝ) * (word i).length) * s - (weight i : ℝ) * (1 - w) := by ring
  simp_rw [hfactor] at hweighted
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, htotal] at hweighted
  nlinarith only [hweighted]

/-- Express a word's slot mass by the multiplicities of its labels. -/
private theorem orderNineWordMass_eq (w : List (ZMod 9)) (μ : ZMod 9 → ℝ) :
    ∑ i : Fin w.length, μ (w.get i) = ∑ r : ZMod 9, (w.count r : ℝ) * μ r := by
  rw [← List.sum_ofFn]
  change (List.ofFn (μ ∘ w.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get, Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro r _ hr
  have hzero := List.count_eq_zero.2 (show r ∉ w by simpa using hr)
  simp [hzero]

/-- The six nonfixed labels other than zero and the target. -/
private def nineOther : Finset (ZMod 9) := {1, 2, 4, 5, 7, 8}

/-- The labels in complementary pairs with both entries present. -/
private def nineFullLabels (b : ZMod 9) (V : Finset (ZMod 9)) : Finset (ZMod 9) :=
  nineOther.filter (fun r => r ∈ V ∧ b - r ∈ V)

/-- The labels in complementary pairs with just one entry present. -/
private def nineSingletonLabels (b : ZMod 9) (V : Finset (ZMod 9)) : Finset (ZMod 9) :=
  nineOther.filter (fun r => r ∈ V ∧ b - r ∉ V)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Count the full pairs and singleton slots and check reflection of the full-pair support. -/
private theorem nineSupportCertificate (b : ZMod 9) (hb : b = 3 ∨ b = 6) :
    ∀ V : Finset (ZMod 9),
      (nineFullLabels b V).card = 2 * ((nineFullLabels b V).card / 2) ∧
      (nineFullLabels b V).card / 2 + (nineSingletonLabels b V).card ≤ 3 ∧
      ∀ r ∈ nineFullLabels b V, b - r ∈ nineFullLabels b V := by
  rcases hb with rfl | rfl <;> decide +kernel

/-- The inactive labels contribute zero and the other six sites split by complementary pairs. -/
private theorem orderNineOtherMass {b : ZMod 9} (hb : b = 3 ∨ b = 6)
    (μ : ZMod 9 → ℝ) (hμ : ∀ r, 0 ≤ μ r) :
    let V := Finset.univ.filter (fun r => 0 < μ r)
    (∑ r : ZMod 9, μ r) = μ 0 + μ b + μ (b + b) +
      (∑ r ∈ nineFullLabels b V, μ r) + ∑ r ∈ nineSingletonLabels b V, μ r := by
  classical
  dsimp only
  let V := Finset.univ.filter (fun r => 0 < μ r)
  let F := nineFullLabels b V
  let L := nineSingletonLabels b V
  have hFDisj : Disjoint F L := by
    rw [Finset.disjoint_left]
    intro r hF hL
    exact (Finset.mem_filter.mp hL).2.2 (Finset.mem_filter.mp hF).2.2
  have hFL : F ∪ L = nineOther ∩ V := by
    ext r
    simp only [F, L, nineFullLabels, nineSingletonLabels, Finset.mem_union, Finset.mem_filter,
      Finset.mem_inter]
    tauto
  have hmass : (∑ r ∈ F, μ r) + (∑ r ∈ L, μ r) = ∑ r ∈ nineOther, μ r := by
    rw [← Finset.sum_union hFDisj, hFL]
    apply Finset.sum_subset Finset.inter_subset_left
    intro r hr hnot
    have hrV : r ∉ V := fun h => hnot (Finset.mem_inter.mpr ⟨hr, h⟩)
    exact le_antisymm (le_of_not_gt fun h => hrV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (hμ r)
  change (∑ r : ZMod 9, μ r) = μ 0 + μ b + μ (b + b) + (∑ r ∈ F, μ r) + ∑ r ∈ L, μ r
  rw [add_assoc (μ 0 + μ b + μ (b + b)), hmass]
  have huniv : (Finset.univ : Finset (ZMod 9)) = insert 0 (insert b (insert (b + b) nineOther)) := by
    rcases hb with rfl | rfl <;> decide +kernel
  rw [huniv]
  rcases hb with rfl | rfl <;> simp (disch := decide) only [Finset.sum_insert] <;> ring

/-- A zero-label tail at order nine bounds the prefix mass by the largest of ten expressions,
with the supplied ceiling checked for every possible pair count. -/
theorem profile_le_of_orderNineConductor {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C B : ℝ} {μ lam : ZMod 9 → ℝ} {b : ZMod 9} (hGrowth : Shared.SumsetGrowth)
    (hP : StandingProfile l S P a) (hL : LabelProfile l S s 9 μ lam) (hs₃ : 1 / 3 ≤ s)
    (hs₂ : s ≤ 1 / 2) (hb : ∀ᶠ n : ℕ in l, (n : ZMod 9) = b) (hb₃ : b = 3 ∨ b = 6)
    (hC : 0 ≤ C) (hCs : C ≤ s) (hCs₁ : s + C < 1) (htail : LabelTail l S 9 0 C)
    (hcheck : ∀ H k : ℕ, H + k ≤ 3 →
      ((k : ℝ) + 1) * s - (orderNineWeightFloor k : ℝ) / 12 +
        max 0 ((H : ℝ) + (orderNineWeightFloor k : ℝ) / 12 - 1 / 2) * max 0 (2 * s - 1 + C) ≤
          9 * B) : P s ≤ B := by
  classical
  let V := Finset.univ.filter (fun r => 0 < μ r)
  let F := nineFullLabels b V
  let L := nineSingletonLabels b V
  let H := F.card / 2
  let w := s - μ 0
  let T := max 0 (2 * s - 1 + C)
  have hs : 0 ≤ s := by linarith
  have hμ := labelMass_nonneg hL
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hzero : μ 0 ≤ s := (labelMass_le_width (by decide) hP hs hL 0).trans
    (max_le hs (by linarith))
  have hw : 0 ≤ w := sub_nonneg.mpr hzero
  have hT : 0 ≤ T := le_max_left _ _
  have hT₁ : T ≤ 1 := max_le zero_le_one (by linarith)
  have hCmax : max 0 (C - s) = 0 := max_eq_left (sub_nonpos.mpr hCs)
  have hdef {k : ℕ} (hk : 1 ≤ k) (word : Fin k → ZMod 9) (hsum : ∑ i, word i = b)
      (hpos : ∀ i, 0 < μ (word i)) : (∑ i, μ (word i)) ≤ w + max 0 ((k : ℝ) * s - 1) := by
    have hcost : LabelCost l S 9 (b - ∑ i, word i) 0 := by
      simpa only [hsum, sub_self] using labelCost_zero (l := l) (S := S) 9
    have h := labelDeficitRow hGrowth hP hL hs (by decide) hb hk word hpos (by norm_num) hcost htail
    simp only [add_zero, hCmax] at h
    dsimp [w]
    linarith
  have hshort {k : ℕ} (word : Fin k → ZMod 9) (hsum : ∑ i, word i = b)
      (hpos : ∀ i, 0 < μ (word i)) : (∑ i, μ (word i)) ≤ (k : ℝ) * s - 1 + C := by
    have ht : LabelTail l S 9 (b - ∑ i, word i) C := by simpa only [hsum, sub_self] using htail
    exact labelTailRow hP hL hs (by decide) hb word hpos hC ht
  have hbzero : μ b = 0 := by
    apply le_antisymm _ (hμ b)
    by_contra! hpos
    have h := hshort (k := 1) (fun _ => b) (by simp) (fun _ => hpos)
    simp at h
    linarith
  have hpair (r t : ZMod 9) (hrt : r + t = b) (hr : 0 < μ r) (ht : 0 < μ t) :
      μ r + μ t ≤ min w T := by
    have hpos : ∀ i : Fin 2, 0 < μ (![r, t] i) := by intro i; fin_cases i <;> assumption
    have hsum : ∑ i : Fin 2, ![r, t] i = b := by simpa [Fin.sum_univ_two] using hrt
    have h₁ := hshort ![r, t] hsum hpos
    have h₂ := hdef (k := 2) (by decide) ![r, t] hsum hpos
    simp [Fin.sum_univ_two] at h₁ h₂
    rw [max_eq_left (by linarith : 2 * s - 1 ≤ 0), add_zero] at h₂
    exact le_min h₂ (h₁.trans (le_max_right _ _))
  have hfixed : μ (b + b) ≤ min w T / 2 := by
    by_cases hpos : 0 < μ (b + b)
    · have hf : (b + b) + (b + b) = b := by rcases hb₃ with rfl | rfl <;> decide
      linarith [hpair (b + b) (b + b) hf hpos hpos]
    · have hmin : 0 ≤ min w T := le_min hw hT
      linarith [le_of_not_gt hpos]
  obtain ⟨hFcard, hslots, hFref⟩ := nineSupportCertificate b hb₃ V
  have hsym : ∑ r ∈ F, μ (b - r) = ∑ r ∈ F, μ r :=
    Finset.sum_nbij' (fun r => b - r) (fun r => b - r) hFref hFref
      (fun _ _ => by abel) (fun _ _ => by abel) (fun _ _ => rfl)
  have hfull : ∑ r ∈ F, μ r ≤ (H : ℝ) * min w T := by
    have hpair' (r : ZMod 9) (hr : r ∈ F) : μ r + μ (b - r) ≤ min w T := by
      obtain ⟨_, hrV, htV⟩ := Finset.mem_filter.mp hr
      exact hpair r (b-r) (by abel) (Finset.mem_filter.mp hrV).2 (Finset.mem_filter.mp htV).2
    have hsum := Finset.sum_le_sum (s := F) hpair'
    rw [Finset.sum_add_distrib, hsym] at hsum
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    have hFc : (F.card : ℝ) = 2 * (H : ℝ) := by exact_mod_cast hFcard
    rw [hFc] at hsum
    linarith
  have hLsub : L ⊆ nineOther := Finset.filter_subset _ _
  have hanti {r t : ZMod 9} (hrt : r + t = b) : ¬ (r ∈ L ∧ t ∈ L) := by
    rintro ⟨hr, ht⟩
    have htV := (Finset.mem_filter.mp ht).2.1
    have hbt : b - r = t := by rw [← hrt]; abel
    exact (Finset.mem_filter.mp hr).2.2 (by rwa [hbt])
  obtain ⟨word, weight, hcover⟩ : ∃ word weight, OrderNineSingletonCover L b word weight := by
    rcases hb₃ with rfl | rfl
    · exact orderNineSingletonCover_three L hLsub (hanti (by decide)) (hanti (by decide)) (hanti (by decide))
    · exact orderNineSingletonCover_six L hLsub (hanti (by decide)) (hanti (by decide)) (hanti (by decide))
  have hrows (i : Fin 9) (hi : 0 < weight i) : (∑ r : ZMod 9, ((word i).count r : ℝ) * μ r) ≤
      (word i).length * s - (1 - w) := by
    obtain ⟨hlen, hsum, hsupport⟩ := hcover.1 i hi
    have hsum' : (∑ j : Fin (word i).length, (word i).get j) = b := by
      rwa [← List.sum_ofFn, List.ofFn_get]
    have h := hdef (by omega) (word i).get hsum' fun j =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hsupport _ (List.get_mem _ _))).2.1).2
    rw [orderNineWordMass_eq] at h
    have hlen' : (3 : ℝ) ≤ (word i).length := by exact_mod_cast hlen
    have hbudget : 0 ≤ (word i).length * s - 1 := by
      linarith only [mul_le_mul_of_nonneg_right hlen' hs, hs₃]
    rw [max_eq_right hbudget] at h
    linarith
  let A := (∑ i, (weight i : ℝ)) / 12
  let A₀ := (orderNineWeightFloor L.card : ℝ) / 12
  have hsingle : ∑ r ∈ L, μ r ≤ (L.card : ℝ) * s - A * (1 - w) :=
    orderNineSingletonMass_le μ hcover hrows
  have hA : A ≤ 1 := by
    have hupper : ∑ i, (weight i : ℝ) ≤ 12 := by exact_mod_cast hcover.2.2.2
    dsimp [A]
    linarith
  have hA₀ : A₀ ≤ A := by
    have hlower : (orderNineWeightFloor L.card : ℝ) ≤ ∑ i, (weight i : ℝ) := by
      exact_mod_cast hcover.2.2.1
    dsimp [A₀, A]
    linarith
  have hmass := orderNineOtherMass hb₃ μ hμ
  change (∑ r : ZMod 9, μ r) = μ 0 + μ b + μ (b + b) + (∑ r ∈ F, μ r) + ∑ r ∈ L, μ r at hmass
  rw [sum_labelMass hP.toIsProfile hL, hbzero] at hmass
  norm_num at hmass
  have hmass' : 9 * P s ≤ ((L.card : ℝ) + 1) * s - A + (A - 1) * w +
      ((H : ℝ) + 1 / 2) * min w T := by
    nlinarith only [hmass, hfixed, hfull, hsingle, show μ 0 = s - w by dsimp [w]; ring]
  have henvelope := hmass'.trans (orderNineConductorEnvelope hA₀ hA hT hT₁ hw)
  have hend := henvelope.trans (hcheck H L.card hslots)
  linarith

/-- **Order-nine ceiling.** On targets divisible by three, an order-nine conductor at height
`537/1820` forces the cutoff `11/26` to have mass at most `37/364`. -/
theorem profile_le_of_original_orderNineConductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hGrowth : Shared.SumsetGrowth) (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n : ℕ in U, 3 ∣ n) (htail : LabelTail U S 9 0 (537 / 1820)) :
    P (11 / 26) ≤ 37 / 364 := by
  obtain ⟨b, hb⟩ := eventually_targetLabel U 9
  have hb₀ : b ≠ 0 := by
    intro hb₀
    subst b
    have h := one_le_of_labelTail_target hP hb htail
    norm_num at h
  have hbcast : (b.cast : ZMod 3) = 0 := by
    obtain ⟨n, hbn, hdn⟩ := (hb.and hdiv).exists
    rw [← hbn, ZMod.cast_natCast (by decide : 3 ∣ 9)]
    exact (ZMod.natCast_eq_zero_iff n 3).mpr hdn
  have hcases : ∀ b : ZMod 9, b ≠ 0 → (b.cast : ZMod 3) = 0 → b = 3 ∨ b = 6 := by
    decide +kernel
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (s := 11 / 26) (by norm_num) 9
  apply profile_le_of_orderNineConductor hGrowth hP hL (by norm_num) (by norm_num) hb
    (hcases b hb₀ hbcast) (by norm_num) (by norm_num) (by norm_num) htail
  intro H k hkH
  have hH : H ≤ 3 := by omega
  have hk : k ≤ 3 := by omega
  interval_cases H <;> interval_cases k <;> first | omega | norm_num [orderNineWeightFloor]

end Erdos361
