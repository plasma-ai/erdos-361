module

public import Erdos361.Exact.BandHighMiddleChain
import Erdos361.Exact.Prefix
import Erdos361.Exact.RestrictedSum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Empty complementary pairs near the midpoint of the order-six plateau

Three reflected upper terms and a prefix of small terms fill an interval
around the midpoint. The first two surplus counts require separate tests
at the endpoint of this interval.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A low sum and three upper terms forbid the complementary term. -/
private theorem fifth_high_exclude {n V B W e m y : ℕ} {A S T : Finset ℕ}
    (hn : n = 6 * V) (hb : 1 ≤ B) (hw : B ≤ W) (hwidth : W + 20 * B ≤ V)
    (ha : Avoids A n) (hS : S ⊆ A) (hs : S ⊆ Finset.Icc 1 B)
    (hT : T ⊆ A) (ht : T ⊆ Finset.Ioc W (V + B))
    (he : e ≤ B) (hm : V + m = e + T.card + W)
    (hz : (∑ x ∈ S, x) ≤ 5 * B) (hlo : 3 * V - 8 * B ≤ y)
    (hhi : y ≤ 3 * V + 2 * B) (hy : y + 3 * e + 3 ≤ 3 * V + 3 * m + ∑ x ∈ S, x) :
    n - y ∉ A := by
  let f (x : ℕ) := V + B + 1 - x
  have hinj : (T : Set ℕ).InjOn f := by
    intro x hx y hy hxy
    have hx' := Finset.mem_Ioc.mp (ht hx)
    have hy' := Finset.mem_Ioc.mp (ht hy)
    unfold f at hxy
    omega
  have hsub : T.image f ⊆ Finset.Icc 1 (V + B - W) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_Ioc.mp (ht hw)
    unfold f
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let s := 3 * (V + B + 1) + (∑ x ∈ S, x) - y
  have hc := Finset.card_image_of_injOn hinj
  have htcard := Finset.card_le_card ht
  rw [Nat.card_Ioc] at htcard
  have hl : 3 * (V + B - W - (T.image f).card) + 3 * (3 + 1) / 2 ≤ s := by
    unfold s
    omega
  have hu : s ≤ V + B - W := by unfold s; omega
  obtain ⟨R, hR, hcard, hsum⟩ := exists_restricted_sum hsub (by decide : 2 ≤ 3)
    (by omega) hl (fun _ _ _ => by omega)
  obtain ⟨U, hU, rfl⟩ := Finset.subset_image_iff.mp hR
  have hinjU : (U : Set ℕ).InjOn f := hinj.mono hU
  rw [Finset.card_image_of_injOn hinjU] at hcard
  rw [Finset.sum_image hinjU] at hsum
  have heq : (∑ x ∈ U, x) + (∑ x ∈ U, f x) = 3 * (V + B + 1) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, (V + B + 1) := Finset.sum_congr rfl fun x hx => by
        have := Finset.mem_Ioc.mp (ht (hU hx))
        unfold f
        omega
      _ = 3 * (V + B + 1) := by rw [Finset.sum_const, smul_eq_mul, hcard]
  have hd : Disjoint S U := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have := Finset.mem_Ioc.mp (ht (hU hy))
    have := Finset.mem_Icc.mp (hs hx)
    omega
  have hdis : n - y ∉ S ∪ U := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · have := Finset.mem_Icc.mp (hs h)
      omega
    · have := Finset.mem_Ioc.mp (ht (hU h))
      omega
  intro h
  apply ha (insert (n - y) (S ∪ U)) (Finset.mem_powerset.mpr
    (Finset.insert_subset h (Finset.union_subset hS (hU.trans hT))))
  rw [Finset.sum_insert hdis, Finset.sum_union hd]
  unfold s at hsum
  omega

/-- A low prefix reaches three times the number of low terms minus three. -/
private theorem fifth_high_prefix {B : ℕ} {E : Finset ℕ} (hE : E ⊆ Finset.Icc 1 B) :
    ∃ S ⊆ E, 3 * E.card ≤ (∑ x ∈ S, x) + 3 ∧ E.card ≤ (∑ x ∈ S, x) ∧
      (∑ x ∈ S, x) ≤ 5 * B := by
  have he := Finset.card_le_card hE
  rw [Nat.card_Icc] at he
  by_cases h : E.card = 0
  · exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  by_cases h1 : E.card = 1
  · obtain ⟨S, hs, hlo, hhi⟩ := exists_prefix_sum hE (L := 0) (z := 0) (by decide) (by omega)
    exact ⟨S, hs, by omega, by omega, by omega⟩
  have htri : 6 * E.card ≤ E.card * (E.card + 1) + 6 := by
    rcases le_or_gt 3 E.card with hl | hl
    · nlinarith
    · rw [show E.card = 2 by omega]
  have hz : 3 * E.card - 4 < (E.card - 1 + 1) * (E.card - 1 + 2) / 2 := by
    rw [show E.card - 1 + 1 = E.card by omega, show E.card - 1 + 2 = E.card + 1 by omega]
    omega
  obtain ⟨S, hs, hlo, hhi⟩ := exists_prefix_sum hE hz (by omega)
  exact ⟨S, hs, by omega, by omega, by omega⟩

/-- If the triple sums just reach the midpoint, the low sum also
prevents two distinct sites immediately below it from both being chosen. -/
private theorem fifth_high_two {n h B : ℕ} {A S : Finset ℕ}
    (hn : n = 2 * h) (hw : 10 * B ≤ h) (ha : Avoids A n)
    (hS : S ⊆ A) (hs : S ⊆ Finset.Icc 1 B)
    (hlo : 3 ≤ ∑ x ∈ S, x) (hhi : (∑ x ∈ S, x) ≤ 5 * B)
    (hmiss : ∀ y ∈ Finset.Icc (h - 8 * B) h, n - y ∉ A) :
    2 ≤ ((Finset.Icc (h - 8 * B) h).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let p := ∑ x ∈ S, x
  have hp : 3 ≤ p ∧ p ≤ 5 * B := ⟨hlo, hhi⟩
  have hmid : h ∉ A := by
    have := hmiss h (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rwa [show n - h = h by omega] at this
  obtain ⟨y, hy, hyh, hym⟩ : ∃ y, h - 8 * B ≤ y ∧ y < h ∧ y ∉ A := by
    by_cases hy : h - 1 ∈ A
    · refine ⟨h - (p - 1), by omega, by omega, fun hz => ?_⟩
      have hdis (x : ℕ) (hx : B < x) : x ∉ S := fun hh =>
        hx.not_ge (Finset.mem_Icc.mp (hs hh)).2
      apply ha (insert (h - 1) (insert (h - (p - 1)) S))
        (Finset.mem_powerset.mpr (Finset.insert_subset hy (Finset.insert_subset hz hS)))
      rw [Finset.sum_insert (by
          rw [Finset.mem_insert]
          exact not_or.mpr ⟨by omega, hdis _ (by omega)⟩),
        Finset.sum_insert (hdis _ (by omega))]
      change h - 1 + (h - (p - 1) + p) = n
      omega
    · exact ⟨h - 1, by omega, by omega, hy⟩
  let F := (Finset.Icc (h - 8 * B) h).filter (fun y => y ∉ A ∧ n - y ∉ A)
  have hf (x : ℕ) (hx : h - 8 * B ≤ x) (hxh : x ≤ h) (hxa : x ∉ A) : x ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx, hxh⟩, hxa,
      hmiss _ (Finset.mem_Icc.mpr ⟨hx, hxh⟩)⟩
  have hsub : {y, h} ⊆ F :=
    Finset.insert_subset (hf _ hy hyh.le hym)
      (Finset.singleton_subset_iff.mpr (hf _ (by omega) le_rfl hmid))
  simpa [hyh.ne] using Finset.card_le_card hsub

/-- A single surplus term forces an empty pair by advancing from h - 3x,
where x is the largest low term. -/
private theorem fifth_high_one {n h B : ℕ} {A E : Finset ℕ}
    (hn : n = 2 * h) (hw : 10 * B ≤ h) (ha : Avoids A n)
    (hE : E ⊆ A) (he : E ⊆ Finset.Icc 1 B) (hpos : 0 < E.card)
    (hmiss : ∀ y, h - 8 * B ≤ y → y + 3 * E.card ≤ h → n - y ∉ A) :
    1 ≤ ((Finset.Icc (h - 8 * B) h).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  let x := E.max' (Finset.card_pos.mp hpos)
  have hx : x ∈ E := Finset.max'_mem _ _
  have hxI := Finset.mem_Icc.mp (he hx)
  have hsub : E ⊆ Finset.Icc 1 x := fun y hy =>
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (he hy)).1, Finset.le_max' _ y hy⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  by_cases hy : h - 3 * x ∈ A
  · obtain ⟨y, hlo, hhi, hy, hy'⟩ := band_high_single_chain (l := 2)
      ha hn (hE hx) hy hxI.1 (by omega) (by omega)
    exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hy, hy'⟩⟩
  · exact Finset.card_pos.mpr ⟨h - 3 * x, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hy, hmiss _ (by omega) (by omega)⟩⟩

/-- The low terms and the terms above W cost at most V - W sites
plus empty complementary pairs within 8B of the midpoint. -/
theorem fifth_plateau_high_top {n V B W : ℕ} {A E T : Finset ℕ}
    (hn : n = 6 * V) (hb : 1 ≤ B) (hw : B ≤ W) (hwidth : W + 20 * B ≤ V)
    (ha : Avoids A n) (hE : E ⊆ A) (he : E ⊆ Finset.Icc 1 B)
    (hT : T ⊆ A) (ht : T ⊆ Finset.Ioc W (V + B)) :
    E.card + T.card ≤ V - W +
      ((Finset.Icc (n / 2 - 8 * B) (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card := by
  have hecard : E.card ≤ B := by simpa [Nat.card_Icc] using Finset.card_le_card he
  have htcard := Finset.card_le_card ht
  rw [Nat.card_Ioc] at htcard
  by_cases h : E.card + T.card ≤ V - W
  · omega
  let m := E.card + T.card - (V - W)
  have hm : V + m = E.card + T.card + W := by unfold m; omega
  have hmpos : 1 ≤ m := by omega
  have hmle : m ≤ 2 * B := by omega
  let F := (Finset.Icc (n / 2 - 8 * B) (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)
  suffices m ≤ F.card by change _ ≤ V - W + F.card; omega
  obtain ⟨S, hs, hsum, hsize, htop⟩ := fifth_high_prefix he
  have hmiss {y : ℕ} := fifth_high_exclude (y := y) hn hb hw hwidth ha
    (hs.trans hE) (hs.trans he)
    hT ht hecard hm htop
  by_cases hreach : 3 * E.card + 2 ≤ 2 * m + ∑ x ∈ S, x
  · have hsub : Finset.Ioc (n / 2 - m) (n / 2) ⊆ F := by
      intro y hy
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, ?_, ?_⟩
      · have := hmiss (y := n - y) (by omega) (by omega) (by omega)
        rwa [Nat.sub_sub_self (show y ≤ n by omega)] at this
      · exact hmiss (by omega) (by omega) (by omega)
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ioc] at hc
    omega
  rcases eq_or_ne m 1 with hm1 | hm1
  · rw [hm1]
    apply fifth_high_one (h := n / 2) (by omega) (by omega) ha hE he (by omega)
    intro y hlo hhi
    have hempty := fifth_high_exclude (y := y) hn hb hw hwidth ha (Finset.empty_subset A)
      (Finset.empty_subset _) hT ht hecard hm
    simp only [Finset.sum_empty] at hempty
    exact hempty (by omega) (by omega) (by omega) (by omega)
  have hm2 : m = 2 := by omega
  rw [hm2]
  apply fifth_high_two (h := n / 2) (by omega) (by omega) ha (hs.trans hE)
    (hs.trans he) (by omega) htop
  intro y hy
  have := Finset.mem_Icc.mp hy
  exact hmiss (by omega) (by omega) (by omega)

end Erdos361.Reciprocal
