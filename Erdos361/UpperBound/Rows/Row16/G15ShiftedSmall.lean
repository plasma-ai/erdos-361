module

public import Erdos361.UpperBound.General.RankProfilePacking
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small saturated orders under the shifted half-pair ceiling -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row16

private theorem shifted_sorted_support {e : ℕ} [NeZero e] (μ lam : ZMod e → ℝ) :
    ∃ (ν : ℕ) (r : ℕ → ZMod e),
      (∀ j ∈ Finset.Icc 1 ν, r j ≠ 0 ∧ 0 < μ (r j)) ∧
      Set.InjOn r (Finset.Icc 1 ν) ∧
      (∀ q, q ≠ 0 → 0 < μ q → ∃ j ∈ Finset.Icc 1 ν, r j = q) ∧
      ∀ j ∈ Finset.Icc 1 ν, ∀ k ∈ Finset.Icc 1 ν, j ≤ k → lam (r j) ≤ lam (r k) := by
  classical
  let Q := Finset.univ.filter fun q : ZMod e => q ≠ 0 ∧ 0 < μ q
  let E := (Q.equivFinOfCardEq rfl).symm
  let σ := Tuple.sort (fun i : Fin Q.card => lam (E i).1)
  let R (i : Fin Q.card) := (E (σ i)).1
  let r (j : ℕ) := if h : j - 1 < Q.card then R ⟨j - 1, h⟩ else 0
  have hinj : Function.Injective R := Subtype.val_injective.comp (E.injective.comp σ.injective)
  have hsort : Monotone (fun i : Fin Q.card => lam (R i)) :=
    Tuple.monotone_sort (fun i : Fin Q.card => lam (E i).1)
  have hidx (j : ℕ) (hj : j ∈ Finset.Icc 1 Q.card) : j - 1 < Q.card := by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj
    omega
  have heq (j : ℕ) (hj : j ∈ Finset.Icc 1 Q.card) : r j = R ⟨j - 1, hidx j hj⟩ := by
    simp [r, hidx j hj]
  refine ⟨Q.card, r, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [heq j hj]
    exact (Finset.mem_filter.mp (E (σ ⟨j - 1, hidx j hj⟩)).2).2
  · intro j hj k hk h
    rw [heq j hj, heq k hk] at h
    have hh := congrArg Fin.val (hinj h)
    have hj₀ := (Finset.mem_Icc.mp hj).1
    have hk₀ := (Finset.mem_Icc.mp hk).1
    change j - 1 = k - 1 at hh
    omega
  · intro q hq hm
    have hmem : q ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, hm⟩
    obtain ⟨i, hi⟩ := (σ.trans E).surjective (⟨q, hmem⟩ : Q)
    have hi' := i.isLt
    have hI : i.val + 1 ∈ Finset.Icc 1 Q.card := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨i.val + 1, hI, ?_⟩
    rw [heq _ hI]
    have hv : (⟨i.val + 1 - 1, hidx _ hI⟩ : Fin Q.card) = i := by ext; simp
    rw [hv]
    exact congrArg Subtype.val hi
  · intro j hj k hk h
    rw [heq j hj, heq k hk]
    exact hsort (Nat.sub_le_sub_right h 1)

private theorem shifted_small_target_divisor {U : Ultrafilter ℕ} {e d : ℕ} {b : ZMod e}
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (he : e = 7 ∨ e = 9 ∨ e = 13) (hd : 1 < d) (hdvd : d ∣ e) (hneq : (b.cast : ZMod d) ≠ 0) :
    d = e := by
  rcases he with rfl | rfl | rfl
  · rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd with rfl | rfl
    · omega
    · rfl
  · have hdhi := Nat.le_of_dvd (by decide : 0 < 9) hdvd
    have h : d = 3 ∨ d = 9 := by
      interval_cases d <;> norm_num at hdvd <;> norm_num
    rcases h with rfl | rfl
    · obtain ⟨n, hn₆₀, hn⟩ := (h60.and hb).exists
      have hn₃ : 3 ∣ n := (by decide : 3 ∣ 60).trans hn₆₀
      exact (hneq (by rw [← hn, ZMod.cast_natCast hdvd, (ZMod.natCast_eq_zero_iff _ _).mpr hn₃])).elim
    · rfl
  · rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hdvd with rfl | rfl
    · omega
    · rfl

private theorem shifted_label_cost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam) (he : 0 < e)
    (hs : 0 ≤ s) {r : ZMod e} (hr : r = 0 ∨ 0 < μ r) : LabelCost U S e r s := by
  have hcost : ∃ p ≤ s, LabelCost U S e r p := by
    rcases hr with rfl | hr
    · exact ⟨0, hs, labelCost_zero e⟩
    · have h := (labelPacking he hP hs hL hr).1
      exact ⟨lam r, by linarith only [h, hr], labelCost_of_leastScale hP.le_atTop hL hr⟩
  obtain ⟨p, hp, m, hm, hlim⟩ := hcost
  exact ⟨m, hm, fun ε hε => (hlim ε hε).mono fun n hn => hn.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hp]) (Nat.cast_nonneg n))⟩

private theorem shifted_small_rank_envelope {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (he : e = 7 ∨ e = 9 ∨ e = 13) (hs : 0 ≤ s) (ha : a ≤ s) (hC : 0 ≤ C) (hCs : C + s < 1)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T) (hcard : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c C) :
    ∃ ν : ℕ, ν < (e + 1) / 2 ∧
      (e : ℝ) * P s ≤ s - a + ∑ j ∈ Finset.Icc 1 (unpairedRankCount ν ((e + 1) / 2)),
        (s - max a ((1 - C) / (if j = 1 then (((e + 1) / 2 : ℕ) : ℝ) else if j = 2 && e = 13 then 4 else 3))) +
        ((ν - unpairedRankCount ν ((e + 1) / 2) : ℕ) : ℝ) * (s - max a ((1 - C) / 2)) := by
  classical
  have he₀ : 0 < e := by omega
  let _ : NeZero e := ⟨he₀.ne'⟩
  let Q := (e + 1) / 2
  have hdiv {d : ℕ} (hd : 1 < d) (hdvd : d ∣ e) (hneq : (b.cast : ZMod d) ≠ 0) : d = e :=
    shifted_small_target_divisor h60 hb he hd hdvd hneq
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  obtain ⟨ν, r, hpos, hinj, hcover, hsort⟩ := shifted_sorted_support μ lam
  have hν : ν < Q := by
    by_contra! h
    let A := insert (0 : ZMod e) ((Finset.Icc 1 ν).image r)
    have hA₀ : 0 ∈ A := Finset.mem_insert_self _ _
    have hcardA : Q + 1 ≤ A.card := by
      have hn : 0 ∉ (Finset.Icc 1 ν).image r := by
        intro hm
        obtain ⟨j, hj, hz⟩ := Finset.mem_image.mp hm
        exact (hpos j hj).1 hz
      change _ ≤ (insert 0 ((Finset.Icc 1 ν).image r)).card
      rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injOn hinj, Nat.card_Icc]
      omega
    have hcost (q : ZMod e) (hq : q ∈ A) : LabelCost U S e q s := by
      apply shifted_label_cost hP hL he₀ hs
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Or.inl rfl
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
        exact Or.inr (hpos j hj).2
    have hh := one_le_of_halfSupportRankLabelCosts (k := 1) hP b hb T (fun _ => A)
      (fun _ => Q) (fun _ => s) hT₀ hcard (fun _ => hA₀) (fun _ => hcardA) (by
        intro d hd hdvd hdb
        have hde := hdiv hd hdvd hdb
        subst d
        simp [halfSupportRank, Q, Nat.mul_div_cancel _ he₀]) hC htail (fun _ => hcost)
    simp only [Fin.sum_univ_one] at hh
    linarith only [hh, hCs]
  let arity (j : ℕ) : ℕ := if j = 1 then Q else if j = 2 && e = 13 then 4 else 3
  have h := profileLabelMass_le_rankEnvelope hP hL hs le_rfl ha hb T hT₀ hcard hC htail r
    hpos hinj hcover hsort (show ν + 1 ≤ Q by omega) arity (by
      intro j hj _ d hd hdvd hdb
      have hde := hdiv hd hdvd hdb
      subst d
      rw [Nat.mul_div_cancel _ he₀]
      simp only [halfSupportRank]
      have hj₀ := (Finset.mem_Icc.mp hj).1
      have hj₁ := (Finset.mem_Icc.mp hj).2
      have hJ : j ≤ 3 := by
        unfold unpairedRankCount at hj₁
        dsimp [Q] at hν hj₁
        omega
      interval_cases j <;> rcases he with rfl | rfl | rfl <;> norm_num [arity, Q]) (by
      intro j hj k hk hsum d hd hdvd hdb
      have hde := hdiv hd hdvd hdb
      subst d
      simpa [halfSupportRank, Nat.mul_div_cancel _ he₀, Q] using hsum.ge)
  refine ⟨ν, hν, h.trans_eq ?_⟩
  simp [arity, Q, apply_ite (fun k : ℕ => (k : ℝ))]


private theorem shifted_small_rank_comparison {s a : ℝ} {e ν : ℕ}
    (hs₀ : 256 / 825 ≤ s) (ha₀ : 3 / 100 ≤ a) (ha₁ : a ≤ 17 / 200)
    (he : e = 7 ∨ e = 9 ∨ e = 13) (hν : ν < (e + 1) / 2) :
    s - a + ∑ j ∈ Finset.Icc 1 (unpairedRankCount ν ((e + 1) / 2)),
      (s - max a ((2 * s - 4 * a / 5) / (if j = 1 then (((e + 1) / 2 : ℕ) : ℝ) else if j = 2 && e = 13 then 4 else 3))) +
      ((ν - unpairedRankCount ν ((e + 1) / 2) : ℕ) : ℝ) *
        (s - max a ((2 * s - 4 * a / 5) / 2)) ≤ (e : ℝ) * ((2 * s - 1 / 6) / 7) := by
  have h₂ : a ≤ (2 * s - 4 * a / 5) / 2 := by linarith only [hs₀, ha₁]
  have h₃ : a ≤ (2 * s - 4 * a / 5) / 3 := by linarith only [hs₀, ha₁]
  have h₄ : a ≤ (2 * s - 4 * a / 5) / 4 := by linarith only [hs₀, ha₁]
  have h₅ : a ≤ (2 * s - 4 * a / 5) / 5 := by linarith only [hs₀, ha₁]
  have hI₀ : Finset.Icc (1 : ℕ) 0 = ∅ := by decide +kernel
  have hI₁ : Finset.Icc (1 : ℕ) 1 = {1} := by decide +kernel
  have hI₂ : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide +kernel
  have hI₃ : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide +kernel
  rcases he with rfl | rfl | rfl <;> norm_num at hν <;> interval_cases ν <;>
    norm_num [unpairedRankCount, hI₀, hI₁, hI₂, hI₃, max_eq_right h₂, max_eq_right h₃,
      max_eq_right h₄, max_eq_right h₅] <;>
      linarith only [hs₀, ha₀, ha₁, le_max_right a ((2 * s - 4 * a / 5) / 7)]

/-- The shifted half-pair ceiling excludes saturated orders seven, nine and thirteen
throughout the upper-cutoff rectangle, using the true minimum for packing. -/
theorem g15_shifted_small_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (he : e = 7 ∨ e = 9 ∨ e = 13) (hs₀ : 256 / 825 ≤ s) (hs₁ : s ≤ 19 / 60)
    (ha₀ : 3 / 100 ≤ a) (ha₁ : a ≤ 17 / 200)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hT₀ : 0 ∈ T) (hcard : 2 * T.card + 1 = e)
    (htail : ∀ c ∈ T, LabelTail U S e c (1 - 2 * s + 4 * a / 5)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  have he₀ : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  obtain ⟨ν, hν, h⟩ := shifted_small_rank_envelope hP h60 he
    (by linarith only [hs₀]) (by linarith only [hs₀, ha₁]) (by linarith only [hs₁, ha₀])
    (by linarith only [hs₀, ha₁]) hb hT₀ hcard htail
  rw [show 1 - (1 - 2 * s + 4 * a / 5) = 2 * s - 4 * a / 5 by ring] at h
  exact le_of_mul_le_mul_left (h.trans (shifted_small_rank_comparison hs₀ ha₀ ha₁ he hν)) he₀

end Erdos361.Row16
