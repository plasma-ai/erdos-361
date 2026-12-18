module

public import Erdos361.UpperBound.General.RankProfilePacking
public import Erdos361.Certificates.Ranks.Sound
public import Erdos361.UpperBound.Rows.Row17.Reverse
import Erdos361.UpperBound.Anchors.A10.PairTail
import Erdos361.UpperBound.General.LabelRows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical packing and rank costs from the Row 17 half-word tails -/

@[expose] public section

open Filter
open scoped BigOperators Pointwise

namespace Erdos361.Row17

/-- A short reversed excessive pair supplies an odd saturated support whose labels
are filled above eleven twenty-fourths. -/
theorem shortReversePair_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n) (ha : 0 < a)
    (hpair : ShortReversePair P a s) :
    ∃ (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)), 7 ≤ e ∧ Odd e ∧ ¬ e ∣ 60 ∧
      b ≠ 0 ∧ 0 ∈ C ∧ 2 * C.card + 1 = e ∧ b ∉ C + C ∧
      (∀ᶠ n : ℕ in U, (n : ZMod e) = b) ∧ ∀ c ∈ C, LabelTail U S e c (11 / 24) := by
  obtain ⟨u, v, hu, huv, _, hbudget, htail, hex⟩ := hpair
  obtain ⟨e, b, C, he, hodd, hno, hb₀, hC₀, hcard, hmiss, hb, hfill⟩ :=
    A10.exists_fourfoldPairTail hP h60 ha hu huv hbudget hex
  refine ⟨e, b, C, he, hodd, hno, hb₀, hC₀, hcard, hmiss, hb, fun c hc ε hε => ?_⟩
  filter_upwards [hfill c hc ε hε] with n hn
  intro z hz hsz
  have hle : u + v - 3 * a / 2 + ε ≤ 11 / 24 + ε := by linarith only [htail]
  exact hn z hz ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)).trans hsz)

private theorem exists_sortedLabels {e : ℕ} [NeZero e] (μ lam : ZMod e → ℝ) :
    ∃ (m : ℕ) (r : ℕ → ZMod e),
      (∀ j ∈ Finset.Icc 1 m, r j ≠ 0 ∧ 0 < μ (r j)) ∧
      Set.InjOn r (Finset.Icc 1 m) ∧
      (∀ q, q ≠ 0 → 0 < μ q → ∃ j ∈ Finset.Icc 1 m, r j = q) ∧
      ∀ j ∈ Finset.Icc 1 m, ∀ j' ∈ Finset.Icc 1 m, j ≤ j' → lam (r j) ≤ lam (r j') := by
  classical
  let A := (Finset.univ : Finset (ZMod e)).filter fun q => q ≠ 0 ∧ 0 < μ q
  let R : ZMod e → ZMod e → Prop := fun x y => lam x ≤ lam y
  let _ : IsTrans (ZMod e) R := ⟨fun _ _ _ => le_trans⟩
  let _ : Std.Total R := ⟨fun x y => le_total (lam x) (lam y)⟩
  let L := A.toList.insertionSort R
  let r := fun j : ℕ => (L[j - 1]?).getD 0
  have hL : L.Perm A.toList := List.perm_insertionSort R A.toList
  have hnodup := hL.nodup_iff.mpr A.nodup_toList
  have hsorted : L.Pairwise R := List.pairwise_insertionSort R A.toList
  have hidx (j : ℕ) (hj : j ∈ Finset.Icc 1 L.length) : j - 1 < L.length :=
    (Nat.sub_lt (Finset.mem_Icc.mp hj).1 (by decide : 0 < 1)).trans_le (Finset.mem_Icc.mp hj).2
  have hget (j : ℕ) (hj : j ∈ Finset.Icc 1 L.length) : r j = L[j - 1]'(hidx j hj) := by
    change (L[j - 1]?).getD 0 = _
    simp only [List.getElem?_eq_getElem (hidx j hj), Option.getD_some]
  refine ⟨L.length, r, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hget j hj]
    have hjA := Finset.mem_toList.mp (hL.mem_iff.mp (List.getElem_mem (hidx j hj)))
    exact (Finset.mem_filter.mp hjA).2
  · intro j hj j' hj' heq
    rw [hget j hj, hget j' hj'] at heq
    have hi : (⟨j - 1, hidx j hj⟩ : Fin L.length) = ⟨j' - 1, hidx j' hj'⟩ :=
      List.nodup_iff_injective_getElem.mp hnodup heq
    have hn := congrArg Fin.val hi
    have hjp := (Finset.mem_Icc.mp hj).1
    have hjp' := (Finset.mem_Icc.mp hj').1
    change j - 1 = j' - 1 at hn
    omega
  · intro q hq hm
    have hqL : q ∈ L := hL.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hq, hm⟩))
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqL
    have hj : i + 1 ∈ Finset.Icc 1 L.length := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact ⟨i+1, hj, by rw [hget _ hj]; simp⟩
  · intro j hj j' hj' hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · rw [hget j hj, hget j' hj']
      have hij : j - 1 < j' - 1 := by have := (Finset.mem_Icc.mp hj).1; omega
      exact List.pairwise_iff_getElem.mp hsorted (j - 1) (j' - 1) (hidx j hj) (hidx j' hj') hij

/-- Positive-mass labels through a cutoff below the complementary budget avoid the
reflection of the saturated support. Including zero leaves at most `(e-1)/2`
nonzero labels. -/
private theorem supportSize_le_of_halfTails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e m : ℕ} [NeZero e]
    {b : ZMod e} {C : Finset (ZMod e)} {μ lam : ZMod e → ℝ} {r : ℕ → ZMod e}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam)
    (hs : 0 ≤ s) (hs₁ : s < 13 / 24) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (11 / 24))
    (hpos : ∀ j ∈ Finset.Icc 1 m, r j ≠ 0 ∧ 0 < μ (r j))
    (hinj : Set.InjOn r (Finset.Icc 1 m)) : m ≤ (e - 1) / 2 := by
  classical
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  let T := insert (0 : ZMod e) ((Finset.Icc 1 m).image r)
  let V := T.image fun q => b - q
  have hV : V.card = m + 1 := by
    have hzero : 0 ∉ (Finset.Icc 1 m).image r := by
      rintro hz
      obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp hz
      exact (hpos j hj).1 hjz
    have hrefl : Set.InjOn (fun q : ZMod e => b - q) ↑T := fun x _ y _ hxy =>
      sub_right_inj.mp hxy
    rw [show V = T.image (fun q => b - q) from rfl, Finset.card_image_of_injOn hrefl]
    simp [T, Finset.card_insert_of_notMem hzero, Finset.card_image_of_injOn hinj, Nat.card_Icc]
  have hdisj : Disjoint V C := by
    rw [Finset.disjoint_left]
    intro x hxV hxC
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hxV
    rcases Finset.mem_insert.mp hq with rfl | hq
    · have hbC : b ∈ C := by simpa only [sub_zero] using hxC
      exact hmiss (by simpa only [add_zero] using Finset.add_mem_add hbC hC₀)
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      have hp := hpos j hj
      have hlim := (labelPacking he hP hs hL hp.2).1
      have hcost := labelCost_of_leastScale hP.le_atTop hL hp.2
      have hfilled : LabelTail U S e b (11 / 24 + lam (r j)) := by
        simpa only [sub_add_cancel] using
          labelTail_add_labelCost (by norm_num : (0 : ℝ) ≤ 11 / 24) (htail _ hxC) hcost
      linarith only [one_le_of_labelTail_target hP hb hfilled, hlim, hs₁, hp.2]
  have ht := Finset.card_le_univ (V ∪ C)
  rw [Finset.card_union_of_disjoint hdisj, hV, ZMod.card] at ht
  omega

/-- A half-word tail at the Row 17 height gives the aggregate packing and the
repeat and pair cost rows for the rank certificate. -/
theorem exists_rankCosts_of_halfTails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (ha : 0 ≤ a) (he : 0 < e) (hs : 0 ≤ s) (hs₁ : s ≤ 2 / 5)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = e) (hmiss : b ∉ C + C)
    (htail : ∀ c ∈ C, LabelTail U S e c (11 / 24)) :
    ∃ (m : ℕ) (z : ℕ → ℝ), m ≤ (e - 1) / 2 ∧
      Certificates.Ranks.RankCosts 60 e m (13 / 24) z ∧
      (e : ℝ) * P s ≤ ((m : ℝ) + 1) * s - ∑ j ∈ Finset.Icc 1 m, z j := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  obtain ⟨m, r, hpos, hinj, hcover, hsort⟩ := exists_sortedLabels μ lam
  have hm := supportSize_le_of_halfTails hP hL hs (by linarith only [hs₁]) hb
    hC₀ hcard hmiss htail hpos hinj
  let z := fun j => if j ∈ Finset.Icc 1 m then lam (r j) else 0
  have hz (j : ℕ) (hj : j ∈ Finset.Icc 1 m) : z j = lam (r j) := ite_eq_left hj
  have hclass (d : ℕ) (hde : d ∣ e) (hd : (b.cast : ZMod d) ≠ 0) : ¬ d ∣ 60 := by
    intro hd60
    obtain ⟨n, hn, hbn⟩ := (h60.and hb).exists
    apply hd
    rw [← hbn, ZMod.cast_natCast hde, (ZMod.natCast_eq_zero_iff n d).mpr (hd60.trans hn)]
  have hthreshold (d : ℕ) : Certificates.Ranks.threshold e d = halfSupportRank e d := by
    rw [Certificates.Ranks.threshold_eq, halfSupportRank]
  have hproj (d j : ℕ) : Certificates.Ranks.projection e d j = j * d / e := by
    unfold Certificates.Ranks.projection
    rfl
  have hword {k : ℕ} (j : Fin k → ℕ) (hj : ∀ i, j i ∈ Finset.Icc 1 m)
      (hrank : ∀ d, d ∣ e → ¬ d ∣ 60 →
        halfSupportRank e d ≤ ∑ i, j i * d / e) : (13 / 24 : ℝ) ≤ ∑ i, z (j i) := by
    have hbudget := one_sub_tail_le_rankLabelScales hP hL hs hb C hC₀ hcard
      (by norm_num : (0 : ℝ) ≤ 11 / 24) htail r hpos hinj hsort j hj
      (fun d _ hde hd => hrank d hde (hclass d hde hd))
    rw [Finset.sum_congr rfl (fun i _ => hz (j i) (hj i))]
    linarith only [hbudget]
  refine ⟨m, z, hm, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    by_cases hj : j ∈ Finset.Icc 1 m
    · rw [hz j hj]
      exact ha.trans (labelPacking he hP hs hL (hpos j hj).2).2
    · simp only [z, ite_eq_right hj, le_rfl]
  · intro j hj₀ hj₁ k _ hpass
    have hj := Finset.mem_Icc.mpr ⟨hj₀, hj₁⟩
    have h := hword (fun _ : Fin k => j) (fun _ => hj) (fun d hd hd60 => by
      simpa only [hthreshold, hproj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id] using hpass d hd hd60)
    simpa [nsmul_eq_mul] using h
  · intro j k hj₀ hj₁ hk₀ hk₁ hpass
    have hj := Finset.mem_Icc.mpr ⟨hj₀, hj₁⟩
    have hk := Finset.mem_Icc.mpr ⟨hk₀, hk₁⟩
    have hmem : ∀ i : Fin 2, ![j, k] i ∈ Finset.Icc 1 m := by
      intro i
      fin_cases i <;> assumption
    have h := hword ![j, k] hmem (fun d hd hd60 => by
      simpa [Fin.sum_univ_two, hthreshold, hproj] using hpass d hd hd60)
    simpa [Fin.sum_univ_two] using h
  · have hpack := profileLabelMass_le_packing hP hL hs ha hs r hpos hinj hcover
    have hsize : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
    rw [sub_zero, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsize] at hpack
    rw [Finset.sum_congr rfl (fun j hj => hz j hj)]
    linarith only [hpack]

end Erdos361.Row17
