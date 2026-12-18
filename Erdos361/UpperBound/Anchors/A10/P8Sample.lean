module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.P8Low.Data
import Erdos361.Certificates.P8Low.OrderNine
import Erdos361.UpperBound.Anchors.A10.P8Packing
import Erdos361.UpperBound.Anchors.A10.PairTail
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two-window cap at the P8 anchor -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.A10

open Erdos361.Certificates
open Erdos361.Certificates.P8Low

private theorem low_sample_arithmetic {a : ℝ} (ha : 1 / 15 ≤ a) (ha' : a ≤ 3 / 35) :
    (2 / 11) * (5 * a - 1 / 7 - a) + (4 / 13) * (2 / 7 - (5 * a - 1 / 7)) ≤ 778 / 15015 := by
  have h := RankHigh.checkList_sound smallSampleData_ok (c := a)
    (by norm_num [NQ.val, NQ.den]; exact ha) (by norm_num [NQ.val, NQ.den]; exact ha')
  norm_num [smallSampleData, RankHigh.Gate.Holds, NQ.val, NQ.den] at h
  exact (by linarith only [h.2.2.2])

private theorem small_order_arithmetic {a : ℝ} (ha : 1 / 15 ≤ a) (ha' : a ≤ 3 / 28) :
    0 ≤ 2 / 7 - a ∧
      (4 / 7 - a - (3 / 7 + 5 * a / 2) / 4) / 7 ≤ 3 / 56 ∧
      (4 / 7 - a - (3 / 7 + 5 * a / 2) / 5) / 9 ≤ 3 / 56 := by
  have h := RankHigh.checkList_sound smallOrdersData_ok (c := a)
    (by norm_num [NQ.val, NQ.den]; exact ha) (by norm_num [NQ.val, NQ.den]; exact ha')
  norm_num [smallOrdersData, RankHigh.Gate.Holds, NQ.val, NQ.den] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2.1], by linarith only [h.2.2]⟩

private theorem targetNine {n : ℕ} (h₃ : 3 ∣ n) (h₉ : ¬ 9 ∣ n) :
    (n : ZMod 9) = 3 ∨ (n : ZMod 9) = 6 := by
  have hmod₃ := Nat.mod_eq_zero_of_dvd h₃
  have hmod₉ : n % 9 ≠ 0 := fun h => h₉ (Nat.dvd_of_mod_eq_zero h)
  have h : n % 9 = 3 ∨ n % 9 = 6 := by omega
  rw [← ZMod.natCast_mod n 9]
  rcases h with h | h
  · exact Or.inl (congrArg (fun m : ℕ => (m : ZMod 9)) h)
  · exact Or.inr (congrArg (fun m : ℕ => (m : ZMod 9)) h)

private theorem companion_cost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {e n k : ℕ} [NeZero e] {b r : ZMod e}
    {C : Finset (ZMod e)} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (ha : 0 ≤ a) (hs : 0 ≤ s) (hL : LabelProfile U S s e μ lam)
    (hb : ∀ᶠ N : ℕ in U, (N : ZMod e) = b) (hbn : (n : ZMod e) = b) (h60 : 60 ∣ n)
    (hH : 0 ≤ H) (hC₀ : 0 ∈ C) (hC : 2 * C.card + 1 = e)
    (htail : ∀ c ∈ C, LabelTail U S e c H)
    (hcase : (e = 7 ∧ k = 4) ∨ (e = 9 ∧ k = 5)) (hr : r ≠ 0) (hrμ : 0 < μ r) :
    1 - H ≤ (k : ℝ) * lam r := by
  classical
  let A : Fin k → Finset (ZMod e) := fun _ => {0, r}
  have hcard (i : Fin k) : 1 + 1 ≤ (A i).card := by
    change 1 + 1 ≤ ({0, r} : Finset (ZMod e)).card
    rw [Finset.card_insert_of_notMem (by simpa using Ne.symm hr), Finset.card_singleton]
  have hrank (d : ℕ) (hd : 1 < d) (hde : d ∣ e) (hdb : (b.cast : ZMod d) ≠ 0) :
      halfSupportRank e d ≤ ∑ i : Fin k, 1 * d / e := by
    have hnot : ¬ d ∣ 60 := by
      intro h
      apply hdb
      rw [← hbn, ZMod.cast_natCast hde n]
      exact (ZMod.natCast_eq_zero_iff n d).mpr (h.trans h60)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hcase
    all_goals
      have hdle := Nat.le_of_dvd (by decide : 0 < _) hde
      interval_cases d <;> first | contradiction |
        norm_num [halfSupportRank, Finset.sum_const, nsmul_eq_mul] at *
  have hcost (i : Fin k) (x : ZMod e) (hx : x ∈ A i) : LabelCost U S e x (lam r) := by
    have hlam := (labelPacking (NeZero.pos e) hP hs hL hrμ).2
    have hx' : x = 0 ∨ x = r := by simpa [A] using hx
    rcases hx' with rfl | rfl
    · refine ⟨fun _ => 0, Eventually.of_forall fun n => ⟨(S n).zero_mem, by simp⟩, ?_⟩
      intro ε hε
      exact Eventually.of_forall fun n => by
        simpa using mul_nonneg (by linarith : 0 ≤ lam r + ε) (Nat.cast_nonneg n)
    · exact labelCost_of_leastScale hP.le_atTop hL hrμ
  have h := one_le_of_halfSupportRankLabelCosts hP b hb C A (fun _ => 1)
    (fun _ => lam r) hC₀ hC (fun _ => by simp [A]) hcard hrank hH htail hcost
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

private theorem two_labelMass_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e n k : ℕ} [NeZero e] {b : ZMod e}
    {C A : Finset (ZMod e)} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (ha : 1 / 15 ≤ a) (ha' : a ≤ 3 / 28)
    (hH' : H = 4 / 7 - 5 * a / 2) (hL : LabelProfile U S (2 / 7) e μ lam)
    (hb : ∀ᶠ N : ℕ in U, (N : ZMod e) = b) (hbn : (n : ZMod e) = b) (h60 : 60 ∣ n)
    (hC₀ : 0 ∈ C) (hC : 2 * C.card + 1 = e) (htail : ∀ c ∈ C, LabelTail U S e c H)
    (hcase : (e = 7 ∧ k = 4) ∨ (e = 9 ∧ k = 5)) (hA₀ : 0 ∈ A) (hA : A.card ≤ 2)
    (hpos : ∀ r ∈ A, r ≠ 0 → 0 < μ r)
    (hmass : (∑ r ∈ A, μ r) = (e : ℝ) * P (2 / 7)) :
    P (2 / 7) ≤ 3 / 56 := by
  classical
  obtain ⟨hshell, hseven, hnine⟩ := small_order_arithmetic ha ha'
  have hzero := labelMass_le_width (NeZero.pos e) hP (by norm_num) hL 0
  rw [max_eq_right hshell] at hzero
  have hH : 0 ≤ H := by linarith
  by_cases heq : A = {0}
  · rw [heq, Finset.sum_singleton] at hmass
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hcase <;> norm_num at hmass <;> linarith
  obtain ⟨r, hr, hr₀⟩ : ∃ r ∈ A, r ≠ 0 := by
    by_contra! h
    apply heq
    ext x
    simp only [Finset.mem_singleton]
    exact ⟨h x, fun hx => hx.symm ▸ hA₀⟩
  have hAeq : A = {0, r} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hA₀
      · exact hr
    · rw [Finset.card_insert_of_notMem (by simpa using Ne.symm hr₀), Finset.card_singleton]
      exact hA
  have hμ := hpos r hr hr₀
  have hpack := (labelPacking (NeZero.pos e) hP (by norm_num) hL hμ).1
  have hcost := companion_cost hP (by linarith) (by norm_num) hL hb hbn
    h60 hH hC₀ hC htail hcase hr₀ hμ
  rw [hAeq, Finset.sum_insert (by simpa using Ne.symm hr₀), Finset.sum_singleton] at hmass
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hcase <;> norm_num at hcost hmass
  · linarith only [hcost, hmass, hzero, hpack, hH', hseven]
  · linarith only [hcost, hmass, hzero, hpack, hH', hnine]

private theorem p8_bound_of_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (ha : 1 / 15 ≤ a) (ha' : a ≤ 3 / 28)
    (hpair : a / 2 < windowMass P a (2 / 7 - a) + windowMass P a (2 / 7)) :
    P (2 / 7) ≤ 3 / 56 := by
  classical
  let s : ℝ := 2 / 7
  let H := 4 / 7 - 5 * a / 2
  let τ := min s (1 - 2 * H)
  have hs : 0 ≤ s := by norm_num [s]
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hH₂ : H + 2 * s ≤ 1 := by dsimp [H, s]; linarith
  have hτa : a ≤ τ := by apply le_min <;> dsimp [H, s] <;> linarith
  have hτs : τ ≤ s := min_le_left _ _
  have hτH : τ ≤ 1 - 2 * H := min_le_right _ _
  obtain ⟨e, b, C, he, hodd, hnot, hb₀, hC₀, hC, hmiss, hb, htail⟩ :=
    exists_fourfoldPairTail hP h60 (by linarith) (u := s - a) (v := s)
      (by dsimp [s]; linarith) (by linarith) (by dsimp [s]; linarith) hpair
  have htail' : ∀ c ∈ C, LabelTail U S e c H := by
    have hh : s - a + s - 3 * a / 2 = H := by dsimp [s, H]; ring
    simpa only [hh] using htail
  obtain ⟨n, hn, hbn⟩ := (h60.and hb).exists
  let _ : NeZero e := ⟨by omega⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs e
  let Q := Finset.univ.filter (fun r : ZMod e => 0 < μ r)
  let A := insert 0 Q
  let F := insert 0 (Q.filter (fun r => lam r < τ))
  have hA₀ : 0 ∈ A := Finset.mem_insert_self _ _
  have hpos (r : ZMod e) (hr : r ∈ A) (hr₀ : r ≠ 0) : 0 < μ r :=
    (Finset.mem_filter.mp ((Finset.mem_insert.mp hr).resolve_left hr₀)).2
  have hFA : F ⊆ A := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hA₀
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hr).1
  have hcost (r : ZMod e) (hr : r ∈ A) :
      ∃ z, 0 ≤ z ∧ z < s ∧ LabelCost U S e r z := by
    by_cases h : r = 0
    · subst r
      exact ⟨0, le_rfl, by norm_num [s], labelCost_zero e⟩
    have hμ := hpos r hr h
    obtain ⟨hpack, hleast⟩ := labelPacking (NeZero.pos e) hP hs hL hμ
    exact ⟨lam r, by linarith, by linarith, labelCost_of_leastScale hP.le_atTop hL hμ⟩
  have hFcost (r : ZMod e) (hr : r ∈ F) :
      ∃ z < τ, LabelCost U S e r z := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨0, by linarith, labelCost_zero e⟩
    have h := Finset.mem_filter.mp hr
    exact ⟨lam r, h.2, labelCost_of_leastScale hP.le_atTop hL (Finset.mem_filter.mp h.1).2⟩
  have h₂miss : b ∉ C + A + A := by
    intro h
    obtain ⟨_, hu, r, hr, rfl⟩ := Finset.mem_add.mp h
    obtain ⟨c, hc, q, hq, rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨z, hz₀, hz, hzc⟩ := hcost q hq
    obtain ⟨w, _, hw, hwc⟩ := hcost r hr
    have hh := labelTail_add_labelCost (add_nonneg hH hz₀)
      (labelTail_add_labelCost hH (htail' c hc) hzc) hwc
    linarith [one_le_of_labelTail_target hP hb hh]
  have hDcard : e ≤ (C + C).card + 2 :=
    halfSupport_double_card hodd hC₀ hC (hbn.symm ▸ hmiss)
  have hFdisjoint : Disjoint F ((C + C).image (fun r => b - r)) := by
    refine Finset.disjoint_left.mpr (fun r hr hmem => ?_)
    obtain ⟨_, hv, heq⟩ := Finset.mem_image.mp hmem
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp hv
    obtain ⟨z, hz, hzc⟩ := hFcost r hr
    have hsum : c + d + r = b := by rw [← heq]; abel
    have hdouble := labelTail_add_labelTail hP.le_atTop hH hH
      (htail' c hc) (htail' d hd)
    have htrip := labelTail_add_labelCost (show 0 ≤ H + H by positivity) hdouble hzc
    rw [hsum] at htrip
    linarith [one_le_of_labelTail_target hP hb htrip]
  have hFcard : F.card ≤ 2 := by
    have hu := Finset.card_le_univ (F ∪ (C + C).image (fun r => b - r))
    rw [Finset.card_union_of_disjoint hFdisjoint, ZMod.card,
      Finset.card_image_of_injective _ (fun x y h => sub_right_inj.mp h)] at hu
    omega
  have hmass : (∑ r ∈ A, μ r) = (e : ℝ) * P s := by
    rw [← sum_labelMass hP.toIsProfile hL]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    apply le_antisymm _ (labelMass_nonneg hL r)
    exact le_of_not_gt (fun h => hr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨by simp, h⟩)))
  have hsupport := halfSupport_twoSlotPacking hodd hn hC₀ hA₀ hC (hbn.symm ▸ h₂miss)
  by_cases he₇ : e = 7
  · subst e
    have hA : A.card ≤ 2 := by omega
    exact two_labelMass_le hP ha ha' rfl hL hb hbn hn hC₀ hC htail'
      (Or.inl ⟨rfl, rfl⟩) hA₀ hA hpos hmass
  by_cases he₉ : e = 9
  · subst e
    have hb₉ := targetNine ((by decide : 3 ∣ 60).trans hn)
      (fun h => hb₀ (hbn ▸ (ZMod.natCast_eq_zero_iff n 9).mpr h))
    have hb' : b = 3 ∨ b = 6 := by simpa only [hbn] using hb₉
    have hA : A.card ≤ 2 := by
      by_contra! h
      have hcard : 1 < (A.erase 0).card := by
        rw [Finset.card_erase_of_mem hA₀]
        omega
      obtain ⟨r, hr, t, ht, hne⟩ := Finset.one_lt_card.mp hcard
      obtain ⟨hr₀, hrA⟩ := Finset.mem_erase.mp hr
      obtain ⟨ht₀, htA⟩ := Finset.mem_erase.mp ht
      exact h₂miss (orderNine_mem_add_add hb' hC₀ (by omega) hA₀ hmiss hrA htA hr₀ ht₀ hne)
    exact two_labelMass_le hP ha ha' rfl hL hb hbn hn hC₀ hC htail'
      (Or.inr ⟨rfl, rfl⟩) hA₀ hA hpos hmass
  have he₁₁ : 11 ≤ e := by obtain ⟨k, hk⟩ := hodd; omega
  have hAcard : 13 * A.card ≤ 4 * e := by
    rcases hsupport with h | h
    · obtain ⟨j, hj⟩ := hodd
      omega
    · omega
  have hmU (r : ZMod e) : μ r ≤ s - a := by
    have h := labelMass_le_width (NeZero.pos e) hP hs hL r
    exact (max_eq_right (by dsimp [s]; linarith : 0 ≤ s - a)) ▸ h
  have hmL (r : ZMod e) (hr : r ∈ A) (hrF : r ∉ F) : μ r ≤ s - τ := by
    have hr₀ : r ≠ 0 := fun h => hrF (h ▸ Finset.mem_insert_self _ _)
    have hμ := hpos r hr hr₀
    have h₁ := (labelPacking (NeZero.pos e) hP hs hL hμ).1
    have h₂ : τ ≤ lam r := le_of_not_gt (fun h => hrF (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp hr).resolve_left hr₀, h⟩)))
    linarith
  have hfiltered : A.filter (· ∈ F) = F := by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hr => ⟨hFA hr, hr⟩⟩
  have hsum : (e : ℝ) * P s ≤ A.card * (s - τ) + F.card * (τ - a) := by
    rw [← hmass]
    calc
      _ ≤ ∑ r ∈ A, ((s - τ) + if r ∈ F then τ - a else 0) := by
        apply Finset.sum_le_sum
        intro r hr
        by_cases hrF : r ∈ F
        · rw [ite_eq_left hrF]
          linarith [hmU r]
        · rw [ite_eq_right hrF, add_zero]
          exact hmL r hr hrF
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
          hfiltered, Finset.sum_const, nsmul_eq_mul]
  have hA_R : (A.card : ℝ) ≤ 4 / 13 * e := by
    have h : (13 : ℝ) * A.card ≤ 4 * e := by exact_mod_cast hAcard
    linarith
  have hF_R : (F.card : ℝ) ≤ 2 / 11 * e := by
    have h1 : (11 : ℝ) ≤ e := by exact_mod_cast he₁₁
    have h2 : (F.card : ℝ) ≤ 2 := by exact_mod_cast hFcard
    linarith
  have hcap : P s ≤ 4 / 13 * (s - τ) + 2 / 11 * (τ - a) := by
    have hA' := mul_le_mul_of_nonneg_right hA_R (sub_nonneg.mpr hτs)
    have hF' := mul_le_mul_of_nonneg_right hF_R (sub_nonneg.mpr hτa)
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos e))
    calc
      _ ≤ _ := hsum
      _ ≤ _ := add_le_add hA' hF'
      _ = _ := by ring
  rcases le_total (3 / 35 : ℝ) a with ha₁ | ha₁
  · have hτ : τ = s := min_eq_left (by dsimp [s, H]; linarith)
    rw [hτ] at hcap
    dsimp [s] at hcap
    linarith
  · have hτ : τ = 1 - 2 * H := min_eq_right (by dsimp [s, H]; linarith)
    rw [hτ] at hcap
    dsimp [s, H] at hcap
    linarith only [hcap, low_sample_arithmetic ha ha₁]

/-- On the P8 mesh, an excess at the cutoff limits the mass in the last two windows
to half a least period. -/
theorem p8_sample_cap {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile l S P a)
    (hS : ∀ᶠ n in l, 60 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 1 / 15 ≤ a) (ha' : a ≤ 3 / 28) (hexcess : 3 / 56 < P (2 / 7)) :
    windowMass P a (2 / 7 - a) + windowMass P a (2 / 7) ≤ a / 2 := by
  by_contra! h
  let U := Ultrafilter.of l
  have hu : (U : Filter ℕ) ≤ l := Ultrafilter.of_le l
  have hP' : StandingProfile U S P a :=
    ⟨⟨hu.trans hP.le_atTop, fun t => (hP.tendsto t).mono_left hu⟩,
      hu hP.omits, hP.scale.mono_left hu⟩
  exact hexcess.not_ge (p8_bound_of_tail hP' (hu (hS.mono fun _ h => h.1)) ha ha' h)

end Erdos361.A10
