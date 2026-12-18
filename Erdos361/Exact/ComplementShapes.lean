module

public import Erdos361.Exact.CoreProfile
public import Erdos361.Reciprocal.Lower
import Erdos361.Exact.CriticalLimitBound
import Erdos361.Exact.RigidLev
import Erdos361.Exact.RigidPositive
import Erdos361.Exact.RigidTwo
import Erdos361.Exact.RigidZero
import Mathlib.Tactic.Linarith

/-!
# Prefix models at the complementary reciprocal cutoff

The reflected pairs permit the prefix to be as small as the multiples
of k + 1. At that threshold rigidity still gives one of three models.
The finite bounds allow one extra site for rounding.
-/

@[expose] public section

open Filter Topology
open scoped Classical

namespace Erdos361.Reciprocal

/-- The models include the endpoint n / k. -/
inductive ComplementPrefix (k K n : ℕ) (A : Finset ℕ) : Prop where
  | interval
      (h : K * ((Finset.Ioc (n / (k + 1)) (n / k) \ A).card + 1) ≤ n)
  | multiples
      (h : K * ((multiplesInInterval (n / k) (k + 1) \ A).card + 1) ≤ n)
  | mixed (hcop : Nat.Coprime n (k + 2))
      (h : K * ((multiplesInInterval (n / k) (k + 2) \ A).card + 1) ≤ n)
      (hnear : K * ((((Finset.Ioc (n / (k + 1)) (n / k)).filter
        fun x => k + 2 ∣ x + n) \ A).card + 1) ≤ n)

/-- The width of the interval model differs from the threshold by at most one. -/
private theorem complement_width {k n N : ℕ} (hn : k * N = n) :
    N - n / (k + 1) ≤ N / (k + 1) + 1 := by
  suffices N < n / (k + 1) + N / (k + 1) + 2 by have := Nat.zero_le (N / (k + 1)); omega
  apply Nat.lt_of_mul_lt_mul_left (a := k + 1)
  linarith only [Nat.lt_mul_div_succ n (Nat.succ_pos k),
    Nat.lt_mul_div_succ N (Nat.succ_pos k), hn]

/-- The two progressions fit into the same width. -/
private theorem complement_mixed_size {k n N : ℕ} (hk : 0 < k) (hn : k * N = n) :
    (multiplesInInterval N (k + 2) ∪
      ((Finset.Ioc (n / (k + 1)) N).filter fun x => k + 2 ∣ x + n)).card ≤
      N - n / (k + 1) := by
  let Q := (Finset.Ioc (n / (k + 1)) N).filter fun x => k + 2 ∣ x + n
  have hd : 0 < k + 2 := Nat.succ_pos _
  have hQ : Q.card ≤ (Finset.Ioc (n / (k + 1)) ((N + n) / (k + 2))).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x + n) / (k + 2))
    · intro x hx
      obtain ⟨hx, hdiv⟩ := Finset.mem_filter.mp hx
      obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hx
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right (Nat.add_le_add_right hr _)⟩
      apply Nat.lt_of_mul_lt_mul_left (a := k + 2)
      rw [Nat.mul_div_cancel' hdiv]
      linarith only [hl, Nat.mul_div_le n (k + 1)]
    · intro x hx y hy he
      have hd := (Finset.mem_filter.mp hx).2
      have hd' := (Finset.mem_filter.mp hy).2
      dsimp at he
      have h := congrArg ((k + 2) * ·) he
      rw [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hd'] at h
      exact Nat.add_right_cancel h
  rw [Nat.card_Ioc] at hQ
  apply (Finset.card_union_le _ _).trans
  rw [multiplesInInterval_card N hd]
  have hu : n / (k + 1) ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ hk
    linarith only [Nat.mul_div_le n (k + 1), hn, Nat.zero_le (n / (k + 1))]
  have htop : n / (k + 1) ≤ (N + n) / (k + 2) := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    linarith only [hu, Nat.mul_div_le n (k + 1)]
  have hsum : N / (k + 2) + (N + n) / (k + 2) ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [Nat.mul_div_le N (k + 2), Nat.mul_div_le (N + n) (k + 2), hn]
  change N / (k + 2) + Q.card ≤ _
  omega

/-- The missing terms are bounded by the core loss, the number of
outsiders in the monoid and one more term for rounding. -/
private theorem complement_holes {U : Ultrafilter ℕ} {A B C D : ℕ → Finset ℕ} {k : ℕ}
    (K : ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hsize : ∀ᶠ n in (U : Filter ℕ), n / k / (k + 1) ≤ (A n).card)
    (hcard : ∀ᶠ n in (U : Filter ℕ), (D n).card ≤ n / k / (k + 1) + 1)
    (hsub : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ B n ⊆ C n)
    (hloss : Tendsto (fun n => (((A n).card : ℝ) - (B n).card) / n) U (𝓝 0))
    (hout : Tendsto (fun n => ((C n \ D n).card : ℝ) / n) U (𝓝 0)) :
    ∀ᶠ n in (U : Filter ℕ), K * ((D n \ A n).card + 1) ≤ n := by
  let F (n : ℕ) := (A n).card - (B n).card + (C n \ D n).card
  have hF : Tendsto (fun n => (F n : ℝ) / n) U (𝓝 0) := by
    have h := hloss.add hout
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [hsub] with n hs
    unfold F
    rw [Nat.cast_add, Nat.cast_sub (Finset.card_le_card hs.1), add_div]
  filter_upwards [hsize, hcard, hsub, eventual_linear_bound (k := 1) (by decide) hU hF K (K * 2)]
    with n hs hc hb hbound
  rw [Nat.div_one, ← Nat.mul_add] at hbound
  have h₁ := Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl (D n)) hb.1)
  have h₂ := Finset.card_le_card (Finset.sdiff_subset_sdiff hb.2 (Finset.Subset.refl (D n)))
  have hcount : (D n \ B n).card + (B n).card = (B n \ D n).card + (D n).card := by
    rw [Finset.card_sdiff_add_card, Finset.card_sdiff_add_card, Finset.union_comm]
  unfold F at hbound
  exact (Nat.mul_le_mul_left K (by omega)).trans hbound

private theorem complement_cutoff_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => ((n / k : ℕ) : ℝ) / n) atTop (𝓝 (1 / (k : ℝ))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : Tendsto (fun n : ℕ => (⌊(1 / (k : ℝ)) * n⌋₊ : ℝ) / n) atTop
      (𝓝 (1 / (k : ℝ))) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (by positivity)))
  simpa only [div_mul_eq_mul_div, one_mul, Nat.floor_div_eq_div] using h

/-- In the interval model, the outsiders are exactly the monoid
prefix through n / (k + 1). -/
private theorem complement_interval_outside {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {k : ℕ} (hk : 0 < k) (hP : StandingProfile U S P a)
    (hlow : P (1 / ((k : ℝ) + 1)) = 0) :
    Tendsto (fun n => ((((Finset.Icc 1 (n / k)).filter (· ∈ S n)) \
      (Finset.Ioc (n / (k + 1)) (n / k))).card : ℝ) / n) U (𝓝 0) := by
  have h := hP.tendsto (1 / ((k : ℝ) + 1))
  rw [hlow] at h
  have ht : Tendsto (fun n => (semigroupPrefixCard (S n) (n / (k + 1)) : ℝ) / n) U (𝓝 0) := by
    simpa only [prefixDensity, div_mul_eq_mul_div, one_mul, ← Nat.cast_add_one,
      Nat.floor_div_eq_div] using h
  apply ht.congr'
  filter_upwards with n
  have he : ((Finset.Icc 1 (n / k)).filter (· ∈ S n)) \ Finset.Ioc (n / (k + 1)) (n / k) =
      (Finset.Icc 1 (n / (k + 1))).filter (· ∈ S n) := by
    have hu : n / (k + 1) ≤ n / k := Nat.div_le_div_left (Nat.le_succ k) hk
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    grind
  rw [he]
  rfl

private theorem complement_prefix_limit {U : Ultrafilter ℕ} {A : ℕ → Finset ℕ} {k : ℕ}
    (hk : 3 ≤ k) (K : ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hgood : ∀ᶠ n in (U : Filter ℕ), k < leastNondivisor n ∧ A n ⊆ Finset.Icc 1 (n / k) ∧
      Avoids (A n) n ∧ n / k / (k + 1) ≤ (A n).card) :
    ∀ᶠ n in (U : Filter ℕ), ComplementPrefix k K n (A n) := by
  have hk0 : 0 < k := by omega
  have hk2 : 2 ≤ k := by omega
  have hM := (complement_cutoff_limit hk0).mono_left hU
  have hf := (complement_cutoff_limit (Nat.mul_pos hk0 (Nat.succ_pos k))).mono_left hU
  rw [Nat.cast_mul, Nat.cast_add_one] at hf
  have hsets : ∀ᶠ n in (U : Filter ℕ), n / k ≤ n ∧ A n ⊆ Finset.Icc 1 (n / k) ∧
      Avoids (A n) n :=
    hgood.mono fun n hn => ⟨Nat.div_le_self n _, hn.2.1, hn.2.2.1⟩
  have hsize := hgood.mono fun _ hg => hg.2.2.2
  have hmass : ∀ᶠ n in (U : Filter ℕ),
      ((n / (k * (k + 1)) : ℕ) : ℝ) / n ≤ ((A n).card : ℝ) / n := by
    filter_upwards [hsize] with n hs
    rw [← Nat.div_div_eq_div_mul]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (Nat.cast_nonneg n)
  obtain ⟨S, B, P, a, hP, ha, hm, hx, hB, hloss⟩ :=
    exists_core_profile hU hsets hM (by positivity) hf hmass
  let C (n : ℕ) := (Finset.Icc 1 (n / k)).filter (· ∈ S n)
  have hsub : ∀ᶠ n in (U : Filter ℕ), B n ⊆ A n ∧ B n ⊆ C n := by
    filter_upwards [hgood, hB] with n hg hb
    exact ⟨hb.1, fun x hx => Finset.mem_filter.mpr ⟨hg.2.1 (hb.1 hx), hb.2 x hx⟩⟩
  have hdiv : ∀ᶠ n : ℕ in U, ∀ j : ℕ, 0 < j → j ≤ k → j ∣ n :=
    hgood.mono fun _ h _ hj hjk => dvd_of_lt_leastNondivisor hj (hjk.trans_lt h.1)
  have hN := hdiv.mono fun n hd => Nat.mul_div_cancel' (hd k hk0 le_rfl)
  rcases ha.eq_or_lt with he | hp
  · subst a
    have hmul (hout : Tendsto (fun n => ((C n \ multiplesInInterval (n / k) (k + 1)).card : ℝ) / n)
        U (𝓝 0)) : ∀ᶠ n in (U : Filter ℕ), ComplementPrefix k K n (A n) := by
      have hc : ∀ᶠ n in (U : Filter ℕ),
          (multiplesInInterval (n / k) (k + 1)).card ≤ n / k / (k + 1) + 1 := by
        filter_upwards with n
        rw [multiplesInInterval_card _ (Nat.succ_pos _)]
        exact Nat.le_succ _
      exact (complement_holes K hU hsize hc hsub hloss hout).mono fun _ h =>
        ComplementPrefix.multiples h
    by_cases hgcd : ∀ᶠ n in U, (C n).gcd id = k + 1
    · apply hmul
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [hgcd] with n hg
      have hsub : C n ⊆ multiplesInInterval (n / k) (k + 1) := by
        intro x hx
        have hd : k + 1 ∣ x := hg ▸ Finset.gcd_dvd (f := id) hx
        obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
        exact Finset.mem_image.mpr ⟨x / (k + 1), Finset.mem_Icc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hx1 hd) (Nat.succ_pos k), Nat.div_le_div_right hxN⟩,
          Nat.mul_div_cancel' hd⟩
      simp [Finset.sdiff_eq_empty_iff_subset.mpr hsub]
    have hne := Ultrafilter.eventually_not.mpr hgcd
    have hlim : Tendsto (fun n => ((C n).card : ℝ) / n) U (𝓝 (P (1 / (k : ℝ)))) :=
      Shared.profileAlongCutoffs U S P hP.toIsProfile _ _ hM
    obtain ⟨_, hgcd, _⟩ := rigid_lev (S := S) hU hk2 hm hlim (by
      filter_upwards [hdiv, hP.omits, hne] with n hd hn hg
      exact ⟨hd, hn, Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.mp hx).2, hg⟩)
    have hS := (hgood.mono fun _ h => h.1).and hx
    have htwo := zero_rigidity hk2 hP hS hm
    rcases rigid_two hk2 hP hm hS htwo hgcd with hout | ⟨_, hcop, hout⟩
    · exact hmul hout
    have hh := complement_holes K hU hsize (hN.mono fun n hn =>
      (complement_mixed_size hk0 hn).trans (complement_width hn)) hsub hloss hout
    filter_upwards [hh, hcop] with n hh hc
    refine ComplementPrefix.mixed hc ?_ ?_
    · exact le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Finset.card_le_card
        (Finset.sdiff_subset_sdiff Finset.subset_union_left (Finset.Subset.refl _))))) hh
    · exact le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Finset.card_le_card
        (Finset.sdiff_subset_sdiff Finset.subset_union_right (Finset.Subset.refl _))))) hh
  · have hlow := rigid_positive hP hk2 hdiv hp hm
    have hc : ∀ᶠ n in (U : Filter ℕ),
        (Finset.Ioc (n / (k + 1)) (n / k)).card ≤ n / k / (k + 1) + 1 := by
      filter_upwards [hN] with n hn
      rw [Nat.card_Ioc]
      exact complement_width hn
    exact (complement_holes K hU hsize hc hsub hloss
      (complement_interval_outside hk0 hP hlow)).mono fun _ h => ComplementPrefix.interval h

/-- For any fixed margin, a competitive prefix eventually meets the
bounds for at least one of the three limiting models. -/
theorem complement_shapes {k : ℕ} (hk : 3 ≤ k) (K : ℕ) :
    ∀ᶠ n in atTop, k < leastNondivisor n → ∀ A ⊆ Finset.Icc 1 (n / k), Avoids A n →
      n / k / (k + 1) ≤ A.card → ComplementPrefix k K n A := by
  classical
  by_contra hfail
  rw [not_eventually] at hfail
  let G : Set ℕ := {n | k < leastNondivisor n ∧ ∃ A ⊆ Finset.Icc 1 (n / k), Avoids A n ∧
    n / k / (k + 1) ≤ A.card ∧ ¬ ComplementPrefix k K n A}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    apply hfail.mono
    intro n h
    push Not at h
    exact h
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hG : ∀ᶠ n in (U : Filter ℕ), n ∈ G :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self G)
  choose! A hA hav hs hbad using fun n (h : n ∈ G) => h.2
  have hgood := hG.mono fun n h => And.intro h.1
    (And.intro (hA n h) (And.intro (hav n h) (hs n h)))
  obtain ⟨n, hn, h⟩ := (hG.and (complement_prefix_limit hk K hU hgood)).exists
  exact hbad n hn h

end Erdos361.Reciprocal
