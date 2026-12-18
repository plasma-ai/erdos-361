module

public import Erdos361.Certificates.A15Powers.BoostSix
public import Erdos361.UpperBound.Anchors.A15.PureSixQuotient
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Actual quotients and physical tails of a strengthened sixfold violation -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row20

open Shared A15 Certificates Certificates.A15Powers

private theorem boostRankCheck : ∀ (e : Fin 60) (r : Fin 11),
    0 < e.val → ¬ e.val ∣ 420 → 7 * e.val < 40 * r.val →
    (if e.val % 2 = 0 then 6 * r.val ≤ e.val + 2 else 6 * r.val ≤ e.val + 3) →
    boostRanks.contains (e.val, r.val) = true := by decide +kernel

/-- The rounded half-word ranks on multiples of `420` give the finite rank list. -/
theorem boost_six_rank_cases {e r : ℕ} (he : 0 < e) (hclass : ¬ e ∣ 420)
    (hstrict : 7 * e < 40 * r) (hodd : Odd e → 6 * r ≤ e + 3)
    (heven : Even e → 6 * r ≤ e + 2) : (e, r) ∈ boostRanks := by
  have hcap : 6 * r ≤ e + 3 := by
    rcases Nat.even_or_odd e with he' | ho'
    · exact (heven he').trans (by omega)
    · exact hodd ho'
  have hes : e < 60 := by omega
  have hrs : r < 11 := by omega
  apply List.contains_iff_mem.mp
  refine boostRankCheck ⟨e, hes⟩ ⟨r, hrs⟩ he hclass hstrict ?_
  change (if e % 2 = 0 then 6 * r ≤ e + 2 else 6 * r ≤ e + 3)
  split
  · rename_i h
    exact heven (even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h))
  · exact hcap

/-- The actual sixth-power quotient at a strengthened gate violation. -/
def ActualBoostSixfold (S : AddSubmonoid ℕ) (n x e T : ℕ) : Prop :=
  let R := rowResidues S x T
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  let W := sumFinset (fun _ : Fin 6 => Q)
  0 < e ∧ e ∣ x ∧ (n : ZMod e) ∉ W ∧ Aperiodic W ∧
    (∀ r : ZMod x, r ∈ sumFinset (fun _ : Fin 6 => R) ↔ (r.cast : ZMod e) ∈ W) ∧
    (e, Q.card) ∈ boostRanks

/-- A finite `7/40` violation has an actual quotient in the rank list. -/
theorem finite_boostSixfold_quotient {S : AddSubmonoid ℕ} {n x T : ℕ}
    (hn : n ∉ S) (hclass : 420 ∣ n) (hx : x ∈ S) (hx₀ : 0 < x)
    (hbudget : 6 * T + 1 ≤ n + x) (hstrict : 7 * x < 40 * (rowResidues S x T).card) :
    ∃ e, ActualBoostSixfold S n x e T := by
  obtain ⟨e, he₀, he, hmiss, haper, hpre, hD, hodd, heven, hsize⟩ :=
    sixfold_quotient_data hn hclass hx hx₀ hbudget
  let R := rowResidues S x T
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  have hstrict' : (7 * e) * x < (40 * Q.card) * x := calc
    (7 * e) * x = (7 * x) * e := by ring
    _ < (40 * R.card) * e := Nat.mul_lt_mul_of_pos_right hstrict he₀
    _ = 40 * (R.card * e) := by ring
    _ ≤ 40 * (Q.card * x) := Nat.mul_le_mul_left _ hsize
    _ = (40 * Q.card) * x := by ring
  exact ⟨e, he₀, he, hmiss, haper, hpre,
    boost_six_rank_cases he₀ hD (Nat.lt_of_mul_lt_mul_right hstrict') hodd heven⟩

private theorem boostOrder_le : boostRanks.all (fun p => decide (p.1 ≤ 57)) = true := by
  decide +kernel

/-- A limiting violation fixes the actual order, target and input support. -/
theorem exists_boostSixfold_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x : ℕ → ℕ} {a t : ℝ} (hP : StandingProfile U S P a) (hx : IsActualPeriod U S x a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < x n) (ht : 0 ≤ t) (hbudget : 6 * t ≤ 1 + a)
    (hstrict : (7 / 40 : ℝ) * a < windowMass P a t) :
    ∃ (e : ℕ) (T : ℕ → ℕ) (b : ZMod e) (Q : Finset (ZMod e)),
      0 < e ∧ (e, Q.card) ∈ boostRanks ∧ (0 : ZMod e) ∈ Q ∧
      b ∉ sumFinset (fun _ : Fin 6 => Q) ∧ Aperiodic (sumFinset (fun _ : Fin 6 => Q)) ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n)
        U (𝓝 (windowMass P a t)) ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < x n ∧ e ∣ x n ∧
        (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q := by
  obtain ⟨T, hlim, hmass, hbud, hstrict'⟩ :=
    trim_strict_sixfold (p := 7) (q := 40) hP hx ht hbudget (by norm_num; linarith)
  let good (n e : ℕ) := ActualBoostSixfold (S n) n (x n) e (T n)
  have hev : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hclass, hP.omits, hx.mem, hbud, hstrict'] with n hc hn hxmem hb hm
    exact finite_boostSixfold_quotient hn hc.1 hxmem hc.2 hb hm
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have hgood : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hev] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hstop : ∀ᶠ n in U, eₙ n ≤ 57 := hgood.mono fun _ h => by
    obtain ⟨_, _, _, _, _, hr⟩ := h
    exact of_decide_eq_true (List.all_eq_true.mp boostOrder_le _ hr)
  obtain ⟨e, _, hconst⟩ := boundedEventuallyConst U eₙ 57 hstop
  have hfixed : ∀ᶠ n in U, good n e := by
    filter_upwards [hconst, hgood] with n hn hg
    simpa only [hn] using hg
  have he : 0 < e := hfixed.exists.choose_spec.1
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e))
  obtain ⟨n, hQn, hbn, hact⟩ := (hQ.and (hb.and hfixed)).exists
  obtain ⟨_, _, hmm, haper, _, hr⟩ := hact
  let Qn := (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e)
  have hr' : (e, Qn.card) ∈ boostRanks := hr
  have hm' : (n : ZMod e) ∉ sumFinset (fun _ : Fin 6 => Qn) := hmm
  have ha' : Aperiodic (sumFinset (fun _ : Fin 6 => Qn)) := haper
  change Qn = Q at hQn
  rw [hQn, hbn] at hm'
  rw [hQn] at ha' hr'
  have hQ₀ : (0 : ZMod e) ∈ Q := hQn ▸
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  refine ⟨e, T, b, Q, he, hr', hQ₀, hm', ha', hlim, hmass, ?_⟩
  filter_upwards [hb, hclass, hfixed, hQ] with n hbn hcl hact hQn
  exact ⟨hbn, hcl.2, hact.2.1, hQn⟩

/-- The fixed boost sample cap supplies the exact tail heights of the stronger
sixfold certificate, also when sample pairs require no shortening. -/
theorem boost_six_profile_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z : ℝ} {e b : ℕ} {Q : Finset (ZMod e)}
    (he : 0 < e) (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q)
    (hrank : (e, Q.card) ∈ boostRanks) (hviol : (7 / 40 : ℝ) * a < z)
    (ht : t ≤ 333 / 2000) (ha₀ : 267 / 10000 ≤ a) (ha₁ : a ≤ 27 / 1000)
    {h : ℕ} (hh : 2 ≤ h) {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin h => Q)) :
    ProfileTail U S (1 : ZMod e) r (height (boostGate e b Q.card) h).val := by
  let g := boostGate e b Q.card
  let k := Nat.div h 2
  let p : ℝ := g.pair.val
  let cap : ℝ := 333 / 2000
  have hp := boostPair_eq (b := b) hrank
  have hp₁ : 1 ≤ p := by
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hp.2.1
  have hp₂ : p ≤ 2 := by
    simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hp.2.2
  have hpair := congrArg (Rat.cast : ℚ → ℝ) hp.1
  push_cast at hpair
  change p = 2 - (2 * (Q.card : ℝ) - (7 / 20 : ℝ) * e) at hpair
  have hrank' : 2 * (Q.card : ℝ) - 1 ≤ (7 / 20 : ℝ) * e := by linarith only [hpair, hp₁]
  have hviol' : (7 / 20 : ℝ) * a < z + z := by linarith only [hviol]
  have hbase : 0 ≤ 2 * cap - p * a := by
    have hm := mul_le_mul_of_nonneg_right hp₂ hx.pos.le
    dsimp [cap]
    linarith only [hm, ha₁]
  let test := NQ.le (NQ.ofNat 1) (NQ.nsmul k (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2)))
  by_cases htest : test = true
  · have htest' := (NQ.le_iff _ _).mp htest
    have hnum : 1 ≤ (k : ℝ) * max (2 * p - 2) 0 := by
      simpa [p, NQ.val_ofNat, NQ.val_nsmul, NQ.val_tsub, Rat.cast_max] using
        (show ((NQ.ofNat 1).val : ℝ) ≤
          (NQ.nsmul k (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))).val from by exact_mod_cast htest')
    rw [max_eq_left (by linarith only [hp₁])] at hnum
    have hfit : 1 ≤ 2 * (k : ℝ) * (1 - (2 * (Q.card : ℝ) - (7 / 20 : ℝ) * e)) := by
      nlinarith only [hnum, congrArg (fun u : ℝ => 2 * (k : ℝ) * u) hpair]
    have htail := pure_profile_tail he hh hx hl hT hz hQ hrank' hviol' ht hbase
      (Or.inr ⟨hpair, hfit⟩) hr
    apply htail.transport _ (fun _ hw => hw)
    change (h : ℝ) * cap - (k : ℝ) * p * a ≤ (height g h).val
    change NQ.le (NQ.ofNat 1) (NQ.nsmul (Nat.div h 2)
      (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))) = true at htest
    have hheight : (height g h).val =
        max ((h : ℝ) * cap - (k : ℝ) * (p * (267 / 10000))) 0 := by
      unfold height
      rw [ite_eq_left htest]
      change ((NQ.tsub (NQ.nsmul h (NQ.ofFrac 333 2000))
        (NQ.nsmul k (NQ.mul g.pair (NQ.ofFrac 267 10000)))).val : ℝ) = _
      norm_num [cap, p, NQ.val_tsub, NQ.val_nsmul, NQ.val_mul, NQ.val_ofNat,
        NQ.val_ofFrac, Rat.cast_max]
    rw [hheight]
    apply le_max_of_le_left
    have hnonneg : 0 ≤ (k : ℝ) * p :=
      mul_nonneg (Nat.cast_nonneg k) (by linarith only [hp₁])
    nlinarith only [mul_le_mul_of_nonneg_left ha₀ hnonneg]
  · have hbase' : 0 ≤ 2 * cap - (0 : ℝ) * a := by norm_num [cap]
    have htail := pure_profile_tail he hh hx hl hT hz hQ hrank' hviol' ht hbase' (Or.inl rfl) hr
    apply htail.transport _ (fun _ hw => hw)
    change (h : ℝ) * cap - ((h / 2 : ℕ) : ℝ) * 0 * a ≤ (height g h).val
    change ¬ NQ.le (NQ.ofNat 1) (NQ.nsmul (Nat.div h 2)
      (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))) = true at htest
    unfold height
    rw [ite_eq_right htest]
    norm_num [g, boostGate, cap, NQ.val_nsmul, NQ.val_ofFrac]

end Erdos361.Row20
