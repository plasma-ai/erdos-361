module

public import Erdos361.Certificates.T5bSevenfold.Low420
public import Erdos361.UpperBound.Anchors.A15.PureWidths
public import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.Certificates.A15Powers.Sound
import Erdos361.Certificates.Dense.Sound
import Erdos361.UpperBound.Anchors.A15.PureTails
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The moving sevenfold gate `z(t) ≤ β a`

A strict violation of `z(t) ≤ β a` at `t ≤ cap` with `7t ≤ 1 + a` fixes the stabilizer
quotient of the sevenfold word of the trimmed window: an order `e ∤ D` with input support
`Q ∋ 0`, `β e < |Q|` and `7 |Q| ≤ e + 5` by Kneser. With deficit `|Q| - β e ≤ 1/2`, the pure
tails of `hQ` start by `h · cap`, shortened by `⌊h/2⌋ P low` (`A15.pure_profile_tail`). A
checked spec (`Certificates.T5bSevenfold.Spec.closed`) closes each rank by a listed search
scored per label or by the integrated bound of the nested tails `2Q, ..., 7Q`, so
`P(cutoff) ≤ bench` (`sevenfoldGate`). `sevenfoldLow420` is the instance `β = 4/25` on
`[39/1000, 1/25]` of the 420 class, with order 11 left to the caller. Rows 21 and 26 use the
gate for their sevenfold slots; the rate `37/250` also needs tails of supports with a fiber
removed, which `Removed.lean` adds.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.T5b

open Shared T6 A15 Certificates Certificates.A15Powers Certificates.T5bSevenfold
  Certificates.T6TripledWidths

/-- A pair `(e, j)` satisfying the rank inequalities is a rank of the spec. -/
theorem Spec.mem_ranks {G : Spec} (hrate : G.rateDen < 7 * G.rateNum) {e j : ℕ} (he : 0 < e)
    (hD : ¬ e ∣ G.modulus) (hj : G.rateNum * e < G.rateDen * j) (hs : 7 * j ≤ e + 5) :
    (e, j) ∈ G.ranks := by
  have hm : 0 < 7 * G.rateNum - G.rateDen := by omega
  have hlt : e * (7 * G.rateNum - G.rateDen) < 5 * G.rateDen := by
    have h₁ : 7 * (G.rateNum * e) < 7 * (G.rateDen * j) := by omega
    have h₂ : G.rateDen * (7 * j) ≤ G.rateDen * (e + 5) := Nat.mul_le_mul_left _ hs
    zify [hrate.le] at h₁ h₂ ⊢
    nlinarith
  have hbound : e < G.orderBound :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm).mpr hlt.le)
  have hmod : G.modulus % e ≠ 0 := fun h => hD (Nat.dvd_of_mod_eq_zero h)
  refine List.mem_flatMap.mpr ⟨e, List.mem_range.mpr hbound, List.mem_map.mpr ⟨j,
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, rfl⟩⟩
  have hbeq : (G.modulus % e).beq 0 = false :=
    Bool.eq_false_iff.mpr fun h => hmod (Nat.eq_of_beq_eq_true h)
  simp [Spec.isRank, hbeq, hj, hs]

/-- The actual seventh power in the stabilizer quotient of the trimmed window. -/
def ActualSevenfold (G : Spec) (S : AddSubmonoid ℕ) (n x e T : ℕ) : Prop :=
  let Q := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
  let W := sumFinset (fun _ : Fin 7 => Q)
  0 < e ∧ e ∣ x ∧ (n : ZMod e) ∉ W ∧ Aperiodic W ∧ (e, Q.card) ∈ G.ranks

private theorem finite_sevenfold_quotient {G : Spec} (hrate : G.rateDen < 7 * G.rateNum)
    {S : AddSubmonoid ℕ} {n x T : ℕ} (hn : n ∉ S) (hclass : G.modulus ∣ n) (hx : x ∈ S)
    (hx₀ : 0 < x) (hbudget : 7 * T + 1 ≤ n + x)
    (hstrict : G.rateNum * x < G.rateDen * (rowResidues S x T).card) :
    ∃ e, ActualSevenfold G S n x e T := by
  classical
  have : NeZero x := ⟨hx₀.ne'⟩
  let R := rowResidues S x T
  have hR : (0 : ZMod x) ∈ R := zero_mem_rowResidues S x T
  have hmiss : (n : ZMod x) ∉ sumFinset (fun _ : Fin 7 => R) := by
    apply wordOmission S n x 7 (fun _ => T) hn hx hx₀
    simpa [Finset.sum_const, mul_comm] using hbudget
  obtain ⟨e, he, he₀, hpre, haper, _, _, hcard⟩ :=
    kneserZModQuotient x 7 (fun _ => R) (by decide) (fun _ => ⟨0, hR⟩)
  have : NeZero e := ⟨he₀.ne'⟩
  let Q := R.image (ZMod.cast : ZMod x → ZMod e)
  let W := sumFinset (fun _ : Fin 7 => Q)
  have hzero : (0 : ZMod e) ∈ Q := Finset.mem_image.mpr ⟨0, hR, ZMod.cast_zero⟩
  have hQmiss := mt (hpre (n : ZMod x)).mpr hmiss
  rw [ZMod.cast_natCast he n] at hQmiss
  change (n : ZMod e) ∉ W at hQmiss
  have hD : ¬ e ∣ G.modulus := by
    intro hd
    apply hQmiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hclass)]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hzero, by simp⟩
  have hW : W.card < e := by simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem hQmiss
  have hsmall : 7 * Q.card ≤ W.card + 6 := by
    have h := sum_card_le_of_aperiodic (k := 7) (by decide) (fun _ => Q)
      (fun _ => ⟨0, hzero⟩) haper
    simpa [Finset.sum_const, mul_comm] using h
  have hsize : R.card * e ≤ Q.card * x := hcard 0
  have hstrict' : (G.rateNum * e) * x < (G.rateDen * Q.card) * x := calc
    _ = G.rateNum * x * e := by ring
    _ < G.rateDen * R.card * e := Nat.mul_lt_mul_of_pos_right hstrict he₀
    _ = G.rateDen * (R.card * e) := by ring
    _ ≤ G.rateDen * (Q.card * x) := Nat.mul_le_mul_left _ hsize
    _ = _ := by ring
  exact ⟨e, he₀, he, hQmiss, haper, Spec.mem_ranks hrate he₀ hD
    (Nat.lt_of_mul_lt_mul_right hstrict') (by change 7 * Q.card ≤ e + 5; omega)⟩

private theorem trim_strict_sevenfold {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {x : ℕ → ℕ} {a t β : ℝ} (hP : StandingProfile U S P a)
    (hx : IsActualPeriod U S x a) (ht : 0 ≤ t) (hbudget : 7 * t ≤ 1 + a) {num den : ℕ}
    (hβ : β = num / den) (hden : 0 < den) (hstrict : β * a < windowMass P a t) :
    ∃ (T : ℕ → ℕ), Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 (windowMass P a t)) ∧
      (∀ᶠ n in U, 7 * T n + 1 ≤ n + x n) ∧
      ∀ᶠ n in U, num * x n < den * (rowResidues (S n) (x n) (T n)).card := by
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨W, _, hlim, hbud, horder, hmass⟩ := inwardTrim U S P x a (fun n => n) 1 7
    (fun _ => t) hP.toIsProfile hx hone (by linarith [hx.pos]) (fun _ => ht)
    (by simpa [Finset.sum_const, mul_comm] using hbudget)
  have hsame (i : Fin 7) (n : ℕ) : W i n = W 0 n :=
    le_antisymm (horder i 0 le_rfl n) (horder 0 i le_rfl n)
  have hbud' : ∀ᶠ n in U, 7 * W 0 n + 1 ≤ n + x n := by
    filter_upwards [hbud] with n hb
    simp only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
    exact hb
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have hdiff := ((hmass 0).const_mul (den : ℝ)).sub (hx.tendsto.const_mul (num : ℝ))
  have hpositive : 0 < den * windowMass P a t - num * a := by
    rw [hβ, div_mul_eq_mul_div, div_lt_iff₀ hden'] at hstrict
    linarith only [hstrict]
  have hstrict' : ∀ᶠ n in U, num * x n < den * (rowResidues (S n) (x n) (W 0 n)).card := by
    filter_upwards [hdiff.eventually (lt_mem_nhds hpositive), hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have h : (num : ℝ) * ((x n : ℝ) / n) <
        den * (((rowResidues (S n) (x n) (W 0 n)).card : ℝ) / n) := sub_pos.mp hn
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at h
    exact_mod_cast h
  exact ⟨W 0, hlim 0, hmass 0, hbud', hstrict'⟩

/-- **A limiting violation of the sevenfold gate** realizes one fixed quotient, target and input
support: a rank `(e, |Q|)` of the spec, `0 ∈ Q`, and an aperiodic sevenfold word omitting the
target. -/
theorem exists_sevenfold_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {x : ℕ → ℕ} {a t : ℝ} {G : Spec} (hP : StandingProfile U S P a) (hx : IsActualPeriod U S x a)
    (hden : 0 < G.rateDen) (hrate : G.rateDen < 7 * G.rateNum)
    (hclass : ∀ᶠ n in U, G.modulus ∣ n ∧ 0 < x n) (ht : 0 ≤ t) (hbudget : 7 * t ≤ 1 + a)
    (hstrict : (G.rateNum / G.rateDen : ℝ) * a < windowMass P a t) :
    ∃ (e : ℕ) (T : ℕ → ℕ) (b : ZMod e) (Q : Finset (ZMod e)),
      0 < e ∧ (e, Q.card) ∈ G.ranks ∧ (0 : ZMod e) ∈ Q ∧
      b ∉ sumFinset (fun _ : Fin 7 => Q) ∧ Aperiodic (sumFinset (fun _ : Fin 7 => Q)) ∧
      Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n)
        U (𝓝 (windowMass P a t)) ∧
      ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < x n ∧ e ∣ x n ∧
        (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q := by
  obtain ⟨T, hlim, hmass, hbud, hstrict'⟩ :=
    trim_strict_sevenfold hP hx ht hbudget rfl hden hstrict
  let good (n e : ℕ) := ActualSevenfold G (S n) n (x n) e (T n)
  have hev : ∀ᶠ n in U, ∃ e, good n e := by
    filter_upwards [hclass, hP.omits, hx.mem, hbud, hstrict'] with n hc hn hxmem hb hm
    exact finite_sevenfold_quotient hrate hn hc.1 hxmem hc.2 hb hm
  classical
  let eₙ (n : ℕ) : ℕ := if h : ∃ e, good n e then h.choose else 0
  have hgood : ∀ᶠ n in U, good n (eₙ n) := by
    filter_upwards [hev] with n hn
    rw [show eₙ n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  have hstop : ∀ᶠ n in U, eₙ n ≤ G.orderBound := hgood.mono fun _ h => by
    obtain ⟨_, _, _, _, hr⟩ := h
    obtain ⟨e', he', hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨_, -, hpair⟩ := List.mem_map.mp hr'
    rw [Prod.mk.injEq] at hpair
    rw [← hpair.1]
    exact (List.mem_range.mp he').le
  obtain ⟨e, _, hconst⟩ := boundedEventuallyConst U eₙ G.orderBound hstop
  have hfixed : ∀ᶠ n in U, good n e := by
    filter_upwards [hconst, hgood] with n hn hg
    simpa only [hn] using hg
  have he : 0 < e := hfixed.exists.choose_spec.1
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod e))
  obtain ⟨Q, hQ⟩ := exists_eventually_eq_of_finite U
    (fun n => (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e))
  obtain ⟨n, hQn, hbn, hact⟩ := (hQ.and (hb.and hfixed)).exists
  obtain ⟨_, _, hmm, haper, hr⟩ := hact
  let Qn := (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e)
  have hr' : (e, Qn.card) ∈ G.ranks := hr
  have hm' : (n : ZMod e) ∉ sumFinset (fun _ : Fin 7 => Qn) := hmm
  have ha' : Aperiodic (sumFinset (fun _ : Fin 7 => Qn)) := haper
  change Qn = Q at hQn
  rw [hQn, hbn] at hm'
  rw [hQn] at ha' hr'
  have hQ₀ : (0 : ZMod e) ∈ Q := hQn ▸
    Finset.mem_image.mpr ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩
  refine ⟨e, T, b, Q, he, hr', hQ₀, hm', ha', hlim, hmass, ?_⟩
  filter_upwards [hb, hclass, hfixed, hQ] with n hbn hcl hact hQn
  exact ⟨hbn, hcl.2, hact.2.1, hQn⟩

/-- The heights of a spec's gate: shortened by `⌊h/2⌋ P low` when `⌊h/2⌋ (2P - 2) ≥ 1`. -/
theorem Spec.gate_height (G : Spec) (e b j h : ℕ) :
    ((height (G.gate e b j) h).val : ℝ) =
      if NQ.le (NQ.ofNat 1) (NQ.nsmul (Nat.div h 2)
          (NQ.tsub (NQ.nsmul 2 (G.pair e j)) (NQ.ofNat 2))) = true
      then max (h * (G.cap.val : ℝ) - (Nat.div h 2 : ℕ) * ((G.pair e j).val * G.low.val)) 0
      else h * (G.cap.val : ℝ) := by
  unfold height
  dsimp only [Spec.gate]
  split_ifs <;> simp [NQ.val_tsub, NQ.val_nsmul, NQ.val_mul, Rat.cast_max]

/-- The pair occupancy is `2 - 2(j - β e)` when the deficit is at most `1/2`. -/
theorem Spec.pair_val {G : Spec} (hden : 0 < G.rateDen) {e j : ℕ}
    (hord : G.ordinary e j = true) :
    ((G.pair e j).val : ℝ) = 2 - (2 * j - 2 * (G.rateNum / G.rateDen : ℝ) * e) := by
  have hle : 2 * G.rateDen * j ≤ 2 * G.rateDen + 2 * G.rateNum * e := by
    have h := Nat.le_of_ble_eq_true hord
    have h' : G.rateDen * (2 * j) ≤ 2 * G.rateNum * e + G.rateDen := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · omega
      · rw [Nat.mul_sub, Nat.mul_one] at h
        have : G.rateDen ≤ G.rateDen * (2 * j) := Nat.le_mul_of_pos_right _ (by omega)
        omega
    nlinarith
  have hden' : (G.rateDen : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  rw [Spec.pair, NQ.val_ofFrac _ hden]
  push_cast [Nat.cast_sub hle]
  field_simp
  ring

/-- **Pure tails of a sevenfold violation.** With deficit at most `1/2` and `low ≤ a ≤ cap`, the
sums `hQ`, `h ≥ 2`, of the input support have tails from the heights of the spec's gate. -/
theorem sevenfold_profile_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z : ℝ} {G : Spec} {e b : ℕ} {Q : Finset (ZMod e)}
    (he : 0 < e) (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ e ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod e) = Q)
    (hden : 0 < G.rateDen) (hord : G.ordinary e Q.card = true)
    (hrank : G.rateNum * e < G.rateDen * Q.card) (hviol : (G.rateNum / G.rateDen : ℝ) * a < z)
    (ht : t ≤ G.cap.val) (ha₀ : G.low.val ≤ a) (ha₁ : a ≤ G.cap.val)
    {h : ℕ} (hh : 2 ≤ h) {r : ZMod e} (hr : r ∈ sumFinset (fun _ : Fin h => Q)) :
    ProfileTail U S (1 : ZMod e) r (height (G.gate e b Q.card) h).val := by
  let β : ℝ := G.rateNum / G.rateDen
  let p : ℝ := (G.pair e Q.card).val
  let k := Nat.div h 2
  let cap : ℝ := G.cap.val
  have hden' : (0 : ℝ) < G.rateDen := by exact_mod_cast hden
  have hpval : p = 2 - (2 * (Q.card : ℝ) - 2 * β * e) := Spec.pair_val hden hord
  have hord' : 2 * (Q.card : ℝ) - 1 ≤ 2 * β * e := by
    have h := Nat.le_of_ble_eq_true hord
    have hj : 1 ≤ Q.card := by
      rcases Nat.eq_zero_or_pos Q.card with h0 | h0
      · rw [h0] at hrank
        omega
      · exact h0
    have hR : ((G.rateDen * (2 * Q.card - 1) : ℕ) : ℝ) ≤ ((2 * G.rateNum * e : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * Q.card)] at hR
    have hβ : 2 * β * e * G.rateDen = 2 * G.rateNum * e := by
      dsimp [β]
      field_simp
    nlinarith
  have hrank' : β * e < Q.card := by
    have hR : ((G.rateNum * e : ℕ) : ℝ) < ((G.rateDen * Q.card : ℕ) : ℝ) := by exact_mod_cast hrank
    push_cast at hR
    have hβ : β * e * G.rateDen = G.rateNum * e := by
      dsimp [β]
      field_simp
    nlinarith
  have hp₁ : 1 ≤ p := by linarith only [hpval, hord']
  have hp₂ : p ≤ 2 := by linarith only [hpval, hrank']
  have hviol' : 2 * β * a < z + z := by linarith only [hviol]
  have hrankR : 2 * (Q.card : ℝ) - 1 ≤ 2 * β * e := hord'
  have hbase : 0 ≤ 2 * cap - p * a := by
    have hm := mul_le_mul_of_nonneg_right hp₂ hx.pos.le
    dsimp [cap]
    linarith only [hm, ha₁]
  have hH := Spec.gate_height G e b Q.card h
  by_cases htest : NQ.le (NQ.ofNat 1) (NQ.nsmul k
      (NQ.tsub (NQ.nsmul 2 (G.pair e Q.card)) (NQ.ofNat 2))) = true
  · have htest' := (NQ.le_iff _ _).mp htest
    have hnum : 1 ≤ (k : ℝ) * max (2 * p - 2) 0 := by
      simpa [p, NQ.val_ofNat, NQ.val_nsmul, NQ.val_tsub, Rat.cast_max] using
        (show ((NQ.ofNat 1).val : ℝ) ≤
          (NQ.nsmul k (NQ.tsub (NQ.nsmul 2 (G.pair e Q.card)) (NQ.ofNat 2))).val from by
            exact_mod_cast htest')
    rw [max_eq_left (by linarith only [hp₁])] at hnum
    have hfit : 1 ≤ 2 * ((h / 2 : ℕ) : ℝ) * (1 - (2 * (Q.card : ℝ) - 2 * β * e)) := by
      change 1 ≤ 2 * (k : ℝ) * _
      nlinarith only [hnum, hpval]
    have htail := pure_profile_tail he hh hx hl hT hz hQ hrankR hviol' ht hbase
      (Or.inr ⟨hpval, hfit⟩) hr
    apply ProfileTail.transport htail _ (fun _ hw => hw)
    rw [hH, ite_eq_left htest]
    apply le_max_of_le_left
    have hnonneg : 0 ≤ (k : ℝ) * p :=
      mul_nonneg (Nat.cast_nonneg k) (by linarith only [hp₁])
    change (h : ℝ) * cap - (k : ℝ) * p * a ≤ h * cap - (k : ℝ) * (p * G.low.val)
    nlinarith only [mul_le_mul_of_nonneg_left ha₀ hnonneg]
  · have hbase' : 0 ≤ 2 * cap - (0 : ℝ) * a := by
      have hc : (0 : ℝ) ≤ (G.cap.val : ℝ) := by exact_mod_cast NQ.val_nonneg G.cap
      dsimp [cap]
      linarith only [hc]
    have htail := pure_profile_tail he hh hx hl hT hz hQ hrankR hviol' ht hbase' (Or.inl rfl) hr
    apply ProfileTail.transport htail _ (fun _ hw => hw)
    rw [hH, ite_eq_right htest]
    change (h : ℝ) * cap - ((h / 2 : ℕ) : ℝ) * 0 * a ≤ h * cap
    linarith only

/-- **Listed supports.** If the search passes, every support `Q ∋ 0` of `j` residues modulo `e`
whose sevenfold sums omit the target is listed. -/
theorem seven_listed {e b j : ℕ} [NeZero e] {cores : List (List ℕ)}
    (hcheck : sevenSearch e b j cores = true) (hb : b < e) {Q : Finset (ZMod e)}
    (hQ : Q.card = j) (hQ₀ : 0 ∈ Q) (hmiss : (b : ZMod e) ∉ sumFinset (fun _ : Fin 7 => Q)) :
    ∃ c ∈ cores, c.toFinset.image (Nat.cast : ℕ → ZMod e) = Q := by
  classical
  let F := Q.image ZMod.val
  let l := (F.erase 0).sort (· ≤ ·)
  have hF₀ : (0 : ℕ) ∈ F := Finset.mem_image.mpr ⟨0, hQ₀, ZMod.val_zero⟩
  have hlist : (0 :: l).toFinset = F := by
    rw [List.toFinset_cons, Finset.sort_toFinset, Finset.insert_erase hF₀]
  have hcardF : F.card = j := (Finset.card_image_of_injective _ (ZMod.val_injective e)).trans hQ
  have hlen : l.length = j - 1 := by
    rw [Finset.length_sort, Finset.card_erase_of_mem hF₀, hcardF]
  have hlabels (r : ℕ) (hr : r ∈ l) : 0 < r ∧ r < e := by
    obtain ⟨hne, hrF⟩ := Finset.mem_erase.mp ((Finset.mem_sort _).mp hr)
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hrF
    exact ⟨Nat.pos_of_ne_zero hne, w.val_lt⟩
  let L := 0 :: l.reverse
  have hL (r : ℕ) : r ∈ L ↔ r ∈ F := by
    rw [← hlist, List.mem_toFinset]
    simp [L]
  have hcast (r : ℕ) (hr : r ∈ L) : (r : ZMod e) ∈ Q := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ((hL r).mp hr)
    simpa only [ZMod.natCast_zmod_val] using hy
  have hseven {x y z : ZMod e} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q) :
      x + y + z ∈ sumFinset (fun _ : Fin 7 => Q) := by
    refine (mem_sumFinset_iff _ _).mpr ⟨![x, y, z, 0, 0, 0, 0], fun i => ?_, ?_⟩
    · fin_cases i <;> simp [hx, hy, hz, hQ₀]
    · simp [Fin.sum_univ_succ]
      ring
  have hbad (x : ℕ) (hx : x ∈ 0 :: l) (y : ℕ) (hy : y ∈ 0 :: l) (z : ℕ) (hz : z ∈ 0 :: l) :
      (x + y + z) % e ≠ b := by
    have hm (w : ℕ) (hw : w ∈ 0 :: l) : (w : ZMod e) ∈ Q := hcast w (by simpa [L] using hw)
    intro h
    have hc := congrArg (fun n : ℕ => (n : ZMod e)) h
    simp only [ZMod.natCast_mod, Nat.cast_add] at hc
    exact hmiss (hc ▸ hseven (hm x hx) (hm y hy) (hm z hz))
  have hleaf := tripleSearch_root hb hcheck hlen (Dense.sort_pairwise _) hlabels hbad
  have himg : L.toFinset.image (Nat.cast : ℕ → ZMod e) = Q := by
    ext x
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hcast r hr
    · intro hx
      refine ⟨x.val, (hL _).mpr (Finset.mem_image_of_mem _ hx), ZMod.natCast_zmod_val x⟩
  unfold sevenLeaf at hleaf
  rcases Bool.or_eq_true _ _ |>.mp hleaf with hhit | hlisted
  · exfalso
    obtain ⟨p, hp, hpb⟩ := power_list_lifts (v := 1)
      (fun i hi => ⟨(i : ZMod e), hcast i hi, one_mul _⟩) 7 b (List.contains_iff_mem.mp hhit)
    rw [one_mul] at hpb
    exact hmiss (hpb ▸ hp)
  · obtain ⟨c, hc, hsame⟩ := List.any_eq_true.mp hlisted
    refine ⟨c, hc, ?_⟩
    have hset : L.toFinset = c.toFinset := by
      simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hsame
      ext x
      simp only [List.mem_toFinset]
      exact ⟨hsame.1 x, hsame.2 x⟩
    rw [← hset]
    exact himg

/-- The pure tails of `hQ`, `h ≥ 2`, from the heights of the spec's gate. -/
def SevenTails (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (G : Spec) (e : ℕ)
    (Q : Finset (ZMod e)) : Prop :=
  ∀ h, 2 ≤ h → ∀ r ∈ sumFinset (fun _ : Fin h => Q),
    ProfileTail U S (1 : ZMod e) r (height (G.gate e 0 Q.card) h).val

/-- The target of a violation is a nonzero residue divisible by `gcd(e, modulus)`. -/
private theorem target_facts {U : Ultrafilter ℕ} {D e : ℕ} [NeZero e] {b : ZMod e}
    {Q : Finset (ZMod e)} (hQ₀ : 0 ∈ Q) (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hclass : ∀ᶠ n : ℕ in U, D ∣ n) :
    b ≠ 0 ∧ Nat.gcd e D ∣ b.val := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact hmiss ((mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hQ₀, by simp⟩)
  · obtain ⟨n, hn, hcl⟩ := (hb.and hclass).exists
    rw [← hn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left e D)).mpr ((Nat.gcd_dvd_right e D).trans hcl)

/-- A unit image of a support whose sevenfold sums omit `b` omits the image of `b`. -/
private theorem unit_image_misses {e : ℕ} {v : ZMod e} (hv : IsUnit v) {b : ZMod e}
    {Q : Finset (ZMod e)} (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q)) :
    v * b ∉ sumFinset (fun _ : Fin 7 => Q.image (v * ·)) := by
  intro hm
  obtain ⟨g, hg, hsum⟩ := (mem_sumFinset_iff _ _).mp hm
  choose q hq hqg using fun i => Finset.mem_image.mp (hg i)
  apply hmiss
  refine (mem_sumFinset_iff _ _).mpr ⟨q, hq, hv.mul_left_cancel ?_⟩
  rw [Finset.mul_sum, ← hsum]
  exact Finset.sum_congr rfl fun i _ => hqg i

/-- **An enumerated rank.** If the search of every normalized target passes and the listed
supports are scored, the profile at the cutoff is at most the benchmark. -/
theorem exact_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {G : Spec} {cases : List (ℕ × ℕ × List ℕ × List Choice)} {e : ℕ}
    (hP : StandingProfile U S P a) (he : 0 < e) {b : ZMod e} {Q : Finset (ZMod e)}
    (hQ₀ : 0 ∈ Q) (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hclass : ∀ᶠ n : ℕ in U, G.modulus ∣ n)
    (hok : G.exactOK cases e Q.card = true)
    (htails : G.ordinary e Q.card = true → SevenTails U S G e Q)
    (ha₀ : G.low.val ≤ a) (hlow : (G.low.val : ℝ) ≤ G.cutoff.val) :
    P G.cutoff.val ≤ G.bench.val := by
  have : NeZero e := ⟨he.ne'⟩
  simp only [Spec.exactOK, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hnorm, hsearch⟩ := hok
  obtain ⟨hb₀, hdvd⟩ := target_facts hQ₀ hmiss hb hclass
  -- Normalize the target.
  have hv := List.all_eq_true.mp hnorm b.val (List.mem_range.mpr (ZMod.val_lt b))
  have hpos : b.val ≠ 0 := (ZMod.val_ne_zero b).mpr hb₀
  have hmod : b.val % Nat.gcd e G.modulus = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hbeq₁ : Nat.beq b.val 0 = false :=
    Bool.eq_false_iff.mpr fun h => hpos (Nat.eq_of_beq_eq_true h)
  have hbeq₂ : Nat.beq (b.val % Nat.gcd e G.modulus) 0 = true := by rw [hmod]; rfl
  simp only [hbeq₁, hbeq₂, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    List.contains_iff_mem] at hv
  obtain ⟨u, -, hu, ht⟩ := hv
  let t := u * b.val % e
  have hunit : IsUnit (u : ZMod e) := (ZMod.isUnit_iff_coprime u e).mpr (Nat.eq_of_beq_eq_true hu)
  have hut : (u : ZMod e) * b = t := by
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
  obtain ⟨-, htpos⟩ : t < e ∧ 0 < t := by
    simp only [Spec.targets, List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.blt_eq] at ht
    exact ⟨ht.1, ht.2.1.1⟩
  have htlt : t < e := Nat.mod_lt _ he
  let f : ZMod e → ZMod e := ((u : ZMod e) * ·)
  have hinj : Function.Injective f := fun y z h => hunit.mul_left_cancel h
  let Q' := Q.image f
  have hcard : Q'.card = Q.card := Finset.card_image_of_injective _ hinj
  have hmiss' : (t : ZMod e) ∉ sumFinset (fun _ : Fin 7 => Q') := hut ▸ unit_image_misses hunit hmiss
  -- The listed support and its scores.
  have ht' := hsearch t ht
  obtain ⟨c, hc, hcQ⟩ := seven_listed ht'.1 htlt hcard (Finset.mem_image.mpr ⟨0, hQ₀, mul_zero _⟩)
    hmiss'
  obtain ⟨case, hcase, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hord, hscore⟩ := ht'.2 case hcase
  have htails' := htails hord
  let g := G.gate e t Q.card
  have hlift (i : ℕ) (hi : i ∈ case.2.2.1) : ∃ y ∈ Q, (u : ZMod e) * y = i := by
    have hi' : (i : ZMod e) ∈ Q' :=
      hcQ ▸ Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩
    obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp hi'
    exact ⟨y, hy, hfy⟩
  have hrows (h : ℕ) (hh : 2 ≤ h) (_ : h ≤ g.tailLimit) (i : ℕ)
      (hi : i ∈ power g.order case.2.2.1 h) :
      ProfileTail U S (u : ZMod g.order) (i : ZMod g.order) (height g h).val := by
    obtain ⟨y, hy, hy'⟩ := power_list_lifts hlift h i hi
    exact ProfileTail.transport (htails' h hh y hy) le_rfl fun z hz =>
      (one_mul z).trans (hunit.mul_left_cancel (hz.trans hy'.symm))
  have hC : (0 : ℝ) ≤ g.cutoff.val := by exact_mod_cast NQ.val_nonneg _
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hC he hunit
  have htarget : ∀ᶠ n : ℕ in U, (u : ZMod g.order) * (n : ZMod g.order) = g.target :=
    hb.mono fun n hn => by
      change (u : ZMod e) * (n : ZMod e) = t
      rw [hn, hut]
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw : WidthRows g case.2.2.1 w :=
    pure_widthRows_of_tails D hP hunit ha₀ hlow htpos htlt htarget hrows
  have hsub : insert 0 E ⊆ Finset.range e := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_range.mpr he
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hi)).2
  have hsum : ((List.range e).map w).sum = (e : ℝ) * P g.cutoff.val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    calc
      _ = ∑ i ∈ insert 0 E, w i := (Finset.sum_subset hsub fun i _ hi =>
        ite_eq_right (fun h => hi (Finset.mem_insert.mpr h))).symm
      _ = ∑ i ∈ insert 0 E, D.mass i := Finset.sum_congr rfl fun i hi =>
        ite_eq_left (Finset.mem_insert.mp hi)
      _ = _ := D.total.symm
  have hbound := supportScore_sound hscore hw
  change ((List.range e).map w).sum ≤ _ at hbound
  rw [hsum] at hbound
  change (e : ℝ) * P G.cutoff.val ≤ ((NQ.mul G.bench (NQ.ofNat e)).val : ℝ) at hbound
  rw [NQ.val_mul, NQ.val_ofNat] at hbound
  push_cast at hbound
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  nlinarith only [hbound, heR]

/-- The credit of a label: each tail `hQ` holding its complement credits the gap of the suffix
maxima at `h`. -/
private noncomputable def layerLoad (top : ℕ → ℕ → ℝ) (mem : ℕ → Prop) [DecidablePred mem] :
    ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, h => (top h (n + 1) - top (h + 1) n) * (if mem h then 1 else 0) +
      layerLoad top mem n (h + 1)

private theorem layerLoad_all {top : ℕ → ℕ → ℝ} {mem : ℕ → Prop} [DecidablePred mem] {A : ℝ}
    (htop0 : ∀ h, top h 0 = A) :
    ∀ n h, (∀ m, m < n → mem (h + m)) → layerLoad top mem n h = top h n - A
  | 0, h, _ => by simp [layerLoad, htop0]
  | n + 1, h, hall => by
    have hm : mem h := by simpa using hall 0 (Nat.succ_pos n)
    have ih := layerLoad_all htop0 n (h + 1) fun m hm' => by
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using hall (m + 1) (by omega)
    simp only [layerLoad, hm, ↓reduceIte, mul_one, ih]
    ring

private theorem le_sub_top {top : ℕ → ℕ → ℝ} {lev : ℕ → ℝ} {mem : ℕ → Prop} {w A C : ℝ}
    (htop0 : ∀ h, top h 0 = A) (htop : ∀ h n, top h (n + 1) = max (lev h) (top (h + 1) n))
    (hbase : w ≤ C - A) (hlev : ∀ h, mem h → w ≤ C - lev h) :
    ∀ n h, (∀ m, m < n → mem (h + m)) → w ≤ C - top h n
  | 0, h, _ => by rw [htop0]; exact hbase
  | n + 1, h, hall => by
    have h₁ := hlev h (by simpa using hall 0 (Nat.succ_pos n))
    have h₂ := le_sub_top htop0 htop hbase hlev n (h + 1) fun m hm => by
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using hall (m + 1) (by omega)
    rw [htop]
    have := max_le (by linarith : lev h ≤ C - w) (by linarith : top (h + 1) n ≤ C - w)
    linarith

private theorem layer_label {top : ℕ → ℕ → ℝ} {lev : ℕ → ℝ} {mem : ℕ → Prop}
    [DecidablePred mem] {w A C : ℝ} (htop0 : ∀ h, top h 0 = A)
    (htop : ∀ h n, top h (n + 1) = max (lev h) (top (h + 1) n)) (hbase : w ≤ C - A)
    (hlev : ∀ h, mem h → w ≤ C - lev h) (hnest : ∀ h, mem h → h + 1 ≤ 7 → mem (h + 1)) :
    ∀ n h, h + n ≤ 8 → w + layerLoad top mem n h ≤ C - A
  | 0, h, _ => by simpa [layerLoad] using hbase
  | n + 1, h, hn => by
    by_cases hm : mem h
    · have hall : ∀ m, m < n + 1 → mem (h + m) := by
        intro m hm'
        induction m with
        | zero => simpa using hm
        | succ m ih =>
          have := hnest _ (ih (by omega)) (by omega)
          simpa [Nat.add_assoc] using this
      rw [layerLoad_all htop0 (n + 1) h hall]
      have := le_sub_top htop0 htop hbase hlev (n + 1) h hall
      linarith
    · simp only [layerLoad, hm, ↓reduceIte, mul_zero, zero_add]
      exact layer_label htop0 htop hbase hlev hnest n (h + 1) (by omega)

/-- **An integrated rank.** With deficit at most `1/2`, the nested tails `2Q, ..., 7Q` and their
Kneser sizes bound the profile at the cutoff by the benchmark. -/
theorem integral_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {G : Spec} {e : ℕ} (hP : StandingProfile U S P a) (he : 0 < e) {b : ZMod e}
    {Q : Finset (ZMod e)} (hQ₀ : 0 ∈ Q) (hmiss : b ∉ sumFinset (fun _ : Fin 7 => Q))
    (haper : Aperiodic (sumFinset (fun _ : Fin 7 => Q))) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hok : G.integralOK e Q.card = true) (htails : G.ordinary e Q.card = true → SevenTails U S G e Q)
    (ha₀ : G.low.val ≤ a) (hlow : (G.low.val : ℝ) ≤ G.cutoff.val) :
    P G.cutoff.val ≤ G.bench.val := by
  classical
  have : NeZero e := ⟨he.ne'⟩
  simp only [Spec.integralOK, Bool.and_eq_true] at hok
  obtain ⟨hord, hval⟩ := hok
  have htails' := htails hord
  let j := Q.card
  let A : ℝ := G.low.val
  let C : ℝ := G.cutoff.val
  let H (h : ℕ) : ℝ := (height (G.gate e 0 j) h).val
  let lev (h : ℕ) : ℝ := (G.level e j h).val
  let top (h n : ℕ) : ℝ := (G.top e j h n).val
  let W (h : ℕ) := sumFinset (fun _ : Fin h => Q)
  let B (h : ℕ) := (W h).image (fun r => (b - r).val)
  have hA : 0 ≤ A := by dsimp only [A]; exact_mod_cast NQ.val_nonneg G.low
  have hAC : A ≤ C := hlow
  have hC : 0 ≤ C := hA.trans hAC
  have hBsub (h : ℕ) : B h ⊆ Finset.range e := by
    intro r hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  have hBcard (h : ℕ) : (B h).card = (W h).card := by
    apply Finset.card_image_of_injective
    intro v u h
    apply sub_right_injective
    simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod e) h
  have hWstep (h : ℕ) : W h ⊆ W (h + 1) := fun r hr =>
    Finset.mem_add.mpr ⟨r, hr, 0, hQ₀, add_zero r⟩
  have hBstep (h : ℕ) : B h ⊆ B (h + 1) := Finset.image_subset_image (hWstep h)
  have hWadd (h d : ℕ) : W h ⊆ W (h + d) := by
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact ih.trans (hWstep (h + d))
  have hWseven (h : ℕ) (hh : h ≤ 7) : W h ⊆ W 7 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hh
    rw [hd]
    exact hWadd h d
  have hBcount (h : ℕ) (hl : 1 ≤ h) (hu : h ≤ 7) :
      (h : ℝ) * ((j : ℝ) - 1) + 1 ≤ (B h).card := by
    have hap : Aperiodic (W h) := aperiodic_initial (fun _ : Fin 7 => Q) haper h hu
    have hc := sum_card_le_of_aperiodic hl (fun _ : Fin h => Q) (fun _ => ⟨0, hQ₀⟩) hap
    have hc' : h * Q.card ≤ (W h).card + (h - 1) := by
      simpa [Finset.sum_const, mul_comm] using hc
    have hcR := (show (h : ℝ) * Q.card ≤ ((W h).card : ℝ) + ((h - 1 : ℕ) : ℝ) from by
      exact_mod_cast hc')
    rw [Nat.cast_sub hl, Nat.cast_one, ← hBcard] at hcR
    change (h : ℝ) * (Q.card - 1) + 1 ≤ _
    linarith only [hcR]
  -- The widths at the cutoff.
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData (u := 1) hP hC he
    (by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1 : ZMod e)))
  let w (i : ℕ) := if i = 0 ∨ i ∈ E then D.mass i else 0
  have hw₀ (i : ℕ) : 0 ≤ w i := by
    dsimp only [w]
    split_ifs
    · exact D.mass_nonneg i
    · exact le_rfl
  have hbase (i : ℕ) : w i ≤ C - A := by
    by_cases hi : i = 0
    · subst i
      simpa [w] using D.zero_mass.trans (sub_le_sub_left (le_min ha₀ hAC) C)
    · by_cases hi' : i ∈ E
      · simp only [w, ite_eq_left (Or.inr hi')]
        exact (D.packing i hi').trans
          (sub_le_sub_left (ha₀.trans (first_height_ge_minimum D hP hi')) C)
      · simp only [w, ite_eq_right (not_or_intro hi hi')]
        exact sub_nonneg.mpr hAC
  have htailWidth (h : ℕ) (hh : 2 ≤ h) (hh' : h ≤ 7) {i : ℕ} (hi : i ∈ B h) :
      w i ≤ max (C - (1 - H h)) 0 := by
    have hi₀ : i ≠ 0 := by
      rintro rfl
      obtain ⟨v, hv, hval⟩ := Finset.mem_image.mp hi
      have heq : b - v = 0 := by
        simpa only [ZMod.natCast_zmod_val, Nat.cast_zero] using
          congrArg (Nat.cast : ℕ → ZMod e) hval
      exact hmiss ((sub_eq_zero.mp heq).symm ▸ hWseven h hh' hv)
    by_cases hi' : i ∈ E
    · obtain ⟨v, hv, hval⟩ := Finset.mem_image.mp hi
      have heq : (i : ZMod e) = b - v := by
        simpa only [ZMod.natCast_zmod_val] using (congrArg (Nat.cast : ℕ → ZMod e) hval).symm
      have hres : (∑ _ : Fin 1, (i : ZMod e)) + v = b := by simp [heq]
      have hH : (0 : ℝ) ≤ H h := by dsimp only [H]; exact_mod_cast NQ.val_nonneg _
      have htail' : ProfileTail U S ((1 : ℕ) : ZMod e) v (H h) := by
        simpa only [Nat.cast_one] using htails' h hh v hv
      have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod e) * (n : ZMod e) = b := by
        simpa only [Nat.cast_one, one_mul] using hb
      have hcost := word_width_le_of_tail D hP
        (by simpa only [Nat.cast_one] using (isUnit_one : IsUnit (1 : ZMod e)))
        hH htail' hb' (fun _ : Fin 1 => i) (fun _ => hi') hres
      simp only [w, ite_eq_left (Or.inr hi')]
      apply le_max_of_le_left
      simp only [Fin.sum_univ_one, Nat.cast_one, one_mul] at hcost
      linarith only [hcost]
    · simp only [w, ite_eq_right (not_or_intro hi₀ hi')]
      exact le_max_right _ _
  have hlevel (h : ℕ) : lev h = min C (max A (max (1 - H h) 0)) := by
    simp [lev, C, A, H, Spec.level, NQ.val_min, NQ.val_max, NQ.val_tsub, NQ.val_ofNat,
      Rat.cast_min, Rat.cast_max]
  have hlevW (h : ℕ) (hh : 2 ≤ h) (hh' : h ≤ 7) {i : ℕ} (hi : i ∈ B h) : w i ≤ C - lev h := by
    have h₁ := hbase i
    have h₂ := htailWidth h hh hh' hi
    have h₃ := hw₀ i
    have key : min C (max A (max (1 - H h) 0)) ≤ C - w i := by
      rcases h₃.eq_or_lt with h0 | hpos
      · rw [← h0, sub_zero]
        exact min_le_left _ _
      · have h₂' : w i ≤ C - (1 - H h) := by
          rcases le_total (C - (1 - H h)) 0 with hx | hx
          · rw [max_eq_right hx] at h₂
            linarith
          · rwa [max_eq_left hx] at h₂
        exact (min_le_right _ _).trans (max_le (by linarith) (max_le (by linarith) (by linarith)))
    rw [hlevel]
    linarith
  have htop0 (h : ℕ) : top h 0 = A := rfl
  have htop (h n : ℕ) : top h (n + 1) = max (lev h) (top (h + 1) n) := by
    simp [top, lev, Spec.top, NQ.val_max, Rat.cast_max]
  -- Each label, then the sum.
  let mem (i h : ℕ) : Prop := 2 ≤ h ∧ h ≤ 7 ∧ i ∈ B h
  have hlabel (i : ℕ) : w i + layerLoad top (mem i) 6 2 ≤ C - A :=
    layer_label htop0 htop (hbase i) (fun h hm => hlevW h hm.1 hm.2.1 hm.2.2)
      (fun h hm hh => ⟨by omega, hh, hBstep h hm.2.2⟩) 6 2 (by norm_num)
  have hcredits : ∀ n h, 2 ≤ h → h + n ≤ 8 →
      ((G.credits e j h n).val : ℝ) ≤ ∑ i ∈ Finset.range e, layerLoad top (mem i) n h := by
    intro n
    induction n with
    | zero => intro h _ _; simp [Spec.credits, layerLoad, NQ.val_ofNat]
    | succ n ih =>
      intro h hh hn
      have hgap : 0 ≤ top h (n + 1) - top (h + 1) n := by
        rw [htop]
        linarith only [le_max_right (lev h) (top (h + 1) n)]
      have hcount : ∑ i ∈ Finset.range e, (if mem i h then (1 : ℝ) else 0) = (B h).card := by
        rw [Finset.sum_boole]
        congr 2
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, mem]
        constructor
        · exact fun hi => hi.2.2.2
        · exact fun hi => ⟨Finset.mem_range.mp (hBsub h hi), hh, by omega, hi⟩
      have hB := hBcount h (by omega) (by omega)
      have hval : ((G.credits e j h (n + 1)).val : ℝ) =
          (top h (n + 1) - top (h + 1) n) * ((h : ℝ) * ((j : ℝ) - 1) + 1) +
            (G.credits e j (h + 1) n).val := by
        simp only [Spec.credits, NQ.val_add, NQ.val_mul, NQ.val_tsub, NQ.val_ofNat]
        push_cast
        rw [max_eq_left (by simpa [top] using hgap)]
        have hj : 1 ≤ j := Finset.card_pos.mpr ⟨0, hQ₀⟩
        push_cast [Nat.cast_sub hj]
        ring
      simp only [layerLoad, Finset.sum_add_distrib, ← Finset.mul_sum, hcount]
      rw [hval]
      have := ih (h + 1) (by omega) (by omega)
      nlinarith only [this, mul_le_mul_of_nonneg_left hB hgap]
  have htotal := Finset.sum_le_sum (s := Finset.range e) fun i _ => hlabel i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htotal
  have hcr := hcredits 6 2 le_rfl (by norm_num)
  -- The checked inequality `e (C - A) ≤ bench · e + credits`.
  have hval' := (NQ.le_iff _ _).mp hval
  have hvalR : (e : ℝ) * (C - A) ≤ G.bench.val * e + (G.credits e j 2 6).val := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hval'
    simp only [NQ.val_mul, NQ.val_add, NQ.val_ofNat, NQ.val_tsub] at h'
    push_cast at h'
    rwa [max_eq_left (sub_nonneg.mpr hAC)] at h'
  have hsub : insert 0 E ⊆ Finset.range e := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_range.mpr he
    · exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (hE hi)).2
  have hsum : ∑ i ∈ Finset.range e, w i = (e : ℝ) * P C := by
    calc
      _ = ∑ i ∈ insert 0 E, w i := (Finset.sum_subset hsub fun i _ hi =>
        ite_eq_right (fun h => hi (Finset.mem_insert.mpr h))).symm
      _ = ∑ i ∈ insert 0 E, D.mass i := Finset.sum_congr rfl fun i hi =>
        ite_eq_left (Finset.mem_insert.mp hi)
      _ = _ := D.total.symm
  rw [hsum] at htotal
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  change P C ≤ _
  nlinarith only [htotal, hcr, hvalR, heR]

/-- **The moving sevenfold gate.** For a checked spec, on multiples of its modulus with
`low ≤ a ≤ high` and `bench < P(cutoff)`, a window through `0 ≤ t ≤ cap` with `7t ≤ 1 + a`
carries at most `β a`. A violation at an excluded order is left to `hexcl`, which receives the
order, target and support and the pure tails for every cap at least `t` and `high`. -/
theorem sevenfoldGate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    {G : Spec} {exact : List ℕ} {cases : List (ℕ × ℕ × List ℕ × List Choice)}
    (hG : G.closed exact cases = true) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, G.modulus ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : G.low.val ≤ a) (ha₁ : a ≤ G.high.val) (hex : G.bench.val < P G.cutoff.val)
    {t : ℝ} (ht : 0 ≤ t) (htcap : t ≤ G.cap.val) (hbudget : 7 * t ≤ 1 + a)
    (hexcl : ∀ (e : ℕ) (b : ZMod e) (Q : Finset (ZMod e)), e ∈ G.excluded → 0 < e →
      (e, Q.card) ∈ G.ranks → 0 ∈ Q → b ∉ sumFinset (fun _ : Fin 7 => Q) →
      Aperiodic (sumFinset (fun _ : Fin 7 => Q)) → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
      (∀ c : NQ, t ≤ c.val → (G.high.val : ℝ) ≤ c.val → G.ordinary e Q.card = true →
        SevenTails U S { G with cap := c } e Q) → False) :
    windowMass P a t ≤ (G.rateNum / G.rateDen : ℝ) * a := by
  simp only [Spec.closed, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hG
  obtain ⟨⟨⟨⟨⟨hden, hrate⟩, hlow⟩, hlowpos⟩, hhigh⟩, hranks⟩ := hG
  have hlowpos' : (0 : ℝ) < G.low.val := by
    have h := (NQ.lt_iff _ _).mp hlowpos
    rw [NQ.val_ofNat, Nat.cast_zero] at h
    exact_mod_cast h
  have hlow' : (G.low.val : ℝ) ≤ G.cutoff.val := by exact_mod_cast (NQ.le_iff _ _).mp hlow
  have hhigh' : (G.high.val : ℝ) ≤ G.cap.val := by exact_mod_cast (NQ.le_iff _ _).mp hhigh
  by_contra! hviol
  let x := fun n => leastPositive (S n)
  have ha : 0 < a := hlowpos'.trans_le ha₀
  have hx : IsActualPeriod U S x a := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  obtain ⟨e, T, b, Q, he, hr, hQ₀, hmiss, haper, hT, hm, hQ⟩ :=
    exists_sevenfold_profile hP hx hden hrate hclass ht hbudget hviol
  have hrank : G.rateNum * e < G.rateDen * Q.card := by
    obtain ⟨e', -, hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨j', hj', hpair⟩ := List.mem_map.mp hr'
    rw [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have hj := (List.mem_filter.mp hj').2
    simp only [Spec.isRank, Bool.and_eq_true, Nat.blt_eq] at hj
    exact hj.1.2
  have htailsAt (c : NQ) (htc : t ≤ c.val) (hc : (G.high.val : ℝ) ≤ c.val)
      (hord : G.ordinary e Q.card = true) : SevenTails U S { G with cap := c } e Q :=
    fun h hh r hr' => sevenfold_profile_tail (G := { G with cap := c }) he hx hP.le_atTop hT hm
      (hQ.mono fun _ hn => hn.2) hden hord hrank hviol htc ha₀ (ha₁.trans hc) hh hr'
  have htails (hord : G.ordinary e Q.card = true) : SevenTails U S G e Q :=
    htailsAt G.cap htcap hhigh' hord
  have hb := hQ.mono fun _ hn => hn.1
  have hclose := hranks (e, Q.card) hr
  rcases Bool.or_eq_true _ _ |>.mp hclose with hexc | hclosed
  · exact hexcl e b Q (List.contains_iff_mem.mp hexc) he hr hQ₀ hmiss haper hb htailsAt
  · have hle : P G.cutoff.val ≤ G.bench.val := by
      by_cases hexact : exact.contains e = true
      · rw [hexact, Bool.cond_true] at hclosed
        exact exact_profile_le hP he hQ₀ hmiss hb (hclass.mono fun _ hn => hn.1) hclosed htails
          ha₀ hlow'
      · rw [Bool.eq_false_iff.mpr hexact, Bool.cond_false] at hclosed
        exact integral_profile_le hP he hQ₀ hmiss haper hb hclosed htails ha₀ hlow'
    exact hex.not_ge hle

/-- **The sevenfold gate `z(t) ≤ 4a/25` on the 420 class** for `39/1000 ≤ a ≤ 1/25`. If
`P(7/23) > 3/55`, a window through `0 ≤ t ≤ 7/23 - 4 · 39/1000` with `7t ≤ 1 + a` carries at most
`4a/25`, given that order 11 is closed by the caller: `heleven` receives a two-label support
whose sevenfold sums omit the target, and the pure tails for every cap at least `t` and `1/25`. -/
theorem sevenfoldLow420 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha₀ : 39 / 1000 ≤ a) (ha₁ : a ≤ 1 / 25) (hex : 3 / 55 < P (7 / 23)) {t : ℝ} (ht : 0 ≤ t)
    (hsmall : t ≤ 7 / 23 - 4 * (39 / 1000)) (hbudget : 7 * t ≤ 1 + a)
    (heleven : ∀ (b : ZMod 11) (Q : Finset (ZMod 11)), Q.card = 2 → 0 ∈ Q →
      b ∉ sumFinset (fun _ : Fin 7 => Q) → Aperiodic (sumFinset (fun _ : Fin 7 => Q)) →
      (∀ᶠ n : ℕ in U, (n : ZMod 11) = b) →
      (∀ c : NQ, t ≤ c.val → (1 / 25 : ℝ) ≤ c.val → SevenTails U S { low420 with cap := c } 11 Q) →
      False) :
    windowMass P a t ≤ 4 / 25 * a := by
  have h := sevenfoldGate low420_ok hP hclass (by norm_num [low420, NQ.val_ofFrac]; linarith)
    (by norm_num [low420, NQ.val_ofFrac]; linarith) (by norm_num [low420, NQ.val_ofFrac]; linarith)
    ht (by norm_num [low420, NQ.val_ofFrac]; linarith) hbudget ?_
  · norm_num [low420] at h
    linarith
  intro e b Q he _ hr hQ₀ hmiss haper hb htails
  have he' : e = 11 := by simpa [low420] using he
  subst he'
  have hj : Q.card = 2 := by
    obtain ⟨e', -, hr'⟩ := List.mem_flatMap.mp hr
    obtain ⟨j', hj', hpair⟩ := List.mem_map.mp hr'
    rw [Prod.mk.injEq] at hpair
    obtain ⟨rfl, hj'eq⟩ := hpair
    have hj := (List.mem_filter.mp hj').2
    simp only [Spec.isRank, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, low420] at hj
    omega
  have hord : low420.ordinary 11 Q.card = true := by rw [hj]; decide
  exact heleven b Q hj hQ₀ hmiss haper hb fun c htc hc =>
    htails c htc (by norm_num [low420, NQ.val_ofFrac]; linarith) hord

end Erdos361.T5b
