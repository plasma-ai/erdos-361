module

public import Erdos361.UpperBound.General.SaturatedPrimeReceiver
import Erdos361.Certificates.Row23PrimeCaps.Data
import Erdos361.UpperBound.General.DenseZeroClass
import Erdos361.UpperBound.Rows.Row23.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public import Erdos361.Exact.FifthsBridgeSmall
import all Erdos361.UpperBound.Rows.Row23.PrimeReceiver

/-! # Strictness for the two prime orders in a truncated pair -/

@[expose] public section

open Filter
open scoped Pointwise BigOperators

namespace Erdos361.Reciprocal

open Shared Certificates Certificates.Cert6C Certificates.Row23PrimeCaps

/-- An earlier tail permits adding the unused budget to the zero label.
The words in the receiver inequalities contain only nonzero labels. -/
private theorem fifths_bridge_raise {e : ℕ} {T Q : List ℕ} {s z δ : ℝ} {m : ℕ → ℝ}
    (hs : s ≤ 71 / 168) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 350)
    (hz : z ≤ s - rampFloor.val) (hQ : 0 ∉ Q)
    (hrows : ReceiverRows e T Q s rampFloor.val (16 / 35) (z - δ) m) :
    ReceiverRows e T Q s rampFloor.val rampTail.val z
      (fun r => if r = 0 then m r + δ else m r) := by
  have ht : (rampTail.val : ℝ) = 23 / 50 := by norm_num [rampTail, NQ.val, NQ.den]
  have hmap (w : List ℕ) (hw : ∀ r ∈ w, r ∈ Q) :
      w.map (fun r => if r = 0 then m r + δ else m r) = w.map m := by
    apply List.map_congr_left
    intro r hr
    exact ite_eq_right (show r ≠ 0 from fun he => hQ (he ▸ hw r hr))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    split <;> linarith [hrows.nonneg r]
  · intro r hr
    split
    next h => subst r; linarith [hrows.denseZero]
    exact hrows.cap r hr
  · intro w h₁ h₈ hw hT
    rw [hmap w hw]
    linarith [hrows.tail w h₁ h₈ hw hT]
  · intro w h₁ h₈ hw hb
    have h := hrows.deficit w h₁ h₈ hw hb
    rw [max_eq_right (by linarith : 0 ≤ 16 / 35 - s)] at h
    rw [hmap w hw, ite_eq_left rfl, max_eq_right (by linarith : 0 ≤ rampTail.val - s)]
    linarith
  · intro r w h₂ h₈ hw hb hr
    rw [hmap _ hw]
    have h := hrows.receiver r w h₂ h₈ hw hb hr
    rw [max_eq_right (by linarith : 0 ≤ 16 / 35 - s)] at h
    rw [max_eq_right (by linarith : 0 ≤ rampTail.val - s)]
    linarith
  · rw [ite_eq_left rfl]
    linarith [hrows.denseZero]

theorem fifths_bridge_receiver {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} {b : ZMod e} {A B : Finset (ZMod e)} {T V : ℕ → ℕ}
    (hP : StandingProfile U S P a)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (heq : P s = (5 * s - 1) / 11)
    (hex : FifthsBridgeExclusions U S s)
    (ha₀ : 17 / 2000 ≤ a) (ha₁ : a ≤ 3 / 70) (he : e = 11 ∨ e = 13)
    (hb₀ : b ≠ 0) (hA : 0 ∈ A) (hAB : A ⊆ B)
    (hmiss : b ∉ (A + B) + (A + B)) (hcard : 2 * (A + B).card + 1 = e)
    (hsat : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧
      SaturatedWindowPair (S n) n (leastPositive (S n)) (T n) (V n) e A B)
    (htail : ∀ c ∈ A + B, LabelTail U S e c (16 / 35)) : False := by
  let δ := 71 / 168 - s
  let : Fact e.Prime := ⟨by rcases he with rfl | rfl <;> decide⟩
  have he₀ : 0 < e := (Fact.out : e.Prime).pos
  have hs : (rampCutoff.val : ℝ) = 71 / 168 := by norm_num [rampCutoff, NQ.val, NQ.den]
  have hf : (rampFloor.val : ℝ) = 17 / 2000 := by norm_num [rampFloor, NQ.val, NQ.den]
  have hC : (rampTail.val : ℝ) = 23 / 50 := by norm_num [rampTail, NQ.val, NQ.den]
  have hzero : (0 : ZMod e) ∈ A + B := by
    simpa only [add_zero] using Finset.add_mem_add hA (hAB hA)
  have hdvd : ∀ᶠ n in U, e ∣ leastPositive (S n) := hsat.mono fun _ hn => hn.2.orderDvd
  have hzeroCap {μ lam : ZMod e → ℝ} (hL : LabelProfile U S s e μ lam) :
      μ 0 ≤ (rampZero e).val - δ := by
    unfold δ
    obtain ⟨_, _, h₁₁, h₁₃⟩ := hex
    have hbound {C : ℝ} (hNoTail : ¬ LabelTail U S e 0 C) := denseZeroClass_labelMass_le hP he₀
      (by linarith only [hs₀]) (by linarith only [ha₁, hs₀]) hdvd hL hNoTail
    rcases he with rfl | rfl
    · exact (hbound h₁₁).trans (max_le
        (by norm_num [rampZero, NQ.val, NQ.den]; linarith only [hs₁])
        (by norm_num [rampZero, NQ.val, NQ.den]; linarith only [hs₀, hs₁, ha₀]))
    · exact (hbound h₁₃).trans (max_le
        (by norm_num [rampZero, NQ.val, NQ.den]; linarith only [hs₁])
        (by norm_num [rampZero, NQ.val, NQ.den]; linarith only [hs₀, hs₁, ha₀]))
  obtain ⟨D, Q, m, hD, hQ, hrows, hsum⟩ := exists_primeReceiverRows
    (s := s) (lo := rampFloor.val) (C := 16 / 35) (zeroBound := (rampZero e).val - δ)
    hP (by linarith only [hs₀]) (by linarith only [hs₁]) (by rwa [hf])
    (by linarith only [ha₁, hs₀]) (by norm_num) (by linarith only [hs₁])
    hb₀ (hsat.mono fun _ hn => hn.1) hzero hcard hmiss htail
    (fun hL => hzeroCap hL)
  have hQ₀ : 0 ∉ Q := fun h => (Finset.mem_filter.mp (hQ h)).2.1 rfl
  have hz : (rampZero e).val ≤ s - rampFloor.val := by
    rcases he with rfl | rfl <;> norm_num [rampZero, NQ.val, NQ.den, rampFloor] <;> linarith
  let m' := fun r => if r = 0 then m r + δ else m r
  have hnew : ReceiverRows e D.toList Q.toList s rampFloor.val rampTail.val (rampZero e).val m' :=
    fifths_bridge_raise hs₁ (by unfold δ; linarith) (by unfold δ; linarith) hz (by simpa using hQ₀) hrows
  have hrows' := Row23.receiverRows_mono_cutoff (show s ≤ (rampCutoff.val : ℝ) by rwa [hs])
    (show (rampCutoff.val : ℝ) ≤ rampTail.val by rw [hs, hC]; norm_num) hnew
  have hbound : ∑ r ∈ insert 0 Q, m' r ≤ (e : ℝ) * rampBound.val := by
    rcases he with rfl | rfl
    · exact Cert6C.bound_of_tableAt (by decide) (by decide) rampTable11_ok hD hQ hrows'
    · exact Cert6C.bound_of_tableAt (by decide) (by decide) rampTable13_ok hD hQ hrows'
  have hm : ∑ r ∈ Q, m' r = ∑ r ∈ Q, m r :=
    Finset.sum_congr rfl fun r hr => ite_eq_right (show r ≠ 0 from fun h => hQ₀ (h ▸ hr))
  rw [Finset.sum_insert hQ₀, hm, show m' 0 = m 0 + δ by simp [m']] at hbound
  unfold δ at hbound
  rcases he with rfl | rfl <;> norm_num [rampBound, NQ.val, NQ.den] at hbound hsum <;> linarith

end Erdos361.Reciprocal
