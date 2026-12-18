module

public import Erdos361.UpperBound.Anchors.A15.ContractedRank
public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith

/-! # Physical cost of a contracted doubled rank word -/

@[expose] public section

open Filter Topology
open OpenMathAgents

namespace Erdos361.A15

open Shared T6

/-- A target word with a known complementary tail pays its cost in first heights.
A padding label zero uses the actual member zero and contributes zero cost. -/
theorem first_word_ge_of_tail_with_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {e u k : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s e u E)
    (hP : StandingProfile U S P a) (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) {b r : ZMod e}
    (htail : ProfileTail U S (u : ZMod e) r H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = b)
    (w : Fin k → ℕ) (hw : ∀ i, w i ∈ insert 0 E) (hres : (∑ i, (w i : ZMod e)) + r = b) :
    1 - H ≤ ∑ i, if w i = 0 then 0 else D.height (w i) := by
  let f (i : Fin k) (n : ℕ) := if w i = 0 then 0 else D.first (w i) n
  let h (i : Fin k) : ℝ := if w i = 0 then 0 else D.height (w i)
  have hlim (i : Fin k) : Tendsto (fun n => (f i n : ℝ) / n) U (𝓝 (h i)) := by
    by_cases h0 : w i = 0
    · simp [f, h, h0]
    · exact (by simpa only [f, h, ite_eq_right h0] using
        D.first_limit (w i) ((Finset.mem_insert.mp (hw i)).resolve_left h0))
  have hmem (i : Fin k) : ∀ᶠ n in U,
      f i n ∈ S n ∧ (u : ZMod e) * (f i n : ZMod e) = w i := by
    by_cases h0 : w i = 0
    · exact Eventually.of_forall fun n => by simp [f, h0]
    · have hi := (Finset.mem_insert.mp (hw i)).resolve_left h0
      filter_upwards [D.first_mem_min (w i) hi] with n hn
      have hm := mem_labelMembers.mp hn.1
      rw [show f i n = D.first (w i) n by simp [f, h0]]
      refine ⟨hm.2.1, ?_⟩
      rw [hm.2.2, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
  change 1 - H ≤ ∑ i, h i
  by_contra! hlow
  let ε : ℝ := (1 - H - ∑ i, h i) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let M (n : ℕ) := ∑ i, f i n
  have hM : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 (∑ i, h i)) := by
    simp only [M, Nat.cast_sum, Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => hlim i
  have hsmall := hM.eventually (gt_mem_nhds (show (∑ i, h i) < 1 - H - ε by dsimp [ε]; linarith))
  have hmall : ∀ᶠ n in U, ∀ i, f i n ∈ S n ∧ (u : ZMod e) * (f i n : ZMod e) = w i :=
    eventually_all.mpr hmem
  have hfalse : ∀ᶠ n : ℕ in U, False := by
    filter_upwards [hsmall, hmall, htail ε hε, hb, hP.omits,
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hf hnTail hnLabel hnS hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hMlt : (M n : ℝ) < (1 - H - ε) * n := (div_lt_iff₀ hn').mp hn
    have hMle : M n ≤ n := by
      have hcap : (1 : ℝ) - H - ε ≤ 1 := by linarith
      have hMR : (M n : ℝ) ≤ n := hMlt.le.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcap hn'.le)
      exact_mod_cast hMR
    have hMS : M n ∈ S n := (S n).sum_mem fun i _ => (hf i).1
    have hMLabel : (u : ZMod e) * (M n : ZMod e) = ∑ i, (w i : ZMod e) := by
      simp only [M, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (hf i).2
    have hrest := hnTail (n - M n) (by
      rw [Nat.cast_sub hMle, mul_sub, hnLabel, hMLabel, ← hres, add_sub_cancel_left])
      (by rw [Nat.cast_sub hMle]; linarith)
    exact hnS (by simpa [Nat.sub_add_cancel hMle] using (S n).add_mem hrest hMS)
  exact hfalse.exists.choose_spec

/-- The quotient rank tests give a physical cost bound for the sampled rank
prefixes. Each prefix contains zero and its nonzero labels have sampled first
heights bounded by that slot's cost. -/
theorem contracted_rank_word_cost {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s H : ℝ} {e u k : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a s e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (hH : 0 ≤ H) (hE : E ⊆ Finset.Ioo 0 e)
    (T : Finset (ZMod e)) (b : ZMod e)
    (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hc : ContractedTailRanks T b)
    (htail : ∀ r ∈ T, ProfileTail U S (u : ZMod e) r H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = b)
    (A : Fin k → Finset ℕ) (j : Fin k → ℕ) (cost : Fin k → ℝ)
    (hA₀ : ∀ i, 0 ∈ A i) (hA : ∀ i, j i + 1 ≤ (A i).card)
    (hAE : ∀ i, A i ⊆ insert 0 E)
    (hcost : ∀ i, ∀ r ∈ A i, (if r = 0 then 0 else D.height r) ≤ cost i)
    (hrank : ∀ d : ℕ, 1 < d → d ∣ e → (b.cast : ZMod d) ≠ 0 →
      contractedRank e d ≤ ∑ i, j i * d / e) :
    1 - H ≤ ∑ i, cost i := by
  classical
  let B (i : Fin k) := (A i).image (Nat.cast : ℕ → ZMod e)
  have hB₀ (i : Fin k) : 0 ∈ B i := Finset.mem_image.mpr ⟨0, hA₀ i, Nat.cast_zero⟩
  have hrange (i : Fin k) (r : ℕ) (hr : r ∈ A i) : r < e := by
    rcases Finset.mem_insert.mp (hAE i hr) with h0 | hE'
    · exact h0.symm ▸ NeZero.pos e
    · exact (Finset.mem_Ioo.mp (hE hE')).2
  have hB (i : Fin k) : j i + 1 ≤ (B i).card := by
    refine (hA i).trans_eq (Finset.card_image_of_injOn (fun r hr r' hr' heq => ?_)).symm
    have hh := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (hrange i r hr), ZMod.val_natCast_of_lt (hrange i r' hr')] at hh
  have hhit := mem_sumFinset_of_contractedRank T B j b hT₀ hT hc hB₀ hB hrank
  obtain ⟨g, hg, hsum⟩ := (mem_sumFinset_iff _ _).mp hhit
  have hlast : g (Fin.last k) ∈ T := by simpa only [Fin.snoc_last] using hg (Fin.last k)
  have hprev (i : Fin k) : g i.castSucc ∈ B i := by simpa only [Fin.snoc_castSucc] using hg i.castSucc
  choose w hw hcast using fun i => Finset.mem_image.mp (hprev i)
  have hwords : (∑ i, (w i : ZMod e)) + g (Fin.last k) = b := by
    rwa [Fin.sum_univ_castSucc, ← Finset.sum_congr rfl (fun i _ => hcast i)] at hsum
  exact (first_word_ge_of_tail_with_zero D hP hu hH (htail _ hlast) hb w
    (fun i => hAE i (hw i)) hwords).trans (Finset.sum_le_sum fun i _ => hcost i _ (hw i))

end Erdos361.A15
