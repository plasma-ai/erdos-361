module

public import Erdos361.Exact.ThirteenJoinWidthsCert
import all Erdos361.Exact.ThirteenJoinWidthsCert
import Erdos361.Certificates.MovingCells.Sound
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equality throughout a moving width certificate

The load is convex on each cell. A profile attaining the affine
benchmark forces equality at one of the two endpoints of the
covering cell. The unused zero width still enters with its full
weight when the word does not charge zero.
-/

@[expose] public section

namespace Erdos361.Certificates.MovingWidths

private theorem tight_cell {st : Setting} {b : ℕ} {C : List ℕ} {c : Cell} (hc : cellOK st b C c = true)
    {s : ℝ} (hs₀ : (c.s0.val : ℝ) ≤ s) (hs₁ : s ≤ c.s1.val)
    {m p : ℝ} (hd : 0 < c.divisor) (hm : m ≤ st.zeroCap.val s)
    (hload : (c.divisor : ℝ) * p +
      ((c.divisor - c.coeff 0 : ℕ) : ℝ) * (st.zeroCap.val s - m) ≤ c.loadReal st s)
    (hbench : st.bench.val s ≤ p) :
    ∃ q ∈ [c.s0, c.s1], SQ.le (SQ.nsmul c.divisor (st.bench.at q)) (c.load st q) = true ∧
      (c.coeff 0 = 0 → st.zeroCap.val s ≤ m) := by
  have hd' : (0 : ℝ) < c.divisor := Nat.cast_pos.mpr hd
  have hbound := mul_le_mul_of_nonneg_left hbench hd'.le
  have hzero := mul_nonneg (Nat.cast_nonneg (c.divisor - c.coeff 0)) (sub_nonneg.mpr hm)
  have hreach := hbound.trans ((le_add_of_nonneg_right hzero).trans hload)
  let gap (q : NQ) := (c.divisor : ℝ) * st.bench.val q.val - c.loadReal st q.val
  have hgap (q : NQ) : SQ.le (SQ.nsmul c.divisor (st.bench.at q)) (c.load st q) = true ↔
      gap q ≤ 0 := by
    rw [SQ.le_iff, ← Rat.cast_le (K := ℝ), cast_load,
      SQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, Affine.cast_at]
    exact sub_nonpos.symm
  obtain ⟨hθ₀, hθ₁, hθ⟩ := MovingCells.position_spec hs₀ hs₁
  set θ := MovingCells.position (c.s0.val : ℝ) c.s1.val s
  have hchord := loadReal_le_chord st c hθ₀ hθ₁ (c.s0.val : ℝ) c.s1.val
  have hline := Affine.val_interp st.bench θ (c.s0.val : ℝ) c.s1.val
  rw [hθ] at hchord hline
  have hcost : c.loadReal st s + ((1 - θ) * gap c.s0 + θ * gap c.s1) ≤
      (c.divisor : ℝ) * st.bench.val s := by
    unfold gap
    rw [hline]
    linarith only [hchord]
  have htight : ∃ q ∈ [c.s0, c.s1], gap q ≤ 0 := by
    by_contra! h
    have h₀ := h c.s0 (by simp)
    have h₁ := h c.s1 (by simp)
    have hpos : 0 < (1 - θ) * gap c.s0 + θ * gap c.s1 := by
      rcases hθ₀.eq_or_lt with ht | ht
      · rw [← ht]
        simpa using h₀
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr hθ₁) h₀.le) (mul_pos ht h₁)
    linarith only [hpos, hcost, hreach]
  obtain ⟨q, hq, hq'⟩ := htight
  refine ⟨q, hq, (hgap q).mpr hq', fun hz => ?_⟩
  have hgap' (q : NQ) (h : SQ.le (c.load st q) (SQ.nsmul c.divisor (st.bench.at q)) = true) :
      0 ≤ gap q := by
    have h' := (Rat.cast_le (K := ℝ)).mpr ((SQ.le_iff _ _).mp h)
    rw [cast_load, SQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast, Affine.cast_at] at h'
    exact sub_nonneg.mpr h'
  simp only [cellOK, Bool.and_eq_true] at hc
  have hn := add_nonneg (mul_nonneg (sub_nonneg.mpr hθ₁) (hgap' _ hc.1.2))
    (mul_nonneg hθ₀ (hgap' _ hc.2))
  rw [hz, Nat.sub_zero] at hload
  apply le_of_mul_le_mul_left _ hd'
  linarith only [hcost, hn, hload, hbound]

end Erdos361.Certificates.MovingWidths

open Filter Topology
open OpenMathAgents (sumFinset)

namespace Erdos361.T5b

open Shared A15 T6 Certificates Certificates.MovingWidths

/-- A profile reaching the benchmark selects a tight cell endpoint. -/
theorem profile_tight_of_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {st : Setting} {start finish : NQ} {K : CoreCert} {u : ℕ} (hP : StandingProfile U S P a)
    (hK : coreOK st start finish K = true) (hu : IsUnit (u : ZMod st.order))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod st.order) * (n : ZMod st.order) = K.target)
    (hC₀ : 0 ∈ K.support) (hs0 : (start.val : ℝ) ≤ s) (hs1 : s ≤ finish.val) (hs : 0 ≤ s)
    (hH : ∀ k, 1 ≤ k → k ≤ st.heights.length → 0 ≤ (st.height k).val s)
    (hsH : s ≤ (st.height 1).val s) (h2 : s + (st.height 2).val s < 1)
    (h1 : 2 * s + (st.height 1).val s < 1)
    (htail : ∀ k, 1 ≤ k → k ≤ st.heights.length →
      ∀ r ∈ sumFinset (fun _ : Fin k => coreSet st.order K.support),
        ProfileTail U S (u : ZMod st.order) r ((st.height k).val s))
    (hfloor : st.floor.val s ≤ a) (hzero : s - min a s ≤ st.zeroCap.val s)
    (hbench : st.bench.val s ≤ st.order * P s) :
    ∃ cs ∈ K.cases, ∃ c ∈ cs, ∃ q ∈ [c.s0, c.s1],
      SQ.le (SQ.nsmul c.divisor (st.bench.at q)) (c.load st q) = true ∧
        (c.coeff 0 = 0 → ∃ μ lam : ZMod st.order → ℝ,
          LabelProfile U S s st.order μ lam ∧ st.zeroCap.val s ≤ μ 0) := by
  have hK' := hK
  simp only [coreOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hK'
  obtain ⟨⟨⟨he, hlen⟩, -⟩, -⟩ := hK'
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP hs he hu
  have hf := widthFacts D hP he hu hb hC₀ hs (by linarith) (by omega) hH hsH htail hfloor hzero
  have h0 : 0 ∉ E := fun h => (lt_irrefl 0 (Finset.mem_Ioo.mp (hE h)).1)
  rw [D.total, Finset.sum_insert h0] at hbench
  obtain ⟨cs, hcs, c, hc, hOK, hc₀, hc₁, hd, hload⟩ :=
    core_load_at_cutoff hK hs0 hs1 h2 h1 (fun r hr => Finset.mem_Ioo.mp (hE hr)) hf
  obtain ⟨q, hq, hx, hz⟩ := tight_cell hOK hc₀ hc₁ hd hf.zero hload hbench
  refine ⟨cs, hcs, c, hc, q, hq, hx, fun hcoeff => ?_⟩
  have : NeZero st.order := ⟨he.ne'⟩
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hs st.order
  have hμ : μ 0 = D.mass 0 := tendsto_nhds_unique (hL.mass 0) (by simpa using D.mass_limit 0)
  exact ⟨μ, lam, hL, hμ.symm ▸ hz hcoeff⟩

/-- Strict loads at both ends of every cell suffice on the entire interval. -/
theorem profile_lt_of_core_range {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    {st : Setting} {start finish : NQ} {K : CoreCert} {u : ℕ} (hP : StandingProfile U S P a)
    (hK : coreOK st start finish K = true) (hu : IsUnit (u : ZMod st.order))
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod st.order) * (n : ZMod st.order) = K.target)
    (hC₀ : 0 ∈ K.support) (hs0 : (start.val : ℝ) ≤ s) (hs1 : s ≤ finish.val) (hs : 0 ≤ s)
    (hH : ∀ k, 1 ≤ k → k ≤ st.heights.length → 0 ≤ (st.height k).val s)
    (hsH : s ≤ (st.height 1).val s) (h2 : s + (st.height 2).val s < 1)
    (h1 : 2 * s + (st.height 1).val s < 1)
    (htail : ∀ k, 1 ≤ k → k ≤ st.heights.length →
      ∀ r ∈ sumFinset (fun _ : Fin k => coreSet st.order K.support),
        ProfileTail U S (u : ZMod st.order) r ((st.height k).val s))
    (hfloor : st.floor.val s ≤ a) (hzero : s - min a s ≤ st.zeroCap.val s)
    (hstrict : ∀ cs ∈ K.cases, ∀ c ∈ cs, ∀ q ∈ [c.s0, c.s1],
      SQ.le (SQ.nsmul c.divisor (st.bench.at q)) (c.load st q) = false) :
    st.order * P s < st.bench.val s := by
  by_contra! h
  obtain ⟨cs, hcs, c, hc, q, hq, hx, -⟩ :=
    profile_tight_of_core hP hK hu hb hC₀ hs0 hs1 hs hH hsH h2 h1 htail hfloor hzero h
  exact Bool.false_ne_true ((hstrict cs hcs c hc q hq).symm.trans hx)

end Erdos361.T5b
