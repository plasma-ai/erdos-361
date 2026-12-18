module

public import Erdos361.UpperBound.Anchors.A10.P8HighCount
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite windows and the shortened triple charge for Row 17 -/

@[expose] public section

open scoped BigOperators Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row17

open A10 (mixedLabels)

/-- Zero is present in the support of a projected prefix. -/
theorem zero_mem_windowLabels (S : AddSubmonoid ℕ) (x e T : ℕ) (hx : 0 < x) :
    (0 : ZMod e) ∈ mixedLabels S x T e := by
  let _ : NeZero x := ⟨hx.ne'⟩
  exact Finset.mem_image.mpr ⟨0, zero_mem_rowResidues S x T, by simp⟩

/-- A budgeted word in projected prefixes has a stabilizer quotient that still
omits the target and bounds every slot by its quotient support. -/
theorem kneser_windows {S : AddSubmonoid ℕ} {n x h : ℕ} (T : Fin h → ℕ)
    (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x) (hh : 1 ≤ h) (hbudget : (∑ i, T i) < n + x) :
    ∃ e, e ∣ x ∧ 0 < e ∧ ¬ e ∣ n ∧
      (n : ZMod e) ∉ sumFinset (fun i => mixedLabels S x (T i) e) ∧
      Aperiodic (sumFinset (fun i => mixedLabels S x (T i) e)) ∧
      (∑ i, (mixedLabels S x (T i) e).card) + 2 ≤ e + h ∧
      ∀ i, (rowResidues S x (T i)).card * e ≤ (mixedLabels S x (T i) e).card * x := by
  let _ : NeZero x := ⟨hx.ne'⟩
  let R : Fin h → Finset (ZMod x) := fun i => rowResidues S x (T i)
  have hmiss : (n : ZMod x) ∉ sumFinset R :=
    Shared.wordOmission S n x h T hn hxS hx (by omega)
  obtain ⟨e, hex, he, hpre, ha, _, hfull, hcard⟩ :=
    Shared.kneserZModQuotient x h R hh fun i => ⟨0, zero_mem_rowResidues S x (T i)⟩
  have heMiss : (n : ZMod e) ∉ sumFinset (fun i => mixedLabels S x (T i) e) := by
    rw [← ZMod.cast_natCast hex n]
    exact mt (hpre (n : ZMod x)).mpr hmiss
  have het : ¬ e ∣ n := by
    intro hd
    apply heMiss
    rw [(ZMod.natCast_eq_zero_iff n e).mpr hd]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun i => zero_mem_windowLabels S x e _ hx, by simp⟩
  exact ⟨e, hex, he, het, heMiss, ha, hfull _ hmiss, hcard⟩

/-- The same-label progression count in a clipped last window. -/
theorem windowLabels_progressions {S : AddSubmonoid ℕ} {x e T : ℕ}
    (hx : 0 < x) (hmin : x = leastPositive S) (hxS : x ∈ S) (he : 0 < e) (hex : e ∣ x) :
    ((rowResidues S x T).card : ℝ) ≤
      (mixedLabels S x T e).card / (e : ℝ) * (min x (T - x) : ℕ) +
        (mixedLabels S x T e).card + 1 := by
  classical
  let A := (lastWindow x T).filter (· ∈ S)
  let W := A.erase 0
  let C := mixedLabels S x T e
  have hAW : (rowResidues S x T).card ≤ W.card + 1 := by
    rw [(Shared.projectedPrefixCard S x T hxS hx).1]
    change A.card ≤ (A.erase 0).card + 1
    have := Finset.pred_card_le_card_erase (s := A) (a := 0)
    omega
  have hw_mem (z : ℕ) (hz : z ∈ W) : max x (T - x) ≤ z ∧ z ≤ T ∧ z ∈ S := by
    obtain ⟨hz₀, hzA⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzW, hzS⟩ := Finset.mem_filter.mp hzA
    obtain ⟨hzT, hzlast⟩ := Shared.mem_lastWindow.mp hzW
    have hxz : x ≤ z := by
      rw [hmin]
      exact Nat.sInf_le ⟨Nat.pos_of_ne_zero hz₀, hzS⟩
    exact ⟨max_le hxz (by omega), hzT, hzS⟩
  have hmap : (W : Set ℕ).MapsTo (fun z : ℕ => (z : ZMod e)) C := by
    intro z hz
    obtain ⟨_, hzT, hzS⟩ := hw_mem z hz
    change (z : ZMod e) ∈ C
    rw [← ZMod.cast_natCast hex z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hzS hzT)
  have hcount : e * W.card ≤ C.card * (min x (T - x) + e) := by
    rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.mul_sum]
    calc
      ∑ r ∈ C, e * (W.filter fun z : ℕ => (z : ZMod e) = r).card
          ≤ ∑ _r ∈ C, (min x (T - x) + e) := by
            refine Finset.sum_le_sum fun r _ => ?_
            refine (card_mul_le_of_same_label he _ r (lo := max x (T - x)) (hi := T) ?_).trans ?_
            · intro z hz
              obtain ⟨hzW, hzr⟩ := Finset.mem_filter.mp hz
              exact ⟨(hw_mem z hzW).1, (hw_mem z hzW).2.1, hzr⟩
            · omega
      _ = C.card * (min x (T - x) + e) := by simp
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hW : (W.card : ℝ) ≤ (C.card : ℝ) / e * (min x (T - x) : ℕ) + C.card := by
    refine le_of_mul_le_mul_right ?_ heR
    calc
      (W.card : ℝ) * e ≤ (C.card : ℝ) * ((min x (T - x) : ℕ) + (e : ℝ)) := by
        have hcount' : W.card * e ≤ C.card * (min x (T - x) + e) := by
          rwa [Nat.mul_comm W.card e]
        exact_mod_cast hcount'
      _ = ((C.card : ℝ) / e * (min x (T - x) : ℕ) + C.card) * e := by
        field_simp [heR.ne']
  have hAWS : ((rowResidues S x T).card : ℝ) ≤ (W.card : ℝ) + 1 := by exact_mod_cast hAW
  change _ ≤ (C.card : ℝ) / e * (min x (T - x) : ℕ) + C.card + 1
  linarith only [hAWS, hW]

private theorem sumFinset_constant {G : Type} [AddCommMonoid G] [DecidableEq G]
    (C : Finset G) (k : ℕ) : sumFinset (fun _ : Fin k => C) = k • C := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumFinset, ih, succ_nsmul]

/-- A triple of occupied labels hits the target if the Kneser lower bound is the
whole quotient at every divisor where the target is nonzero. -/
theorem kneser_triple_hit {e n : ℕ} (he : 0 < e) (C : Finset (ZMod e)) (hzero : 0 ∈ C)
    (hpasses : ∀ d, d ∣ e → ¬ d ∣ n → d + 2 ≤ 3 * ((C.card * d + e - 1) / e)) :
    (n : ZMod e) ∈ C + C + C := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  by_contra hn
  have hn' : (n : ZMod e) ∉ sumFinset (fun _ : Fin 3 => C) := by
    simpa [sumFinset_constant, three_nsmul, add_assoc] using hn
  obtain ⟨d, hde, _, hp, _, _, hfull, hsize⟩ :=
    Shared.kneserZModQuotient e 3 (fun _ => C) (by decide) fun _ => ⟨0, hzero⟩
  let D := C.image (ZMod.cast : ZMod e → ZMod d)
  have hDzero : 0 ∈ D := Finset.mem_image.mpr ⟨0, hzero, by simp⟩
  have hnot : ¬ d ∣ n := by
    intro hd
    apply hn'
    apply (hp (n : ZMod e)).mpr
    rw [ZMod.cast_natCast hde, (ZMod.natCast_eq_zero_iff n d).mpr hd]
    exact (mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun _ => hDzero, by simp⟩
  have hu : C.card * d ≤ D.card * e := hsize 0
  have hceil : (C.card * d + e - 1) / e ≤ D.card := by
    have hdv : (C.card * d + e - 1) / e < D.card + 1 := by
      apply (Nat.div_lt_iff_lt_mul he).mpr
      rw [Nat.add_mul, one_mul]
      omega
    omega
  have hbound : 3 * D.card + 2 ≤ d + 3 := by
    simpa [D, nsmul_eq_mul] using hfull (n : ZMod e) hn'
  have hpass := Nat.mul_le_mul_left 3 hceil
  have hv := hpasses d hde hnot
  omega

private theorem fiber_card_le_add_shell {S : AddSubmonoid ℕ} {x e U T : ℕ}
    (he : 0 < e) (hUT : U ≤ T) (c : ZMod e) :
    ((windowFiber S x e T c).card : ℝ) ≤ (windowFiber S x e U c).card + ((T - U : ℕ) : ℝ) / e + 1 := by
  classical
  let F := windowFiber S x e T c
  let A := F.filter fun z => U < z
  let B := F.filter fun z => ¬ U < z
  have hB : B ⊆ windowFiber S x e U c := by
    intro z hz
    obtain ⟨hzF, hzU⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzW, hzc, hzS⟩ := Finset.mem_filter.mp hzF
    have hz := Shared.mem_lastWindow.mp hzW
    exact Finset.mem_filter.mpr ⟨Shared.mem_lastWindow.mpr ⟨by omega, by omega⟩, hzc, hzS⟩
  have hA := card_mul_le_of_same_label (lo := U) (hi := T) he A c (fun z hz => by
    obtain ⟨hzF, hzU⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzW, hzc, _⟩ := Finset.mem_filter.mp hzF
    exact ⟨hzU.le, (Shared.mem_lastWindow.mp hzW).1, hzc⟩)
  have hsplit : A.card + B.card = F.card := Finset.card_filter_add_card_filter_not _
  have hsplitR : (A.card : ℝ) + B.card = F.card := by exact_mod_cast hsplit
  have hBR : (B.card : ℝ) ≤ (windowFiber S x e U c).card := Nat.cast_le.mpr (Finset.card_le_card hB)
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hAR : (e : ℝ) * A.card ≤ ((T - U : ℕ) : ℝ) + e := by exact_mod_cast hA
  have hA' : (A.card : ℝ) ≤ ((T - U : ℕ) : ℝ) / e + 1 := by
    calc
      (A.card : ℝ) ≤ (((T - U : ℕ) : ℝ) + e) / e :=
        (le_div_iff₀ heR).mpr (by simpa only [mul_comm] using hAR)
      _ = ((T - U : ℕ) : ℝ) / e + 1 := by rw [add_div, div_self heR.ne']
  linarith only [hsplitR, hBR, hA']

/-- If the triple of the full top support contains the target, a shorter cutoff with
strict triple budget leaves a half-fiber deficit, up to the restored shell. -/
theorem shortTriple_charge {S : AddSubmonoid ℕ} {n x e U T : ℕ}
    (hn : n ∉ S) (hx : 0 < x) (hxS : x ∈ S) (he : 0 < e) (hex : e ∣ x)
    (hUT : U ≤ T) (hTn : T ≤ n) (hbudget : 3 * U < n + x)
    (hhit : (n : ZMod e) ∈ mixedLabels S x T e + mixedLabels S x T e + mixedLabels S x T e) :
    ((rowResidues S x T).card : ℝ) ≤ ((mixedLabels S x T e).card - (1 / 2 : ℝ)) * ((x : ℝ) / e) +
      ((T - U : ℕ) : ℝ) / e + 1 := by
  classical
  let C := mixedLabels S x T e
  have hdef : ∃ c ∈ C, 2 * (windowFiber S x e U c).card ≤ x / e := by
    by_contra! h
    exact (not_le_of_gt hbudget) (target_add_period_le_of_halfFull_triple C hn hxS hx he hex
      (hUT.trans hTn) hhit h)
  obtain ⟨c, hc, hsmall⟩ := hdef
  have hfiber := fiber_card_le_add_shell (S := S) (x := x) he hUT c
  have hsmallR : (2 : ℝ) * (windowFiber S x e U c).card ≤ ((x / e : ℕ) : ℝ) := by exact_mod_cast hsmall
  have hsum := Shared.sum_windowHoles hxS hx he hex (T := T)
  have hhole : (windowHoles S x e T c : ℝ) ≤ ∑ r ∈ C, (windowHoles S x e T r : ℝ) :=
    Finset.single_le_sum (fun r hr => Nat.cast_nonneg _) hc
  have hH : (windowHoles S x e T c : ℝ) =
      ((x / e : ℕ) : ℝ) - (windowFiber S x e T c).card := by
    unfold windowHoles
    exact Nat.cast_sub (Shared.card_windowFiber_le_div he hex T c)
  change (∑ r ∈ C, (windowHoles S x e T r : ℝ)) =
    (C.card : ℝ) * ((x / e : ℕ) : ℝ) - (rowResidues S x T).card at hsum
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr he
  rw [hH, hsum, Nat.cast_div hex heR.ne'] at hhole
  rw [Nat.cast_div hex heR.ne'] at hsmallR
  change _ ≤ ((C.card : ℝ) - 1 / 2) * ((x : ℝ) / e) + ((T - U : ℕ) : ℝ) / e + 1
  linarith only [hhole, hsmallR, hfiber]

end Erdos361.Row17
